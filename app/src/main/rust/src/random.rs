//! Port of `random.c`: the collection's own random number generator.
//!
//! Game seeds are meant to produce the same game on every platform, so this
//! generator has to behave exactly as the C one does, bit for bit. It is built
//! on SHA-1: a 40-byte seed buffer is hashed to give 20 bytes of output at a
//! time, and the buffer is incremented each time those run out.
//!
//! The C symbols exported at the bottom of this file replace `random.c`
//! entirely.

use crate::sys;
use core::ffi::{c_char, c_int, c_uchar, c_ulong, c_void};

/// SHA-1 state, laid out exactly as `SHA_State` in `puzzles.h` because C code
/// (Mines' grid obfuscation) declares these on its own stack.
#[repr(C)]
#[derive(Clone)]
pub struct Sha1 {
    h: [u32; 5],
    block: [u8; 64],
    blkused: c_int,
    lenhi: u32,
    lenlo: u32,
}

impl Default for Sha1 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha1 {
    pub fn new() -> Self {
        Sha1 {
            h: [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0],
            block: [0; 64],
            blkused: 0,
            lenhi: 0,
            lenlo: 0,
        }
    }

    /// Mixes one 512-bit block into the digest.
    fn transform(digest: &mut [u32; 5], block: &[u32; 16]) {
        let mut w = [0u32; 80];
        w[..16].copy_from_slice(block);
        for t in 16..80 {
            w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
        }

        let [mut a, mut b, mut c, mut d, mut e] = *digest;
        for (t, &word) in w.iter().enumerate() {
            let (f, k) = match t {
                0..=19 => ((b & c) | (d & !b), 0x5a827999),
                20..=39 => (b ^ c ^ d, 0x6ed9eba1),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1bbcdc),
                _ => (b ^ c ^ d, 0xca62c1d6),
            };
            let tmp = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(word).wrapping_add(k);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = tmp;
        }

        digest[0] = digest[0].wrapping_add(a);
        digest[1] = digest[1].wrapping_add(b);
        digest[2] = digest[2].wrapping_add(c);
        digest[3] = digest[3].wrapping_add(d);
        digest[4] = digest[4].wrapping_add(e);
    }

    /// Adds data to the hash.
    pub fn update(&mut self, mut data: &[u8]) {
        let lenw = data.len() as u32;
        self.lenlo = self.lenlo.wrapping_add(lenw);
        if self.lenlo < lenw {
            self.lenhi = self.lenhi.wrapping_add(1);
        }

        let mut used = self.blkused as usize;
        while used + data.len() >= 64 {
            let take = 64 - used;
            self.block[used..].copy_from_slice(&data[..take]);
            data = &data[take..];
            let mut words = [0u32; 16];
            for (i, word) in words.iter_mut().enumerate() {
                *word = u32::from_be_bytes([
                    self.block[i * 4],
                    self.block[i * 4 + 1],
                    self.block[i * 4 + 2],
                    self.block[i * 4 + 3],
                ]);
            }
            Self::transform(&mut self.h, &words);
            used = 0;
        }
        self.block[used..used + data.len()].copy_from_slice(data);
        self.blkused = (used + data.len()) as c_int;
    }

    /// Finishes the hash and returns the 20-byte digest.
    pub fn finish(&mut self) -> [u8; 20] {
        let used = self.blkused as usize;
        let pad = if used >= 56 { 56 + 64 - used } else { 56 - used };
        let lenhi = (self.lenhi << 3) | (self.lenlo >> 29);
        let lenlo = self.lenlo << 3;

        let mut padding = [0u8; 64];
        padding[0] = 0x80;
        self.update(&padding[..pad]);

        let mut length = [0u8; 8];
        length[..4].copy_from_slice(&lenhi.to_be_bytes());
        length[4..].copy_from_slice(&lenlo.to_be_bytes());
        self.update(&length);

        let mut out = [0u8; 20];
        for (i, h) in self.h.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&h.to_be_bytes());
        }
        out
    }

    /// Hashes `data` in one go.
    pub fn digest(data: &[u8]) -> [u8; 20] {
        let mut s = Sha1::new();
        s.update(data);
        s.finish()
    }
}

/// The random number generator's state.
///
/// C code only ever holds this by pointer, but the field layout is kept the
/// same as the C struct all the same.
#[repr(C)]
#[derive(Clone)]
pub struct RandomState {
    seedbuf: [u8; 40],
    databuf: [u8; 20],
    pos: c_int,
}

/// Adds to the little-endian counter in the first 20 bytes of a seed
/// buffer, wrapping round as repeated increments would.
fn add_to_counter(seedbuf: &mut [u8; 40], mut delta: u64) {
    for byte in seedbuf[..20].iter_mut() {
        if delta == 0 {
            break;
        }
        let sum = u64::from(*byte) + (delta & 0xff);
        *byte = sum as u8;
        delta = (delta >> 8) + (sum >> 8);
    }
}

/// See [`RandomState::lookahead`].
pub struct Lookahead<'a> {
    rs: &'a RandomState,
    delta: u64,
    block: [u8; 20],
}

impl Lookahead<'_> {
    /// The byte that would be drawn after `offset` others.
    pub fn byte(&mut self, offset: u64) -> u8 {
        let at = self.rs.pos as u64 + offset;
        let delta = at / 20;
        if delta != self.delta {
            self.block = self.rs.block_ahead(delta);
            self.delta = delta;
        }
        self.block[(at % 20) as usize]
    }

    /// What `bits(31)` would return after `offset` bytes had been drawn.
    pub fn bits31(&mut self, offset: u64) -> u32 {
        let mut ret = 0u32;
        for i in 0..4 {
            ret = (ret << 8) | u32::from(self.byte(offset + i));
        }
        ret & 0x7fff_ffff
    }
}

impl RandomState {
    /// Creates a generator from an arbitrary seed.
    pub fn new(seed: &[u8]) -> Self {
        let mut seedbuf = [0u8; 40];
        let first = Sha1::digest(seed);
        seedbuf[..20].copy_from_slice(&first);
        let second = Sha1::digest(&seedbuf[..20]);
        seedbuf[20..].copy_from_slice(&second);
        let databuf = Sha1::digest(&seedbuf);
        RandomState { seedbuf, databuf, pos: 0 }
    }

    /// Returns `bits` random bits (at most the width of a C `unsigned long`).
    pub fn bits(&mut self, bits: c_int) -> c_ulong {
        let mut ret: c_ulong = 0;
        let mut n = 0;
        while n < bits {
            if self.pos >= 20 {
                // Increment the first 20 bytes of the seed as a little-endian
                // counter, then hash again for the next 20 bytes of output.
                for byte in self.seedbuf[..20].iter_mut() {
                    if *byte != 0xFF {
                        *byte += 1;
                        break;
                    }
                    *byte = 0;
                }
                self.databuf = Sha1::digest(&self.seedbuf);
                self.pos = 0;
            }
            ret = (ret << 8) | c_ulong::from(self.databuf[self.pos as usize]);
            self.pos += 1;
            n += 8;
        }
        // Written this way round in C so that bits == 32 is well defined
        // where `unsigned long` is 32 bits wide; kept identical here.
        let one: c_ulong = 1;
        let mask = (one << ((bits - 1) as u32)).wrapping_mul(2).wrapping_sub(1);
        ret & mask
    }

    /// The 20 bytes of output `delta` blocks on from the current one.
    fn block_ahead(&self, delta: u64) -> [u8; 20] {
        if delta == 0 {
            return self.databuf;
        }
        let mut seedbuf = self.seedbuf;
        add_to_counter(&mut seedbuf, delta);
        Sha1::digest(&seedbuf)
    }

    /// A view of the bytes still to come, for reading some of them out
    /// of turn without consuming any. Each block of 20 bytes is the hash
    /// of a counter, so any of them can be worked out directly.
    pub fn lookahead(&self) -> Lookahead<'_> {
        Lookahead { rs: self, delta: 0, block: self.databuf }
    }

    /// Discards the next `n` bytes of output, leaving the generator
    /// exactly as if they had been drawn eight bits at a time.
    pub fn skip_bytes(&mut self, n: u64) {
        let end = self.pos as u64 + n;
        if end <= 20 {
            self.pos = end as c_int;
            return;
        }
        // Drawing the last of these bytes leaves the generator on the
        // block that byte came from.
        let delta = (end - 1) / 20;
        add_to_counter(&mut self.seedbuf, delta);
        self.databuf = Sha1::digest(&self.seedbuf);
        self.pos = (end - delta * 20) as c_int;
    }

    /// Returns a uniformly distributed number in `0..limit`.
    pub fn upto(&mut self, limit: c_ulong) -> c_ulong {
        let mut bits: c_int = 0;
        while (limit >> bits) != 0 {
            bits += 1;
        }
        bits += 3;
        assert!(bits < 32, "random_upto limit too large");

        let max: c_ulong = 1 << bits;
        let divisor = max / limit;
        let max = limit * divisor;
        loop {
            let data = self.bits(bits);
            if data < max {
                return data / divisor;
            }
        }
    }

    /// Shuffles a slice exactly as `shuffle` in `misc.c` does.
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = self.upto(i as c_ulong + 1) as usize;
            if j != i {
                items.swap(i, j);
            }
        }
    }

    /// Encodes the state as hex, as stored in saved games.
    pub fn encode(&self) -> [u8; 122] {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = [0u8; 122];
        let bytes =
            self.seedbuf.iter().chain(self.databuf.iter()).copied().chain(core::iter::once(self.pos as u8));
        for (i, b) in bytes.enumerate() {
            out[i * 2] = HEX[(b >> 4) as usize];
            out[i * 2 + 1] = HEX[(b & 15) as usize];
        }
        out
    }

    /// Decodes a state written by [`RandomState::encode`]. As in C, this is
    /// forgiving: unexpected characters count as zero and anything past the
    /// end is ignored.
    pub fn decode(input: &[u8]) -> Self {
        let mut state = RandomState { seedbuf: [0; 40], databuf: [0; 20], pos: 0 };
        let mut byte: c_int = 0;
        let mut digits = 0;
        let mut pos = 0usize;
        for &ch in input {
            let v = match ch {
                b'0'..=b'9' => ch - b'0',
                b'A'..=b'F' => ch - b'A' + 10,
                b'a'..=b'f' => ch - b'a' + 10,
                _ => 0,
            };
            byte = (byte << 4) | c_int::from(v);
            digits += 1;
            if digits == 2 {
                if pos < 40 {
                    state.seedbuf[pos] = byte as u8;
                    pos += 1;
                } else if pos < 60 {
                    state.databuf[pos - 40] = byte as u8;
                    pos += 1;
                } else if pos == 60 && byte <= 20 {
                    state.pos = byte;
                }
                byte = 0;
                digits = 0;
            }
        }
        state
    }
}

// ---------------------------------------------------------------------------
// C interface: the functions `random.c` used to provide.

unsafe fn bytes<'a>(p: *const c_void, len: c_int) -> &'a [u8] {
    if p.is_null() || len <= 0 {
        &[]
    } else {
        core::slice::from_raw_parts(p as *const u8, len as usize)
    }
}

fn boxed(state: RandomState) -> *mut RandomState {
    unsafe {
        let p = sys::c_alloc(core::mem::size_of::<RandomState>()) as *mut RandomState;
        p.write(state);
        p
    }
}

/// # Safety
/// `s` must point to writable storage for a `SHA_State`.
#[no_mangle]
pub unsafe extern "C" fn SHA_Init(s: *mut Sha1) {
    s.write(Sha1::new());
}

/// # Safety
/// `s` must have been initialised with `SHA_Init`; `p` must point to `len` bytes.
#[no_mangle]
pub unsafe extern "C" fn SHA_Bytes(s: *mut Sha1, p: *const c_void, len: c_int) {
    (*s).update(bytes(p, len));
}

/// # Safety
/// `s` must have been initialised with `SHA_Init`; `output` must have room for 20 bytes.
#[no_mangle]
pub unsafe extern "C" fn SHA_Final(s: *mut Sha1, output: *mut c_uchar) {
    let digest = (*s).finish();
    core::ptr::copy_nonoverlapping(digest.as_ptr(), output, 20);
}

/// # Safety
/// `p` must point to `len` bytes; `output` must have room for 20 bytes. The two may overlap.
#[no_mangle]
pub unsafe extern "C" fn SHA_Simple(p: *const c_void, len: c_int, output: *mut c_uchar) {
    let digest = Sha1::digest(bytes(p, len));
    core::ptr::copy_nonoverlapping(digest.as_ptr(), output, 20);
}

/// # Safety
/// `seed` must point to `len` bytes.
#[no_mangle]
pub unsafe extern "C" fn random_new(seed: *const c_char, len: c_int) -> *mut RandomState {
    boxed(RandomState::new(bytes(seed as *const c_void, len)))
}

/// # Safety
/// `tocopy` must be a live state from this module.
#[no_mangle]
pub unsafe extern "C" fn random_copy(tocopy: *mut RandomState) -> *mut RandomState {
    boxed((*tocopy).clone())
}

/// # Safety
/// `state` must be a live state from this module.
#[no_mangle]
pub unsafe extern "C" fn random_bits(state: *mut RandomState, bits: c_int) -> c_ulong {
    (*state).bits(bits)
}

/// # Safety
/// `state` must be a live state from this module.
#[no_mangle]
pub unsafe extern "C" fn random_upto(state: *mut RandomState, limit: c_ulong) -> c_ulong {
    (*state).upto(limit)
}

/// # Safety
/// `state` must be null or a state from this module that is not used again.
#[no_mangle]
pub unsafe extern "C" fn random_free(state: *mut RandomState) {
    sys::free(state as *mut c_void);
}

/// Returns a string the caller releases with `sfree`.
///
/// # Safety
/// `state` must be a live state from this module.
#[no_mangle]
pub unsafe extern "C" fn random_state_encode(state: *mut RandomState) -> *mut c_char {
    sys::c_string(&(*state).encode())
}

/// # Safety
/// `input` must be a NUL-terminated string.
#[no_mangle]
pub unsafe extern "C" fn random_state_decode(input: *const c_char) -> *mut RandomState {
    let text = core::ffi::CStr::from_ptr(input).to_bytes();
    boxed(RandomState::decode(text))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn sha1_matches_published_test_vectors() {
        assert_eq!(hex(&Sha1::digest(b"")), "da39a3ee5e6b4b0d3255bfef95601890afd80709");
        assert_eq!(hex(&Sha1::digest(b"abc")), "a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(
            hex(&Sha1::digest(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
            "84983e441c3bd26ebaae4aa1f95129e5e54670f1"
        );
        let million_a = vec![b'a'; 1_000_000];
        assert_eq!(hex(&Sha1::digest(&million_a)), "34aa973cd4c4daa4f61eeb2bdbad27316534016f");
    }

    #[test]
    fn sha1_is_the_same_however_the_input_is_split() {
        let data: Vec<u8> = (0..1000u32).map(|i| (i * 7 + 3) as u8).collect();
        let whole = Sha1::digest(&data);
        for chunk in [1, 3, 55, 56, 63, 64, 65, 127, 128, 500] {
            let mut s = Sha1::new();
            for piece in data.chunks(chunk) {
                s.update(piece);
            }
            assert_eq!(s.finish(), whole, "chunk size {chunk}");
        }
    }

    #[test]
    fn upto_stays_in_range_and_reaches_every_value() {
        let mut rs = RandomState::new(b"range");
        for limit in [1, 2, 3, 7, 10, 100, 1000] {
            let mut seen = vec![false; limit];
            for _ in 0..limit * 200 {
                let v = rs.upto(limit as c_ulong) as usize;
                assert!(v < limit);
                seen[v] = true;
            }
            assert!(seen.iter().all(|&s| s), "limit {limit}");
        }
    }

    #[test]
    fn bits_never_exceed_the_requested_width() {
        let mut rs = RandomState::new(b"bits");
        for bits in 1..=32 {
            for _ in 0..200 {
                let v = rs.bits(bits);
                assert!(v < (1u64 << bits), "{bits} bits gave {v}");
            }
        }
    }

    #[test]
    fn skipping_matches_drawing() {
        // From every position within a block, skipping any number of
        // bytes leaves exactly the state that drawing them would.
        for start in 0..45 {
            for n in 0..130u64 {
                let mut drawn = RandomState::new(b"skip");
                let mut skipped = RandomState::new(b"skip");
                for _ in 0..start {
                    drawn.bits(8);
                    skipped.bits(8);
                }
                for _ in 0..n {
                    drawn.bits(8);
                }
                skipped.skip_bytes(n);
                assert_eq!(drawn.encode(), skipped.encode(), "start {start} skip {n}");
                assert_eq!(drawn.bits(31), skipped.bits(31));
            }
        }
    }

    #[test]
    fn skipping_carries_through_the_counter() {
        let mut drawn = RandomState::new(b"carry");
        let mut skipped = RandomState::new(b"carry");
        // Put both just short of a carry out of the counter's low bytes.
        for rs in [&mut drawn, &mut skipped] {
            rs.seedbuf[0] = 0xfe;
            rs.seedbuf[1] = 0xff;
            rs.seedbuf[2] = 0xff;
        }
        for _ in 0..20 * 300 + 7 {
            drawn.bits(8);
        }
        skipped.skip_bytes(20 * 300 + 7);
        assert_eq!(drawn.encode(), skipped.encode());
    }

    #[test]
    fn lookahead_reads_bytes_out_of_turn() {
        for start in [0, 1, 19, 20, 21, 39] {
            let mut rs = RandomState::new(b"peek");
            for _ in 0..start {
                rs.bits(8);
            }
            let before = rs.encode();
            let mut ahead = rs.lookahead();
            // Out of order, and back again.
            let offsets = [200u64, 0, 3, 19, 20, 21, 77, 4, 396, 1, 80];
            let seen: Vec<u8> = offsets.iter().map(|&o| ahead.byte(o)).collect();
            let words: Vec<u32> = [0u64, 4, 36, 18, 400].iter().map(|&o| ahead.bits31(o)).collect();
            assert_eq!(rs.encode(), before, "nothing was consumed");

            let stream: Vec<u8> = (0..410).map(|_| rs.bits(8) as u8).collect();
            for (&o, &b) in offsets.iter().zip(&seen) {
                assert_eq!(stream[o as usize], b, "start {start} offset {o}");
            }
            for (&o, &word) in [0usize, 4, 36, 18, 400].iter().zip(&words) {
                let want = u32::from_be_bytes([stream[o], stream[o + 1], stream[o + 2], stream[o + 3]])
                    & 0x7fff_ffff;
                assert_eq!(word, want);
            }
        }
    }

    #[test]
    fn encode_and_decode_round_trip() {
        let mut rs = RandomState::new(b"round trip");
        for step in 0..50 {
            let encoded = rs.encode();
            let mut copy = RandomState::decode(&encoded);
            assert_eq!(copy.encode(), encoded, "step {step}");
            for _ in 0..7 {
                assert_eq!(copy.bits(13), rs.clone().bits(13));
                rs.bits(13);
                copy = rs.clone();
            }
        }
    }

    #[test]
    fn decode_tolerates_junk() {
        let state = RandomState::decode(b"zz!");
        assert_eq!(state.seedbuf[0], 0);
        // A position beyond the buffer is ignored rather than trusted.
        let mut text = vec![b'0'; 120];
        text.extend_from_slice(b"ff");
        assert_eq!(RandomState::decode(&text).pos, 0);
    }

    /// The same seed must always give the same numbers: these values were
    /// produced by the original C implementation.
    #[test]
    fn known_sequence_for_a_fixed_seed() {
        let mut rs = RandomState::new(b"123456789012345");
        let got: Vec<c_ulong> = (0..8).map(|_| rs.upto(1000)).collect();
        assert_eq!(got, KNOWN_UPTO_1000);
    }

    const KNOWN_UPTO_1000: [c_ulong; 8] = [689, 48, 596, 825, 765, 914, 982, 405];
}

/// Direct comparison with the original C, built by `build.rs` under the
/// `c-reference` feature with its symbols renamed to `cref_*`.
#[cfg(all(test, feature = "c-reference"))]
mod reference_tests {
    use super::*;
    use core::ffi::CStr;

    extern "C" {
        fn cref_SHA_Init(s: *mut Sha1);
        fn cref_SHA_Bytes(s: *mut Sha1, p: *const c_void, len: c_int);
        fn cref_SHA_Final(s: *mut Sha1, output: *mut c_uchar);
        fn cref_SHA_Simple(p: *const c_void, len: c_int, output: *mut c_uchar);
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_copy(state: *mut RandomState) -> *mut RandomState;
        fn cref_random_bits(state: *mut RandomState, bits: c_int) -> c_ulong;
        fn cref_random_upto(state: *mut RandomState, limit: c_ulong) -> c_ulong;
        fn cref_random_free(state: *mut RandomState);
        fn cref_random_state_encode(state: *mut RandomState) -> *mut c_char;
        fn cref_random_state_decode(input: *const c_char) -> *mut RandomState;
    }

    /// A tiny deterministic generator for test inputs, unrelated to the one
    /// under test.
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u32 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) as u32
        }
    }

    #[test]
    fn sha1_matches_c_for_all_short_lengths_and_split_points() {
        let mut lcg = Lcg(1);
        for len in 0..300usize {
            let data: Vec<u8> = (0..len).map(|_| lcg.next() as u8).collect();
            let mut expected = [0u8; 20];
            unsafe { cref_SHA_Simple(data.as_ptr() as *const c_void, len as c_int, expected.as_mut_ptr()) };
            assert_eq!(Sha1::digest(&data), expected, "length {len}");

            // Feed the same data in two pieces to both, comparing the whole
            // state structure afterwards, not just the digest.
            let split = if len == 0 { 0 } else { lcg.next() as usize % (len + 1) };
            let mut ours = Sha1::new();
            let mut theirs = Sha1::new();
            unsafe {
                cref_SHA_Init(&mut theirs);
                cref_SHA_Bytes(&mut theirs, data.as_ptr() as *const c_void, split as c_int);
                cref_SHA_Bytes(&mut theirs, data[split..].as_ptr() as *const c_void, (len - split) as c_int);
            }
            ours.update(&data[..split]);
            ours.update(&data[split..]);
            assert_eq!(ours.h, theirs.h, "length {len} split {split}");
            assert_eq!(ours.blkused, theirs.blkused);
            assert_eq!((ours.lenhi, ours.lenlo), (theirs.lenhi, theirs.lenlo));
            assert_eq!(ours.block[..ours.blkused as usize], theirs.block[..theirs.blkused as usize]);
            let mut their_digest = [0u8; 20];
            unsafe { cref_SHA_Final(&mut theirs, their_digest.as_mut_ptr()) };
            assert_eq!(ours.finish(), their_digest);
        }
    }

    #[test]
    fn generator_matches_c_over_long_mixed_sequences() {
        let mut lcg = Lcg(2);
        for seed_index in 0..200u32 {
            let seed = format!("seed-{seed_index}-{}", lcg.next());
            let mut ours = RandomState::new(seed.as_bytes());
            let theirs = unsafe { cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int) };
            for step in 0..2000 {
                if lcg.next().is_multiple_of(2) {
                    let bits = 1 + (lcg.next() % 32) as c_int;
                    assert_eq!(
                        ours.bits(bits),
                        unsafe { cref_random_bits(theirs, bits) },
                        "{seed} step {step} bits {bits}"
                    );
                } else {
                    let limit = 1 + (lcg.next() % 100_000) as c_ulong;
                    assert_eq!(
                        ours.upto(limit),
                        unsafe { cref_random_upto(theirs, limit) },
                        "{seed} step {step} upto {limit}"
                    );
                }
            }
            let encoded = unsafe { cref_random_state_encode(theirs) };
            assert_eq!(&ours.encode()[..], unsafe { CStr::from_ptr(encoded) }.to_bytes(), "{seed}");
            unsafe {
                sys::free(encoded as *mut c_void);
                cref_random_free(theirs);
            }
        }
    }

    #[test]
    fn states_cross_between_c_and_rust() {
        // A state encoded by either side must carry on identically in the other.
        let mut ours = RandomState::new(b"crossing");
        for _ in 0..37 {
            ours.bits(8);
        }
        let mut text = ours.encode().to_vec();
        text.push(0);
        let theirs = unsafe { cref_random_state_decode(text.as_ptr() as *const c_char) };
        let copy = unsafe { cref_random_copy(theirs) };
        for _ in 0..500 {
            let expected = ours.upto(977);
            assert_eq!(expected, unsafe { cref_random_upto(theirs, 977) });
            assert_eq!(expected, unsafe { cref_random_upto(copy, 977) });
        }
        let encoded = unsafe { cref_random_state_encode(theirs) };
        let back = RandomState::decode(unsafe { CStr::from_ptr(encoded) }.to_bytes());
        assert_eq!(back.encode(), ours.encode());
        unsafe {
            sys::free(encoded as *mut c_void);
            cref_random_free(theirs);
            cref_random_free(copy);
        }
    }

    #[test]
    fn decoding_malformed_text_matches_c() {
        let mut lcg = Lcg(3);
        let alphabet = b"0123456789abcdefABCDEFxyz -";
        for _ in 0..500 {
            let len = lcg.next() as usize % 140;
            let mut text: Vec<u8> =
                (0..len).map(|_| alphabet[lcg.next() as usize % alphabet.len()]).collect();
            let ours = RandomState::decode(&text);
            text.push(0);
            let theirs = unsafe { cref_random_state_decode(text.as_ptr() as *const c_char) };
            let encoded = unsafe { cref_random_state_encode(theirs) };
            assert_eq!(&ours.encode()[..], unsafe { CStr::from_ptr(encoded) }.to_bytes());
            unsafe {
                sys::free(encoded as *mut c_void);
                cref_random_free(theirs);
            }
        }
    }
}
