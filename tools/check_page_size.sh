#!/usr/bin/env bash
# Checks that every native library in an APK can be loaded on a device
# with 16 KB memory pages: each loadable segment of a 64-bit library must
# be aligned to 16384 bytes or more. (Google Play asks for this; see
# https://developer.android.com/guide/practices/page-sizes.)
#
# usage: tools/check_page_size.sh app.apk
set -euo pipefail
apk=$1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
unzip -q -o "$apk" 'lib/*' -d "$dir"
bad=0
seen=0
for so in "$dir"/lib/arm64-v8a/*.so "$dir"/lib/x86_64/*.so; do
    [ -e "$so" ] || continue
    seen=$((seen + 1))
    # The last column of a LOAD line is its alignment, in hex.
    while read -r align; do
        if [ $((align)) -lt 16384 ]; then
            echo "${so#"$dir"/}: a segment is aligned to $align, less than 0x4000"
            bad=1
        fi
    done < <(readelf -lW "$so" | awk '$1 == "LOAD" { print $NF }')
done
if [ "$seen" -eq 0 ]; then
    echo "no 64-bit native libraries found in $apk"
    exit 1
fi
[ "$bad" -eq 0 ] && echo "$seen 64-bit native libraries are aligned for 16 KB pages"
exit "$bad"
