# Publishing to Google Play

This covers getting a Google Play developer account and putting the app on the store. Google
changes these rules often, so treat the details as a snapshot from November 2026 and check the
linked pages before you start.

## 1. Get a developer account

Sign up at <https://play.google.com/console/signup> with the Google account you want to own the app.

| | Personal account | Organisation account |
| --- | --- | --- |
| Who it is for | An individual or hobbyist | A registered business or other legal entity |
| Fee | 25 USD, once | 25 USD, once |
| Identity check | Government photo ID, and your legal name and address | A D-U-N-S number for the organisation (free from Dun & Bradstreet, can take up to about a month), plus contact details |
| Shown publicly on your store page | Your legal name and country; your full address too if you earn money through Play | Organisation name, address, phone and email |
| Testing before first release | Closed test with 12 testers for 14 days (see step 4) | Not required |

What you will need to hand for a personal account:

1. A Google account with 2-step verification turned on.
2. A card for the 25 USD registration fee.
3. Government ID and a document showing your address. The legal name must match your payments
   profile exactly.
4. A phone number and email address that Google will verify. A separate "developer email" is shown
   to users on the store page, so consider one made for the purpose.
5. A real Android phone or tablet. New personal accounts currently have to confirm they have access to a device
   by signing in to the Play Console mobile app on it.

Verification usually takes a few days. You cannot publish until it is finished.

A personal account is the right choice for this project unless you already have a company.
Changing the account type afterwards is awkward, so if you might publish under a business name,
decide that now.

## 2. Android developer verification

Separately from Play, Google now requires developers to be verified, and each app's package name to
be registered to its developer, before the app can be installed on certified Android devices in a
growing list of countries (it began in Brazil, Indonesia, Singapore and Thailand in September 2026,
with more regions following in 2027). This applies even to apps installed from outside Play.

- If you publish through Play Console and have finished its identity check, you are already
  verified and Play registers eligible apps for you. Check the app's registration status in Play
  Console once it is created.
- If you only want to share the app with a handful of people outside Play, there is a free "limited
  distribution" account that needs no government ID and covers up to 20 devices.

Details: <https://developer.android.com/developer-verification>

## 3. Prepare the app

**Application id.** The app uses `dev.binaryinfinity.puzzles`. An id is permanent once published,
and it cannot be `name.boyle.chris.sgtpuzzles`, which belongs to Chris Boyle's app.

**Name.** Choose a store name that cannot be mistaken for Chris Boyle's listing ("Simon Tatham's
Puzzles"), and say in the description that this is an independent app based on his port and on Simon
Tatham's collection, with links to both. Neither of them is responsible for supporting it.

**Signing.** Create an upload key once and keep it and its passwords somewhere safe and backed up:

```sh
keytool -genkeypair -v -keystore release.keystore -alias upload \
  -keyalg RSA -keysize 4096 -validity 10000
cp keystore.properties.example keystore.properties   # then fill it in
./gradlew bundleRelease     # app/build/outputs/bundle/release/app-release.aab
```

Both files are git-ignored; never commit them. Enrol in Play App Signing when you create the app
(it is the default). Google then holds the real signing key, and a lost upload key can be replaced.

**Target API level.** New apps and updates must currently target Android 16 (API level 36), which
this project does. Google raises the requirement every August:
<https://developer.android.com/google/play/requirements/target-sdk>

**Each release** is a git tag. The build reads its version from the newest `vMAJOR.MINOR.PATCH`
tag (`git describe`): `versionName` is the tag's number (plus the commit count and hash for builds
after it), and `versionCode` is `MAJOR * 10000 + MINOR * 100 + PATCH`, so a later tag always gives
a higher code. With no tag in reach the build is 0.1.0. To release:

1. Move the entries under `## [Unreleased]` in `CHANGELOG.md` to a new `## [X.Y.Z] - date`
   section and merge that.
2. Tag the merge commit and push the tag: `git tag vX.Y.Z && git push origin vX.Y.Z`.
3. The `Release` workflow builds the APK and the bundle, checks the 16 KB page alignment and
   creates a GitHub release holding both, the R8 mapping file and the native symbols, with the
   changelog section as its notes. It fails if the changelog has no section for the tag.

The workflow signs the build when these repository secrets exist (Settings, Secrets and variables,
Actions); without them it publishes unsigned files and says so:

| Secret | Holds |
| --- | --- |
| `RELEASE_KEYSTORE_BASE64` | `base64 -w0 release.keystore` |
| `RELEASE_KEYSTORE_PASSWORD` | the keystore's password |
| `RELEASE_KEY_ALIAS` | the key's alias (`upload` above) |
| `RELEASE_KEY_PASSWORD` | the key's password |

## 4. Create the app and fill in the store listing

In Play Console choose **Create app**, then work through the dashboard checklist:

- **Store listing:** name, short description (80 characters), full description, a 512x512 icon, a
  1024x500 feature graphic and at least two phone screenshots. The CI screenshots are a good start.
- **Privacy policy:** Play asks every app for a privacy policy URL. This app collects nothing and
  has no network permission, so a short page saying exactly that is enough (a file in this
  repository served by GitHub Pages works).
- **Data safety:** declare that no data is collected or shared.
- **Content rating:** complete the questionnaire; a logic puzzle with no user content rates for
  everyone.
- **Target audience, ads, app access, government/financial/health declarations:** answer each one
  (no ads, no restricted content, no login).
- **Category:** Game, Puzzle.

## 5. The closed test (personal accounts created after 13 November 2023)

Before a new personal account can release to production or open testing, Google requires:

- a **closed test** with at least **12 testers** who have opted in,
- who stay opted in for **14 days in a row**.

Practical steps:

1. Upload the `.aab` to **Testing > Closed testing** and send it for review.
2. Add testers by email list or Google Group and send them the opt-in link. They must opt in and
   install from Play. Friends, family and puzzle forums are the usual sources; recruit a few more
   than 12 because anyone who opts out resets their own 14 days.
3. After 14 days, **Apply for production** appears on the dashboard. The form asks about how the
   test went and what you changed. Review normally takes about a week.

Internal testing (up to 100 testers, no review) is available straight away and is useful for your
own devices, but does not count toward the requirement.

Details: <https://support.google.com/googleplay/android-developer/answer/14151465>

## 6. Release

Once production access is granted: **Production > Create new release**, upload the bundle, write
release notes, choose countries, and roll out. First reviews can take up to a week; later updates
are usually faster.

## Without Google Play

The APK built by CI, or by `./gradlew assembleRelease` with your keystore, can be installed
directly, attached to a GitHub release, or submitted to F-Droid, which builds from source and
suits a fully open, tracker-free app like this one. Developer verification (step 2) still applies
to direct installs in the countries where it is enforced.
