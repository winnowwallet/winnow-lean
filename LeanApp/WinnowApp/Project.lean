import LeanNativeShell.Manifest

/-! The Winnow app's Xcode project, from LeanNative's app manifest: `lake exe ios-project` (IosProject.lean)
writes its XcodeGen spec, and LeanNative's framework/native/ci/build-ios runs it. The app never imports this
module, so none of it is in the app; records-test checks the background identifiers against
`WinnowApp.Real` (testBackgroundIdentifiersAreDeclaredInBuiltApplication).

What every LeanNative app has (the printed shell, the C shim and Lean's C as sources, the scene delegate,
Lean's headers and retargeted libraries, `-O3`, ad-hoc signing and arm64 only in the simulator) comes from
the framework. What the capabilities in `uses` need is checked at generation: a Face ID, Bluetooth,
background-task or CloudKit use without its usage text or entitlement is refused. -/

namespace WinnowApp
open LeanNativeShell

def manifest : Manifest where
  name := "WinnowLean"
  displayName := "Winnow"
  -- the Swift app's identity, which this app replaces on TestFlight: the same bundle identifier and team,
  -- meant to let an update keep an installed wallet's Keychain items and files (0.9.0 (1) ran over an
  -- installed Swift build: PORT.md, layer 10)
  bundleId := "com.btcswift.app"
  team := some "2858MX5336"
  -- release.yml sets both from the tag, as xcodebuild arguments
  version := .settings "0.1.0" "1"
  -- as upstream: the iPad app also runs on Apple silicon Macs ("Designed for iPad"); no Mac Catalyst build
  mac := .designedForiPad
  -- upstream's orientations: portrait on iPhone, all four on iPad
  orientations := some ([.portrait], [.portrait, .portraitUpsideDown, .landscapeLeft, .landscapeRight])
  -- upstream's Assets.xcassets: one 1024 pt icon; Xcode makes the other sizes
  icon := some "Assets.xcassets"
  resources := [
    -- the design papers, bundled as the Swift app bundles them (shown by the `page` node)
    "../../docs/site.css", "../../docs/mobile.html", "../../docs/read-side.html",
    "../../docs/write-side.html", "../../docs/import.html",
    -- the census list this build ships (CensusCatalog.bundled reads peers.json beside the executable),
    -- fetched by scripts/import-census (scripts/build-ios runs it when the list is missing)
    "../../build/census/peers.json"]
  uses := ["auth", "auth.end", "keychain.*", "build", "clipboard.*", "paths", "exclude-from-backup", "http.get", "open", "appearance",
           "ble.*", "bgtask.*", "cloudkit.*"]
  usage := [
    ("NSFaceIDUsageDescription", "Approve payments and reveal your recovery words."),
    -- a paired Ledger signs multisig spends over the shell's ble.* capabilities (upstream's text), and the
    -- home looks for one nearby (`ble.scan`, the nearby card; onboarding's Bluetooth card asks first)
    ("NSBluetoothAlwaysUsageDescription",
     "Winnow notices a Ledger nearby while it is open, and talks to your Ledger over Bluetooth to have it sign multisig payments you approve on its screen."),
    -- Automatic routing asks Tailscale's MagicDNS and probes the gateways it names (upstream's text)
    ("NSLocalNetworkUsageDescription",
     "Winnow checks your Tailscale gateways and connects to Bitcoin nodes you configure.")]
  -- background chain checks (WinnowApp/Real/BackgroundSync.lean): iOS decides when refresh and processing
  -- run; each is one bounded scan with the foreground's routing. The wildcard identifiers are iOS 26's
  -- BGContinuedProcessingTask (`bgtask.continue`), letting a user-started sync or lock search finish after
  -- leaving the app.
  backgroundTasks := [("com.btcswift.winnow.chain-refresh", .refresh),
                      ("com.btcswift.winnow.chain-processing", .processing),
                      ("com.btcswift.app.chain-sync.*", .continued),
                      ("com.btcswift.app.lock-search.*", .continued)]
  -- automatic iCloud backup (WinnowApp/Real/CloudBackup.lean): the private database of upstream's container
  -- (CloudKit/schema.ckdb's WalletBackup records)
  iCloudContainers := ["iCloud.com.btcswift.app"]
  -- the shell draws squarer, as the site's card is: rows on the page under ruled headers, rectangular
  -- buttons; its text stays in the system font (Hiragino Sans, tried here, cut the descenders off: its g
  -- hangs below the line height the font declares)
  info := [("ITSAppUsesNonExemptEncryption", false), ("LNShape", "square")]
  -- the tint every button, link and symbol draws in (Assets.xcassets/AccentColor): in dark the Bitcoin
  -- orange of winnowwallet.com, in light the system's blue, as the app was before it had an accent
  settings := [("ASSETCATALOG_COMPILER_GLOBAL_ACCENT_COLOR_NAME", "AccentColor"),
    -- Lean's generated C as `lake` builds it: with NDEBUG, so `lean.h`'s assertions are compiled out. The
    -- framework's project sets -O3 and not this, which left every build of the app, Release included, checking
    -- an assertion at each object access (188 call sites in one file of field arithmetic); with it the app's
    -- build measures the same as lake's (an addition 8 ns where it was 19, a point multiplication 174 µs where
    -- it was 257). Every test executable in CI is built by lake, so this is also the configuration that is
    -- tested.
    ("GCC_PREPROCESSOR_DEFINITIONS", Lean.Json.arr #[Lean.Json.str "NDEBUG=1", Lean.Json.str "$(inherited)"])]
  -- the UI test target holds only LeanNative's test kit and its journey driver (LNDriver): the journeys are Lean,
  -- on the Mac (Journeys.lean), run by scripts/journeys (CI: LeanNative's ui-tests with scripts/ui-fixture)
  -- against a regtest fixture
  uiTests := some { sources := [] }

end WinnowApp
