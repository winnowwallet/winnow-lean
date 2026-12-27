import Winnow.IO
import Winnow.Wallet.ExportStagingFile
import TestKit.Check
import TestKit.FakeNode
import TestKit.Regtest
open Winnow Winnow.Net Winnow.IO Lean TestKit TestKit.Regtest

/-! `io-test`: integration tests of the I/O area against a disposable regtest bitcoind.

Starts `bitcoind -regtest` (temp datadir, random free ports, `-blockfilterindex -peerblockfilters`),
then checks, through the Lean I/O layer only: the handshake; header sync to the node's tip over
several getheaders batches, and the headers.bin round trip; a reorg (invalidateblock + more work) and a
stale equal-work sibling; compact-filter download with a match for a script the test funded, the pinned
filter headers equal to the node's `getblockfilter`, filters.json round trip and a rollback on the
reorg; the mempool window seeing a new transaction; broadcast of a raw transaction the node then holds
in its mempool, a reorg under it making it pending again (rolled back, saved, announced, confirmed again);
peers.json and broadcast.json round trips. Fake peers that never ask for an announced transaction: the
announcement timeout naming each peer, and a relay-only session ending with `seatsGone`. Fake peers that
misbehave or go quiet: a burst past its byte bound, the keepalive and a silent peer, a pool replacing a peer it
lost, and filter votes that split or that one source class carries. The network findings of the review in
#92 (`hardeningChecks`): the framer's read offset, a subscriber's queue bounded by bytes, the mempool
window's share per peer, `getdata` answered only for a peer that was told, a broadcast started beside
another change to the pending set, the header sync's turn of seats, a peer rested for filters that fail a
scan, and a pin that two source classes contradict rewound. Offline policy
checks: HTTP permits and redirects against a local Python server through the curl fetch, seed filtering
and dns-json, the census catalog (the list each build ships). The node is killed by PID at the end, also on failure. -/

def runNet {α} (what : String) (x : NetM α) : IO α := do
  match ← x.attempt with
  | .ok a => return a
  | .error e => throw (IO.userError s!"{what}: {e}")

/-! ## The node -/

def TestKit.Regtest.Node.endpoint (n : Node) : PeerEndpoint := { host := "127.0.0.1", port := n.p2p }

def jsonStr (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-! ## Offline checks -/

/-- Every case of the I/O layer's errors (`NetError` and each error it carries) with its `name` and the text the
app shows, as the Swift app words it (the Swift sources at 9cca3fc: PeerConnection, PeerPool, HeaderChain,
FilterSync, RangeScan, TxBroadcaster, RoutedHTTPClient). `FramingError`/`WireError` read as Foundation's default
text and a URLSession failure as `transport`. -/
def errorTexts : List (NetError × String × String) := [
  (.peer .timeout, "timeout",
    "The peer did not answer in time."),
  (.peer .notConnected, "notConnected",
    "The connection to the peer was not open."),
  (.peer (.disconnected "EOF"), "disconnected",
    "The peer disconnected (EOF)."),
  (.peer (.handshakeFailed "no verack"), "handshakeFailed",
    "The peer handshake failed (no verack)."),
  (.peer (.missingCompactFilters 1033), "missingCompactFilters",
    "The peer does not serve compact block filters (services 1033)."),
  (.peer (.protocolViolation "bad inv"), "protocolViolation",
    "The peer violated the protocol (bad inv)."),
  (.framing .badMagic, "badMagic",
    "A peer sent a message that could not be understood."),
  (.framing .badCommand, "badCommand",
    "A peer sent a message that could not be understood."),
  (.framing (.payloadTooLarge 33554433), "payloadTooLarge",
    "A peer sent a message that could not be understood."),
  (.framing (.checksumMismatch "tx"), "checksumMismatch",
    "A peer sent a message that could not be understood."),
  (.headers .doesNotConnect, "doesNotConnect",
    "A peer sent block headers that do not connect to the known Bitcoin chain."),
  (.headers (.invalidTarget 7), "invalidTarget",
    "A peer sent an invalid proof-of-work target at block 7."),
  (.headers (.targetAbovePowLimit 8), "targetAbovePowLimit",
    "A peer sent an impossibly easy proof-of-work target at block 8."),
  (.headers (.insufficientProofOfWork 9), "insufficientProofOfWork",
    "A peer sent a header without enough proof of work at block 9."),
  (.headers (.unexpectedDifficulty 2016), "unexpectedDifficulty",
    "A peer sent the wrong proof-of-work difficulty at block 2016."),
  (.headers (.timestampTooFarInFuture 11), "timestampTooFarInFuture",
    "A peer sent a block header dated too far in the future at block 11."),
  (.headers .reorgWithoutMoreWork, "reorgWithoutMoreWork",
    "A peer offered an older or weaker Bitcoin chain."),
  (.headers (.storageCorrupt "short read"), "storageCorrupt",
    "The saved block-header data is damaged (short read)."),
  (.headers (.storageUnavailable "disk full"), "storageUnavailable",
    "Winnow could not read or save its local block-header data (disk full)."),
  (.headers (.badPeerResponse "empty headers"), "badPeerResponse",
    "A peer returned an invalid block-header response (empty headers)."),
  (.headers (.startMismatch 0 800000), "startMismatch",
    "The stored chain starts at block 0 but this setting needs one starting at 800000."),
  (.headers (.checkpointMismatch 959616), "checkpointMismatch",
    "A peer sent a Bitcoin chain that does not pass through the known block at height 959616."),
  (.headers (.forkBelowCheckpoint 959000), "forkBelowCheckpoint",
    "A peer offered a Bitcoin chain that rewrites settled blocks, from block 959000."),
  (.headers (.timestampNotAfterMedianTime 12), "timestampNotAfterMedianTime",
    "A peer sent a block header dated before the blocks under it at block 12."),
  (.pool .noPeers, "noPeers",
    "No Bitcoin peers are available for block-header sync."),
  (.pool .relayOnly, "relayOnly",
    "Winnow is keeping Bitcoin peers connected only to finish relaying a payment. Resume syncing to download block headers."),
  (.pool (.exhausted 1 "timeout"), "exhausted",
    "Winnow tried 1 Bitcoin peer, but none supplied a usable block-header chain. Last error: timeout"),
  (.pool (.exhausted 3 "timeout"), "exhausted",
    "Winnow tried 3 Bitcoin peers, but none supplied a usable block-header chain. Last error: timeout"),
  (.pool (.allPeersCoolingDown 1 "timeout"), "allPeersCoolingDown",
    "1 Bitcoin peer was slow to answer and is being rested briefly. Syncing will resume on its own. Last error: timeout"),
  (.pool (.allPeersCoolingDown 2 "timeout"), "allPeersCoolingDown",
    "2 Bitcoin peers were slow to answer and are being rested briefly. Syncing will resume on its own. Last error: timeout"),
  (.filters .busy, "busy",
    "Finishing sync. Try loading the payment again in a moment."),
  (.filters .noPeers, "noPeers",
    "No Bitcoin peers are available for compact-filter synchronization."),
  (.filters .relayOnly, "relayOnly",
    "Winnow is keeping Bitcoin peers connected only to finish relaying a payment. Resume syncing to scan for new blocks."),
  (.filters (.crossCheckUnavailable "one source"), "crossCheckUnavailable",
    "Winnow could not check this scan against connections from different sources (one source). Nothing was scanned; it will try again as the peer pool changes."),
  (.filters (.peersCoolingDown 1), "peersCoolingDown",
    "1 Bitcoin peer is resting briefly after a slow reply. Scanning will resume on its own."),
  (.filters (.peersCoolingDown 2), "peersCoolingDown",
    "2 Bitcoin peers are resting briefly after a slow reply. Scanning will resume on its own."),
  (.filters (.checkpointMismatch "split"), "checkpointMismatch",
    "Bitcoin peers disagreed about compact-filter checkpoints (split)."),
  (.filters (.badPeerResponse "missing cfilters"), "badPeerResponse",
    "A Bitcoin peer returned invalid compact-filter data (missing cfilters)."),
  (.filters (.filterHeaderMismatch 12), "filterHeaderMismatch",
    "A compact filter did not match its authenticated header at block 12."),
  (.filters .unexpectedBlockHash, "unexpectedBlockHash",
    "A Bitcoin peer returned a compact filter for a block Winnow did not request."),
  (.filterStorage .unreadable, "unreadable",
    "Winnow could not read its compact-filter progress file. Scanning is stopped so wallet history is not skipped."),
  (.filterStorage (.tooLarge 1048576), "tooLarge",
    "The compact-filter progress file is unexpectedly large (limit: 1048576 bytes). Scanning is stopped."),
  (.filterStorage (.damaged "bad json"), "damaged",
    "The compact-filter progress file is damaged (bad json). Scanning is stopped; Winnow will not replace it automatically."),
  (.filterStorage .writeFailed, "writeFailed",
    "Winnow could not safely save compact-filter progress. The scan frontier was not advanced."),
  (.filterStorage (.frontierBeforeWallet 5 10), "frontierBeforeWallet",
    "Saved compact-filter progress starts at block 5, behind the wallet's required block 10. Scanning is stopped."),
  (.filterStorage (.frontierBeyondTip 20 15), "frontierBeyondTip",
    "Saved compact-filter progress points to block 20, beyond the validated chain tip 15. Scanning is stopped."),
  (.range (.invalidRange 9 3), "invalidRange",
    "Winnow was asked to scan blocks 9 to 3, which is not a range it can scan."),
  (.range .noWatchScripts, "noWatchScripts",
    "A block range scan needs at least one script to look for."),
  (.range (.rangeTooWide 60000 50000), "rangeTooWide",
    "That restore would scan 60000 blocks, past the 50000-block limit for one range."),
  (.range (.tooManyScripts 600 500), "tooManyScripts",
    "That restore looks for 600 scripts, past the limit of 500."),
  (.range (.tooManyIterations 4 1), "tooManyIterations",
    "That restore has already rescanned its range 1 time and asked for pass 4."),
  (.range (.tooManyIterations 4 3), "tooManyIterations",
    "That restore has already rescanned its range 3 times and asked for pass 4."),
  (.range (.filterBytesExhausted 900 800), "filterBytesExhausted",
    "The restore scan reached its data limit (900 of 800 bytes of compact filters). It can be resumed."),
  (.range (.runTimedOut 90000), "runTimedOut",
    "The restore scan reached its time limit (90.0 seconds). It can be resumed."),
  (.range (.rangeBelowChain 5 10), "rangeBelowChain",
    "The restore scan starts at block 5, below block 10, which is the first block Winnow holds a header for."),
  (.range (.rangeAboveChain 30 20), "rangeAboveChain",
    "The restore scan ends at block 30, above the validated chain tip 20."),
  (.range (.rangeSpansNoCheckpoint 100 200), "rangeSpansNoCheckpoint",
    "Blocks 100 to 200 hold no filter checkpoint, and Winnow has no verified filter header below them, so nothing could check what a peer sent. Scan a wider range."),
  (.range .recordUnreadable, "recordUnreadable",
    "Winnow could not read the restore scan's progress file. The scan is stopped so a payment is not skipped."),
  (.range (.recordTooLarge 1048576), "recordTooLarge",
    "The restore scan's progress file is unexpectedly large (limit: 1048576 bytes). The scan is stopped."),
  (.range (.recordDamaged "bad json"), "recordDamaged",
    "The restore scan's progress file is damaged (bad json). The scan is stopped; Winnow will not replace it automatically."),
  (.range .recordWriteFailed, "recordWriteFailed",
    "Winnow could not safely save the restore scan's progress. Nothing was recorded for this batch."),
  (.broadcast .invalidFeeRate, "invalidFeeRate",
    "The transaction fee rate must be a positive, finite number within Bitcoin's monetary range."),
  (.broadcast .stopped, "stopped",
    "This transaction relay session has stopped. Reconnect before changing relay state."),
  (.broadcastStorage .unreadable, "unreadable",
    "Winnow could not read its pending-transaction file. Relay is stopped until local storage is available."),
  (.broadcastStorage (.tooLarge 1048576), "tooLarge",
    "The pending-transaction file is unexpectedly large (limit: 1048576 bytes). Relay is stopped to protect the wallet."),
  (.broadcastStorage (.damaged "bad json"), "damaged",
    "The pending-transaction file is damaged (bad json). Relay is stopped; Winnow will not discard or replay its entries."),
  (.broadcastStorage (.unsupportedVersion 9), "unsupportedVersion",
    "The pending-transaction file uses unsupported version 9. Update Winnow before relaying transactions."),
  (.broadcastStorage .writeFailed, "writeFailed",
    "Winnow could not safely save pending transaction state. The relay change was not accepted."),
  (.wire (.truncated 4 1), "truncated",
    "A peer sent invalid Bitcoin protocol data."),
  (.wire (.trailingBytes 2), "trailingBytes",
    "A peer sent invalid Bitcoin protocol data."),
  (.wire .invalidVarInt, "invalidVarInt",
    "A peer sent invalid Bitcoin protocol data."),
  (.wire (.malformed "bad script"), "malformed",
    "A peer sent invalid Bitcoin protocol data."),
  (.http .unavailable, "unavailable",
    "The network service is unavailable."),
  (.http .response, "response",
    "The server returned an unreadable response."),
  (.http .tooLarge, "tooLarge",
    "The server response was too large."),
  (.http .redirect, "redirect",
    "The server redirected to an unsupported location."),
  (.http (.status 503), "HTTPFailure",
    "The server returned HTTP 503."),
  (.http (.transport "offline"), "URLError",
    "The network request failed (offline)."),
  (.http .cancelled, "cancelled",
    "The request was cancelled."),
  (.cancelled, "cancelled",
    "The operation was cancelled."),
  (.other "socket closed", "other",
    "socket closed")]

/-- Swift's `"\(error)"` for a `WireError`, which a peer's protocol violation quotes (`wireErrorText`). -/
def wireTexts : List (Winnow.WireError × String) := [
  (.truncated 4 1, "truncated(expected: 4, remaining: 1)"),
  (.trailingBytes 2, "trailingBytes(2)"),
  (.invalidVarInt, "invalidVarInt"),
  (.malformed "bad script", "malformed(\"bad script\")")]

/-- `errorTexts` and `wireTexts`: each case's name and the text the app shows. -/
def errorTextChecks : IO Unit := do
  for (e, name, text) in errorTexts do
    check s!"error name: {name}" (e.name == name) e.name
    check s!"error text: {name}" (e.description == text) e.description
  for (w, text) in wireTexts do
    check s!"wire error text: {w.name}" (wireErrorText w == text) (wireErrorText w)

/-- `parseURL`, `ParsedURL.render`, and `resolveLocation` edge cases (`Winnow/IO/Http.lean`). -/
def urlParserChecks : IO Unit := do
  -- control characters and spaces rejected
  check "parseURL: rejects space, control chars, and DEL"
    ((parseURL "https://a b/x").isNone &&
     (parseURL "https://a\tb/x").isNone &&
     (parseURL "https://a\nb/x").isNone &&
     (parseURL s!"https://a{Char.ofNat 0x7F}/x").isNone)
  -- missing colon, empty/bad scheme, missing `//`
  check "parseURL: rejects missing colon, empty or invalid scheme, and missing //"
    ((parseURL "example.com/path").isNone &&
     (parseURL "://example.com/x").isNone &&
     (parseURL "1http://example.com/x").isNone &&
     (parseURL "ht_tp://example.com/x").isNone &&
     (parseURL "http:example.com/x").isNone &&
     (parseURL "http:/example.com/x").isNone)
  check "parseURL: accepts RFC 3986 scheme punctuation (+, -, .)"
    (parseURL "my+s-c.1://example.com" == some { scheme := "my+s-c.1", host := "example.com" })
  -- userinfo: user-only, user:pass, and multiple `@`
  check "parseURL: userinfo user-only, user:pass, and multiple @"
    (parseURL "https://alice@example.com/x" ==
       some { scheme := "https", user := some "alice", password := none, host := "example.com", rest := "/x" } &&
     parseURL "https://alice:secret@example.com/x" ==
       some { scheme := "https", user := some "alice", password := some "secret", host := "example.com", rest := "/x" } &&
     parseURL "https://a@b:p@w@example.com/x" ==
       some { scheme := "https", user := some "a@b", password := some "p@w", host := "example.com", rest := "/x" } &&
     parseURL "https://a@b@example.com/x" ==
       some { scheme := "https", user := some "a@b", password := none, host := "example.com", rest := "/x" })
  -- IPv6 bracketed hosts and malformed brackets
  check "parseURL: IPv6 bracketed hosts (bare, port, empty port, malformed, unclosed)"
    (parseURL "http://[::1]/x" ==
       some { scheme := "http", host := "::1", port := none, rest := "/x" } &&
     parseURL "http://[::1]:8080/x" ==
       some { scheme := "http", host := "::1", port := some 8080, rest := "/x" } &&
     parseURL "http://[::1]:/x" ==
       some { scheme := "http", host := "::1", port := none, rest := "/x" } &&
     (parseURL "http://[::1]x/y").isNone &&
     (parseURL "http://[::1/x").isNone)
  -- empty port and non-digit port
  check "parseURL: empty port yields none and non-digit port is rejected"
    (parseURL "http://a:/x" == some { scheme := "http", host := "a", port := none, rest := "/x" } &&
     (parseURL "http://a:abc/x").isNone &&
     (parseURL "http://[::1]:abc/x").isNone)
  -- query and fragment tails
  check "parseURL: query, fragment, and bare authority tails"
    (parseURL "https://a?k=v" == some { scheme := "https", host := "a", rest := "?k=v" } &&
     parseURL "https://a#frag" == some { scheme := "https", host := "a", rest := "#frag" } &&
     parseURL "https://a/p?k=v#frag" == some { scheme := "https", host := "a", rest := "/p?k=v#frag" } &&
     parseURL "https://a" == some { scheme := "https", host := "a", rest := "" })
  -- ParsedURL.render across IPv6, userinfo, and port shapes
  check "ParsedURL.render: preserves IPv6 brackets, userinfo, port, and tail"
    ((parseURL "http://alice:secret@[::1]:8080/p?q=1#f").map (·.render) ==
       some "http://alice:secret@[::1]:8080/p?q=1#f" &&
     (parseURL "https://alice@example.com/p").map (·.render) == some "https://alice@example.com/p" &&
     (parseURL "https://example.com").map (·.render) == some "https://example.com")
  -- resolveLocation: absolute, protocol-relative, root-relative, and directory-relative
  let baseDir := (parseURL "https://example.com/a/b/c?x=1").get!
  let baseNoSlash := (parseURL "https://example.com?x=1").get!
  check "resolveLocation: absolute, protocol-relative, root-relative, and relative paths"
    ((resolveLocation baseDir "https://other.example/z").map (·.render) == some "https://other.example/z" &&
     (resolveLocation baseDir "//cdn.example:8443/f").map (·.render) == some "https://cdn.example:8443/f" &&
     (resolveLocation baseDir "/root/file").map (·.render) == some "https://example.com/root/file" &&
     (resolveLocation baseDir "d.json").map (·.render) == some "https://example.com/a/b/d.json" &&
     (resolveLocation baseNoSlash "d.json").map (·.render) == some "https://example.com/d.json")

/-- `ExportStagingFile.sweep` and staging lifecycle (`Winnow/Wallet/ExportStagingFile.lean`). -/
def exportStagingChecks (dir : String) : IO Unit := do
  -- missing root dir
  let missing := System.FilePath.mk s!"{dir}/staging-missing"
  ExportStagingFile.sweep missing
  check "ExportStagingFile.sweep: missing root dir is a no-op" (!(← missing.pathExists))
  -- empty root dir
  let emptyRoot := System.FilePath.mk s!"{dir}/staging-empty"
  IO.FS.createDirAll emptyRoot
  ExportStagingFile.sweep emptyRoot
  check "ExportStagingFile.sweep: empty root dir stays intact"
    ((← emptyRoot.isDir) && (← emptyRoot.readDir).isEmpty)
  -- populated root: winnow-export-* file and directory removed, unrelated entries untouched
  let popRoot := System.FilePath.mk s!"{dir}/staging-populated"
  let staleDir := popRoot / (ExportStagingFile.prefix_ ++ "stale-dir")
  let staleFile := popRoot / (ExportStagingFile.prefix_ ++ "stale-file")
  let keepDir := popRoot / "keep-dir"
  let keepFile := popRoot / "keep-file.txt"
  IO.FS.createDirAll staleDir
  IO.FS.writeFile (staleDir / "wallet.json") "{\"stale\":true}"
  IO.FS.writeFile staleFile "stale"
  IO.FS.createDirAll keepDir
  IO.FS.writeFile (keepDir / "note.txt") "keep-dir-body"
  IO.FS.writeFile keepFile "keep-file-body"
  ExportStagingFile.sweep popRoot
  check "ExportStagingFile.sweep: removes winnow-export-* dir and file"
    (!(← staleDir.pathExists) && !(← staleFile.pathExists))
  check "ExportStagingFile.sweep: leaves unrelated file and dir untouched"
    ((← keepFile.pathExists) && (← IO.FS.readFile keepFile) == "keep-file-body" &&
     (← (keepDir / "note.txt").pathExists) && (← IO.FS.readFile (keepDir / "note.txt")) == "keep-dir-body")
  -- write / remove / safeFileName sanity
  let staging ← ExportStagingFile.new popRoot
  let staged ← staging.write "{\"ok\":true}" "nested/backup.json"
  check "ExportStagingFile.write stages under winnow-export-* and safeFileName handles empty segments"
    ((← staged.pathExists) && staged.fileName == some "backup.json" &&
     ExportStagingFile.safeFileName "///" == "wallet.json")
  staging.remove
  check "ExportStagingFile.remove deletes staged directory"
    (!(← staged.pathExists) && !(← (staged.parent.getD staged).pathExists))

/-- Pure unit tests for `jsonString`, `percentEncode`, `DNSJSON.hosts`, `PeerNetwork.canonicalOverlayHost`,
`GatewayDNSQuery.name`/`addresses`, and `CensusCatalog.validatedOverlayEntries`. -/
def pureHelperBranchChecks : IO Unit := do
  let isErr {α ε} (e : Except ε α) : Bool := match e with | .error _ => true | .ok _ => false
  -- Winnow.IO.jsonString: all escape arms and low control chars
  let special := String.ofList ['"', '\\', '/', Char.ofNat 0x08, Char.ofNat 0x0c, '\n', '\r', '\t',
    Char.ofNat 0x00, Char.ofNat 0x1f, 'a']
  check "jsonString: escapes quotes, slashes, control chars, and preserves empty/plain text"
    (jsonString "" == "\"\"" &&
     jsonString special == "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\\u0000\\u001fa\"")
    (jsonString special)
  -- Winnow.IO.percentEncode & DNSJSON.hosts
  check "percentEncode: keeps unreserved ASCII and encodes punctuation and non-ASCII UTF-8"
    (percentEncode "Az09-._~ /?é" == "Az09-._~%20%2F%3F%C3%A9")
    (percentEncode "Az09-._~ /?é")
  check "DNSJSON.hosts: invalid UTF-8, bad Status/Answer/entry shapes, null Answer, and blank data"
    (isErr (DNSJSON.hosts (ByteArray.mk #[0xFF, 0xFE])) &&
     isErr (DNSJSON.hosts "{\"Status\":\"ok\"}".toUTF8) &&
     (DNSJSON.hosts "{\"Status\":0,\"Answer\":null}".toUTF8).toOption == some #[] &&
     isErr (DNSJSON.hosts "{\"Status\":0,\"Answer\":42}".toUTF8) &&
     isErr (DNSJSON.hosts "{\"Status\":0,\"Answer\":[{\"type\":\"A\",\"data\":\"1.1.1.1\"}]}".toUTF8) &&
     isErr (DNSJSON.hosts "{\"Status\":0,\"Answer\":[{\"type\":1,\"data\":123}]}".toUTF8) &&
     (DNSJSON.hosts "{\"Status\":0,\"Answer\":[{\"type\":1,\"data\":\"   \"}]}".toUTF8).toOption == some #[])
  -- PeerNetwork.canonicalOverlayHost, ofRaw?, ofHost
  let tor56 := String.ofList (List.replicate 50 'A' ++ ['2', '3', '4', '5', '6', '7']) ++ ".ONION"
  let i2p52 := String.ofList (List.replicate 46 'B' ++ ['2', '3', '4', '5', '6', '7']) ++ ".B32.I2P"
  check "PeerNetwork.canonicalOverlayHost: canonicalizes Tor/I2P and rejects bad whitespace, clearnet, suffix, length, and base32"
    (PeerNetwork.tor.canonicalOverlayHost tor56 == some tor56.toLower &&
     PeerNetwork.i2p.canonicalOverlayHost i2p52 == some i2p52.toLower &&
     (PeerNetwork.tor.canonicalOverlayHost (" " ++ tor56)).isNone &&
     (PeerNetwork.clearnet.canonicalOverlayHost "1.2.3.4").isNone &&
     (PeerNetwork.tor.canonicalOverlayHost "example.com").isNone &&
     (PeerNetwork.i2p.canonicalOverlayHost "example.onion").isNone &&
     (PeerNetwork.tor.canonicalOverlayHost "short.onion").isNone &&
     (PeerNetwork.tor.canonicalOverlayHost (String.ofList (List.replicate 55 'a' ++ ['0']) ++ ".onion")).isNone &&
     (PeerNetwork.tor.canonicalOverlayHost (String.ofList (List.replicate 55 'a' ++ ['8']) ++ ".onion")).isNone &&
     (PeerNetwork.tor.canonicalOverlayHost (String.ofList (List.replicate 55 'a' ++ ['{']) ++ ".onion")).isNone &&
     PeerNetwork.ofRaw? "clearnet" == some .clearnet && PeerNetwork.ofRaw? "tor" == some .tor &&
     PeerNetwork.ofRaw? "i2p" == some .i2p && PeerNetwork.ofRaw? "other" == none &&
     PeerNetwork.ofHost ".foo.onion." == .tor && PeerNetwork.ofHost ".bar.i2p." == .i2p &&
     PeerNetwork.ofHost "1.2.3.4" == .clearnet)
  -- GatewayDNSQuery.name: empty, multi-hop pointer, truncated/bad pointers, loop, hop limit, bad/truncated labels
  let hdr12 := ByteArray.mk (Array.replicate 12 0)
  let multiHop := hdr12 ++ ByteArray.mk #[1, 'a'.toNat.toUInt8, 0, 1, 'B'.toNat.toUInt8, 0xc0, 12, 0xc0, 15]
  let loopName := hdr12 ++ ByteArray.mk #[2, 'a'.toNat.toUInt8, 'b'.toNat.toUInt8, 0xc0, 12]
  let deepName := Id.run do
    let mut b := ByteArray.empty
    for _ in [0:16] do b := b ++ ByteArray.mk #[1, 'a'.toNat.toUInt8]
    return b ++ ByteArray.mk #[0]
  check "GatewayDNSQuery.name: multi-hop pointers and malformed/cyclic/deep/truncated names"
    (GatewayDNSQuery.name multiHop 19 == some ("b.a", 21) &&
     (GatewayDNSQuery.name ByteArray.empty 0).isNone &&
     (GatewayDNSQuery.name (ByteArray.mk #[0xc0]) 0).isNone &&
     (GatewayDNSQuery.name (hdr12 ++ ByteArray.mk #[0xc0, 4]) 12).isNone &&
     (GatewayDNSQuery.name (hdr12 ++ ByteArray.mk #[0xc0, 12]) 12).isNone &&
     (GatewayDNSQuery.name loopName 12).isNone &&
     (GatewayDNSQuery.name deepName 0).isNone &&
     (GatewayDNSQuery.name (ByteArray.mk #[64, 0, 0]) 0).isNone &&
     (GatewayDNSQuery.name (ByteArray.mk #[5, 'a'.toNat.toUInt8, 'b'.toNat.toUInt8]) 0).isNone)
  -- GatewayDNSQuery.addresses: header, question, and answer edge cases
  let u16 (v : UInt16) : ByteArray := ByteArray.mk #[(v >>> 8).toUInt8, (v &&& 255).toUInt8]
  let q : GatewayDNSQuery := { host := "gw", id := 0x1234 }
  let qName := ByteArray.mk #[2] ++ "gw".toUTF8 ++ ByteArray.mk #[0]
  let mkHdr (qd an : UInt16) (flags : UInt16 := 0x8180) : ByteArray :=
    u16 0x1234 ++ u16 flags ++ u16 qd ++ u16 an ++ u16 0 ++ u16 0
  let ttl := ByteArray.mk #[0, 0, 0, 60]
  let recWrongOwner := ByteArray.mk #[2, 'x'.toNat.toUInt8, 'x'.toNat.toUInt8, 0] ++ u16 1 ++ u16 1 ++ ttl ++ u16 4 ++ ByteArray.mk #[100, 101, 102, 104]
  let recWrongType := ByteArray.mk #[0xc0, 12] ++ u16 28 ++ u16 1 ++ ttl ++ u16 4 ++ ByteArray.mk #[100, 101, 102, 105]
  let recWrongClass := ByteArray.mk #[0xc0, 12] ++ u16 1 ++ u16 3 ++ ttl ++ u16 4 ++ ByteArray.mk #[100, 101, 102, 106]
  let recWrongLen := ByteArray.mk #[0xc0, 12] ++ u16 1 ++ u16 1 ++ ttl ++ u16 2 ++ ByteArray.mk #[100, 101]
  let recValid := ByteArray.mk #[0xc0, 12] ++ u16 1 ++ u16 1 ++ ttl ++ u16 4 ++ ByteArray.mk #[100, 101, 102, 103]
  let mixedAns := mkHdr 1 5 ++ qName ++ u16 1 ++ u16 1 ++ recWrongOwner ++ recWrongType ++ recWrongClass ++ recWrongLen ++ recValid
  check "GatewayDNSQuery.addresses: rejects malformed headers/questions/answers and skips non-matching records"
    (q.addresses (ByteArray.mk #[1, 2, 3]) == [] &&
     q.addresses (mkHdr 0 0) == [] &&
     q.addresses (mkHdr 1 17 ++ qName ++ u16 1 ++ u16 1) == [] &&
     q.addresses (mkHdr 1 0 ++ ByteArray.mk #[64]) == [] &&
     q.addresses (mkHdr 1 0 ++ qName ++ u16 1) == [] &&
     q.addresses (mkHdr 1 0 ++ qName ++ u16 28 ++ u16 1) == [] &&
     q.addresses (mkHdr 1 0 ++ qName ++ u16 1 ++ u16 3) == [] &&
     q.addresses (mkHdr 1 0 ++ qName ++ u16 1 ++ u16 1) == [] &&
     q.addresses (mkHdr 1 1 ++ qName ++ u16 1 ++ u16 1 ++ ByteArray.mk #[0xc0]) == [] &&
     q.addresses (mkHdr 1 1 ++ qName ++ u16 1 ++ u16 1 ++ ByteArray.mk #[0xc0, 12, 0, 1]) == [] &&
     q.addresses (mkHdr 1 1 ++ qName ++ u16 1 ++ u16 1 ++ ByteArray.mk #[0xc0, 12] ++ u16 1 ++ u16 1 ++ ttl ++ u16 4 ++ ByteArray.mk #[100, 64]) == [] &&
     q.addresses mixedAns == ["100.101.102.103"])
  -- CensusCatalog.validatedOverlayEntries: size, port, userAgent, host, height, duplicate, and (host, port) sorting
  let clearnetOk : Array CensusEntry := #[{ host := "9.9.9.9", port := 8333, userAgent := "/Satoshi:28.0.0/", startHeight := 900000 }]
  let torA := String.ofList (List.replicate 56 'a') ++ ".onion"
  let torB := String.ofList (List.replicate 56 'b') ++ ".onion"
  let i2pA := String.ofList (List.replicate 52 'c') ++ ".b32.i2p"
  let i2pB := String.ofList (List.replicate 52 'd') ++ ".b32.i2p"
  let mkCat (tor i2p : Array CensusEntry) : CensusCatalog :=
    { schemaVersion := 1, date := "2026-10-26", tip := 900010, networks := #[("clearnet", clearnetOk), ("tor", tor), ("i2p", i2p)] }
  let mkE (host : String) (port : UInt16 := 8333) (userAgent : String := "/Satoshi:28.0.0/") (startHeight : Int32 := 900000) : CensusEntry :=
    { host, port, userAgent, startHeight }
  let validOverlay := (mkCat #[mkE torB 8333, mkE torA.toUpper 8334, mkE torA 8333] #[mkE i2pB 8333, mkE i2pA 8333]).validated
  check "CensusCatalog.validatedOverlayEntries: validates size, port, userAgent, host, height, duplicates, and sorts"
    (((mkCat (Array.replicate (CensusCatalog.maximumEntries + 1) (mkE torA)) #[]).validated matches .error .size) &&
     ((mkCat #[mkE torA (port := 0)] #[]).validated matches .error .endpoint) &&
     ((mkCat #[mkE torA (userAgent := String.ofList (List.replicate 257 'x'))] #[]).validated matches .error .endpoint) &&
     ((mkCat #[mkE torA (userAgent := "bad\nua")] #[]).validated matches .error .endpoint) &&
     ((mkCat #[mkE torA (userAgent := s!"bad{Char.ofNat 127}ua")] #[]).validated matches .error .endpoint) &&
     ((mkCat #[mkE "short.onion"] #[]).validated matches .error .endpoint) &&
     ((mkCat #[mkE torA (startHeight := 100)] #[]).validated matches .error .height) &&
     ((mkCat #[mkE torA, mkE torA.toUpper] #[]).validated matches .error .duplicate) &&
     (match validOverlay with
      | .ok c => (c.entries .tor).map (fun e => (e.host, e.port)) == #[(torA, 8333), (torA, 8334), (torB, 8333)] &&
                 (c.entries .i2p).map (·.host) == #[i2pA, i2pB]
      | .error _ => false))

/-- Mock transport and virtual clock checks (`PeerTransport`, `TransportChannel`, `TransportClock`):
verifies handshake, missing-compact-filters refusal, deterministic request timeout, keepalive ping and
read-idle teardown, SOCKS5 over an abstract channel, and connect timeout with zero real sockets or sleeps. -/
def mockTransportChecks : IO Unit := do
  say "mock transport (offline)"
  let regtest := NetworkParams.regtest
  let frameMsg (m : PeerMessage) : ByteArray :=
    MessageFramer.frame m.command m.payload regtest.magic
  let mkClock : IO (TransportClock × (Nat → IO Unit) × IO Nat) := do
    let state ← Std.Mutex.new ((1_000 : Nat), (#[] : Array (Nat × IO Unit)))
    let clock : TransportClock := {
      after := fun ms act =>
        state.atomically (modify fun (now, ts) => (now, ts.push (now + ms, act)))
      monoMs := state.atomically (return (← get).1)
      wallSeconds := pure 1_700_000_000
    }
    let advance (delta : Nat) : IO Unit := do
      let due ← state.atomically (modifyGet fun (now, ts) =>
        let now' := now + delta
        let (fire, keep) := ts.partition (·.1 ≤ now')
        (fire, (now', keep)))
      for (_, act) in due do act
    let timerCount : IO Nat := state.atomically (return (← get).2.size)
    return (clock, advance, timerCount)
  -- Helper: in-memory byte channel fed by `pushIn` and observing writes via `onSend`
  let mkChannel (onSend : ByteArray → IO Unit) (onDial : PeerEndpoint → IO Unit := fun _ => pure ()) :
      IO (TransportChannel × (ByteArray → IO Unit) × IO.Ref Bool × IO.Ref (Array PeerEndpoint)) := do
    let stream ← EventStream.new (α := ByteArray) (ε := Unit) 0 128
    let bufRef ← IO.mkRef ByteArray.empty
    let closedRef ← IO.mkRef false
    let dialedRef ← IO.mkRef (#[] : Array PeerEndpoint)
    let pushIn (b : ByteArray) : IO Unit := stream.yield b
    let rec recvUpTo (maxBytes : Nat) : IO (Option ByteArray) := do
      let buffered ← bufRef.get
      if !buffered.isEmpty then
        let take := min maxBytes buffered.size
        bufRef.set (buffered.extract take buffered.size)
        return some (buffered.extract 0 take)
      match ← stream.next with
      | .finished _ => return none
      | .value chunk =>
        if chunk.size ≤ maxBytes then return some chunk
        bufRef.set (chunk.extract maxBytes chunk.size)
        return some (chunk.extract 0 maxBytes)
    let ch : TransportChannel := {
      dial := fun ep => do dialedRef.modify (·.push ep); onDial ep
      send := fun bytes => do
        if ← closedRef.get then throw (IO.userError "closed")
        onSend bytes
      recv? := fun maxBytes => recvUpTo maxBytes.toNat
      close := do
        closedRef.set true
        stream.finish none
    }
    return (ch, pushIn, closedRef, dialedRef)
  let mockVersion (services : UInt64) (ua : String := "/mock:1/") (height : Int32 := 42) : PeerMessage :=
    .version {
      version := 70_016, services, timestamp := 1_700_000_000
      receiver := .unspecified, sender := .unspecified, nonce := 77
      userAgent := ua, startHeight := height, relay := false
    }
  -- 1. Handshake, sendheaders, deterministic request timeout, keepalive ping, and read-idle teardown
  do
    let (clock, advance, _) ← mkClock
    let framerRef ← IO.mkRef ({ magic := regtest.magic } : MessageFramer)
    let sentCmds ← IO.mkRef (#[] : Array String)
    let pushRef ← IO.mkRef (fun (_ : ByteArray) => pure () : ByteArray → IO Unit)
    let (ch, pushIn, closedRef, dialedRef) ← mkChannel fun bytes => do
      let f ← framerRef.modifyGet fun f =>
        let f := f.append bytes
        (f, f)
      let mut cur := f
      while true do
        match cur.nextMessage with
        | .ok (some (cmd, _), next) =>
          cur := next
          sentCmds.modify (·.push cmd)
          if cmd == "version" then
            (← pushRef.get) (frameMsg (mockVersion PeerConnection.nodeCompactFilters))
          else if cmd == "verack" then
            (← pushRef.get) (frameMsg .verack)
        | _ => break
      framerRef.set cur
    pushRef.set pushIn
    let ep : PeerEndpoint := { host := "mock.peer", port := 18444 }
    let transport : PeerTransport := { newChannel := pure ch, clock }
    let c ← PeerConnection.new ep regtest (pingIntervalMs := 60_000) (readIdleTimeoutMs := 150_000) (transport := transport)
    runNet "mock connect" (c.connect 10_000)
    check "mock transport: dialed target endpoint" ((← dialedRef.get) == #[ep])
    check "mock transport: connected with peer metadata"
      ((← c.isConnected) && (← c.peerUserAgent) == "/mock:1/" && (← c.peerStartHeight) == 42 &&
       ((← c.peerServices) &&& PeerConnection.nodeCompactFilters != 0))
    check "mock transport: sent version, verack, and sendheaders"
      ((← sentCmds.get).contains "version" && (← sentCmds.get).contains "verack" && (← sentCmds.get).contains "sendheaders")
    -- Request timeout fired deterministically by virtual clock (no real sleep)
    let reqTask ← IO.asTask (prio := .dedicated) (c.request (.ping 99) #["pong"] 10_000).attempt
    let pingSent ← waitUntil 2_000 (every := 2) (do return (← sentCmds.get).contains "ping")
    check "mock transport: request sent ping" pingSent
    advance 5_000
    check "mock transport: request still pending before deadline" (!(← IO.hasFinished reqTask))
    advance 5_000
    let reqRes ← IO.wait reqTask
    check "mock transport: virtual clock expires request with PeerError.timeout"
      (match reqRes with | .ok (.error (.peer .timeout)) => true | _ => false)
    -- Keepalive ping at 60 s, then read-idle teardown after > 150 s silence
    let pingsBefore := (← sentCmds.get).filter (· == "ping") |>.size
    advance 50_000
    let pingsAfter := (← sentCmds.get).filter (· == "ping") |>.size
    check "mock transport: keepalive timer fires ping at 60 s" (pingsAfter == pingsBefore + 1)
    advance 100_000
    check "mock transport: read-idle timeout tears down and closes channel"
      (!(← c.isConnected) && (← closedRef.get))
  -- 2. Peer without NODE_COMPACT_FILTERS is refused and channel is closed
  do
    let (clock, _, _) ← mkClock
    let framerRef ← IO.mkRef ({ magic := regtest.magic } : MessageFramer)
    let pushRef ← IO.mkRef (fun (_ : ByteArray) => pure () : ByteArray → IO Unit)
    let (ch, pushIn, closedRef, _) ← mkChannel fun bytes => do
      let f := (← framerRef.get).append bytes
      match f.nextMessage with
      | .ok (some (cmd, _), next) =>
        framerRef.set next
        if cmd == "version" then (← pushRef.get) (frameMsg (mockVersion 0 "/nofilters:1/" 1))
      | _ => framerRef.set f
    pushRef.set pushIn
    let c ← PeerConnection.new { host := "nofilters.peer", port := 18444 } regtest
      (transport := { newChannel := pure ch, clock })
    let res ← (c.connect 5_000).attempt
    check "mock transport: missingCompactFilters refused and channel closed"
      ((match res with | .error (.peer (.missingCompactFilters 0)) => true | _ => false) && (← closedRef.get))
  -- 3. SOCKS5 negotiation + Bitcoin handshake over mock channel
  do
    let (clock, _, _) ← mkClock
    let phase ← IO.mkRef (0 : Nat)
    let framerRef ← IO.mkRef ({ magic := regtest.magic } : MessageFramer)
    let pushRef ← IO.mkRef (fun (_ : ByteArray) => pure () : ByteArray → IO Unit)
    let (ch, pushIn, _, dialedRef) ← mkChannel fun bytes => do
      match ← phase.get with
      | 0 =>
        phase.set 1
        (← pushRef.get) (ByteArray.mk #[0x05, 0x00])
      | 1 =>
        phase.set 2
        (← pushRef.get) (ByteArray.mk #[0x05, 0x00, 0x00, 0x01, 127, 0, 0, 1, 0x20, 0x8D])
      | _ =>
        let mut cur := (← framerRef.get).append bytes
        while true do
          match cur.nextMessage with
          | .ok (some (cmd, _), next) =>
            cur := next
            if cmd == "version" then (← pushRef.get) (frameMsg (mockVersion PeerConnection.nodeCompactFilters "/onion:1/" 100))
            else if cmd == "verack" then (← pushRef.get) (frameMsg .verack)
          | _ => break
        framerRef.set cur
    pushRef.set pushIn
    let proxy : PeerEndpoint := { host := "socks.local", port := 9050 }
    let onion : PeerEndpoint := { host := "mockpeer.onion", port := 8333 }
    let c ← PeerConnection.new onion regtest (socksProxy := some proxy)
      (transport := { newChannel := pure ch, clock })
    runNet "mock socks5 connect" (c.connect 5_000)
    check "mock transport: SOCKS5 dials proxy and completes handshake"
      ((← dialedRef.get) == #[proxy] && (← c.isConnected) && (← c.peerUserAgent) == "/onion:1/")
    c.disconnect
  -- 4. Connect timeout via virtual clock aborts in-flight dial and closes channel
  do
    let (clock, advance, timerCount) ← mkClock
    let dialStarted ← IO.Promise.new
    let dialGate ← IO.Promise.new
    let (ch, _, closedRef, _) ← mkChannel (fun _ => pure ()) fun _ => do
      dialStarted.resolve ()
      discard <| IO.wait dialGate.result?
    let c ← PeerConnection.new { host := "stalled.peer", port := 18444 } regtest
      (transport := { newChannel := pure ch, clock })
    let connTask ← IO.asTask (prio := .dedicated) (c.connect 5_000).attempt
    discard <| IO.wait dialStarted.result?
    let armed ← waitUntil 2_000 (every := 2) (do return (← timerCount) > 0)
    check "mock transport: connect armed deadline timer" armed
    advance 5_000
    let res ← IO.wait connTask
    dialGate.resolve ()
    check "mock transport: virtual clock connect timeout fails with timeout and closes channel"
      ((match res with | .ok (.error (.peer .timeout)) => true | _ => false) && (← closedRef.get))

def offlineChecks (dir : String) : IO Unit := do
  errorTextChecks
  urlParserChecks
  pureHelperBranchChecks
  exportStagingChecks dir
  mockTransportChecks
  say "policy (offline)"
  -- Seed filtering and IP literals (BSD inet_pton)
  check "inet_pton4 refuses leading zeros" ((inetPton4 "01.2.3.4").isNone && (inetPton4 "1.2.3.4").isSome)
  check "inet_pton6 forms" ((inetPton6 "::1").isSome && (inetPton6 "2001:db8::1").isSome &&
    (inetPton6 "::ffff:1.2.3.4").isSome && (inetPton6 "1:2:3:4:5:6:7:8:9").isNone && (inetPton6 ":::").isNone)
  check "seed filter drops private answers" (!SeedAddressFilter.accepts "10.0.0.1" false &&
    SeedAddressFilter.accepts "10.0.0.1" true && SeedAddressFilter.accepts "8.8.8.8" false &&
    !SeedAddressFilter.accepts "::ffff:192.168.1.1" false && !SeedAddressFilter.accepts "fe80::1" false &&
    !SeedAddressFilter.accepts "seed.example" true)
  check "netblock" (netblock "8.8.4.4" == some "v4:8.8" && netblock "127.0.0.1" == none &&
    netblock "2a01:4f8::1" == some "v6:2a01:04f8" && netblock "::ffff:8.8.8.8" == some "v4:8.8")
  let dnsBody := "{\"Status\":0,\"Answer\":[{\"name\":\"x\",\"type\":5,\"data\":\"y.\"},{\"type\":1,\"data\":\" 1.2.3.4 \"},{\"type\":28,\"data\":\"2a01::1\"}]}"
  check "dns-json answers" ((DNSJSON.hosts dnsBody.toUTF8).toOption == some #["1.2.3.4", "2a01::1"])
  check "dns-json non-zero status" ((DNSJSON.hosts "{\"Status\":3}".toUTF8).toOption == some #[])
  let stub : SeedResolver := { lookup := fun h p _ => pure #[{ host := h ++ ".1", port := p }, { host := "dup", port := p }] }
  let seeds ← stub.resolveSeeds #["a", "b"] 8333 false
  check "resolveSeeds dedupes" (seeds.size == 3)
  let sys ← SeedResolver.getaddrinfo "localhost" 8333
  check "getaddrinfo resolves localhost" (sys.any (·.host == "127.0.0.1") || sys.any (·.host == "::1")) s!"{sys.map (·.host)}"
  check "seed endpoints keep loopback only with allowPrivate"
    ((SeedResolver.endpoints #["127.0.0.1", "127.0.0.1", "8.8.8.8"] 1 false).size == 1 &&
     (SeedResolver.endpoints #["127.0.0.1", "127.0.0.1", "8.8.8.8"] 1 true).size == 2)
  -- Diversity
  let pol : DiversityPolicy := { peerCount := 3 }
  let c (h : String) (s : PeerSource) : PeerCandidate := { endpoint := { host := h, port := 8333 }, source := s }
  check "diversity: one netblock once" (!pol.admits (c "8.8.1.1" .census) #[c "8.8.2.2" .dnsSeed])
  check "diversity: a class may not hold every seat"
    (!pol.admits (c "9.9.9.9" .census) #[c "1.1.1.1" .census, c "2.2.2.2" .census] &&
      pol.admits (c "9.9.9.9" .manual) #[c "1.1.1.1" .manual, c "2.2.2.2" .manual])
  let tor (n : Nat) : PeerCandidate := c s!"{String.ofList (List.replicate 56 (Char.ofNat (97 + n)))}.onion" .census
  let i2p (n : Nat) : PeerCandidate := c s!"{String.ofList (List.replicate 52 (Char.ofNat (97 + n)))}.b32.i2p" .census
  let overlays : DiversityPolicy := { peerCount := 3, clearnetSelected := false, overlayMix := true }
  check "diversity: on Tor and I2P alone the census fills every seat, and the mix still holds"
    (overlays.admits (tor 2) #[i2p 0, tor 1] && overlays.admits (tor 2) #[i2p 0, i2p 1] &&
      !overlays.admits (i2p 2) #[i2p 0, i2p 1] && !overlays.admits (tor 2) #[tor 0, tor 1])
  check "diversity: on one overlay alone the census fills every seat"
    (({ peerCount := 3, clearnetSelected := false } : DiversityPolicy).admits (tor 2) #[tor 0, tor 1])
  check "cooldown doubles to the cap" (PeerPool.cooldown 1 == 30_000 && PeerPool.cooldown 2 == 60_000 &&
    PeerPool.cooldown 5 == 480_000 && PeerPool.cooldown 6 == 600_000 && PeerPool.cooldown 40 == 600_000)
  check "rebroadcast backoff" (TxBroadcaster.backoffInterval 0 60 3600 == 60 && TxBroadcaster.backoffInterval 5 60 3600 == 1920 &&
    TxBroadcaster.backoffInterval 6 60 3600 == 3600)
  -- TxBroadcaster.decodeStore format, version, legacy, and validation edge cases
  let sampleTx : Transaction :=
    { version := 2
      inputs := #[{ previousOutput := { txid := ByteArray.mk (Array.replicate 32 0x12), vout := 0 },
                    scriptSig := .empty, sequence := 0xFFFF_FFFF, witness := #[] }]
      outputs := #[{ value := 1000, scriptPubKey := ByteArray.mk #[0x51] }]
      locktime := 0 }
  let sampleRaw := sampleTx.serialized true
  let sampleTxid := sampleTx.txid
  let sampleTxidHex := Winnow.hex sampleTxid
  let sampleRawHex := Winnow.hex sampleRaw
  let now : Float := 1000.0
  check "decodeStore: invalid UTF-8 is damaged"
    ((TxBroadcaster.decodeStore (ByteArray.mk #[0xFF, 0xFE]) now) matches .error (.damaged _))
  check "decodeStore: invalid JSON is damaged"
    ((TxBroadcaster.decodeStore "{bad".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: non-object top level is damaged"
    ((TxBroadcaster.decodeStore "[1,2]".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: overflowing version number is damaged"
    ((TxBroadcaster.decodeStore "{\"version\":1e400,\"transactions\":{}}".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: fractional version number is damaged"
    ((TxBroadcaster.decodeStore "{\"version\":1.5,\"transactions\":{}}".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: string version is damaged"
    ((TxBroadcaster.decodeStore "{\"version\":\"1\",\"transactions\":{}}".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: unsupported integer version reports unsupportedVersion"
    ((TxBroadcaster.decodeStore "{\"version\":99,\"transactions\":{}}".toUTF8 now) matches .error (.unsupportedVersion 99))
  check "decodeStore: bool false version reports unsupportedVersion 0"
    ((TxBroadcaster.decodeStore "{\"version\":false,\"transactions\":{}}".toUTF8 now) matches .error (.unsupportedVersion 0))
  check "decodeStore: bool true version fails nat check as damaged"
    ((TxBroadcaster.decodeStore "{\"version\":true,\"transactions\":{}}".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: versioned with non-object transactions is damaged"
    ((TxBroadcaster.decodeStore "{\"version\":1,\"transactions\":[]}".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: versioned with malformed tx entry is damaged"
    ((TxBroadcaster.decodeStore "{\"version\":1,\"transactions\":{\"abc\":{\"rawTx\":5}}}".toUTF8 now) matches .error (.damaged _))
  let v1Full := s!"\{\"version\":1,\"transactions\":\{\"{sampleTxidHex}\":\{\"rawTx\":\"{sampleRawHex}\",\"feeRateSatPerVByte\":2.5,\"attempt\":1,\"nextAttemptAt\":1050,\"confirmedAtHeight\":42,\"served\":true}}}"
  check "decodeStore: versioned full entry with feeRate, confirmedAtHeight and served decodes"
    (match TxBroadcaster.decodeStore v1Full.toUTF8 now with
     | .ok m => match m[sampleTxid]? with
       | some p => p.feeRate == some 2.5 && p.attempt == 1 && p.confirmedAtHeight == some 42 && p.served
       | none => false
     | .error _ => false)
  let unversionedModern := s!"\{\"transactions\":\{\"{sampleTxidHex}\":\{\"rawTx\":\"{sampleRawHex}\",\"attempt\":2,\"nextAttemptAt\":1020,\"served\":null}}}"
  check "decodeStore: unversioned modern records decode"
    (match TxBroadcaster.decodeStore unversionedModern.toUTF8 now with
     | .ok m => (m[sampleTxid]?.map fun p => (p.attempt, p.served)) == some (2, false)
     | .error _ => false)
  let legacySingle := s!"\{\"transactions\":\{\"{sampleTxidHex}\":\"{sampleRawHex}\"}}"
  check "decodeStore: legacy txid->rawHex format decodes"
    (match TxBroadcaster.decodeStore legacySingle.toUTF8 now with
     | .ok m => (m[sampleTxid]?.map fun p => (p.attempt, p.feeRate, p.nextAttemptAt)) == some (0, none, now)
     | .error _ => false)
  let legacyMismatch := s!"\{\"transactions\":\{\"{String.ofList (List.replicate 64 '0')}\":\"{sampleRawHex}\"}}"
  check "decodeStore: legacy txid mismatch is damaged"
    ((TxBroadcaster.decodeStore legacyMismatch.toUTF8 now) matches .error (.damaged _))
  let tooManyLegacyEntries := (List.range (TxBroadcaster.maximumStoredTransactions + 1)).map fun i => s!"\"k{i}\":\"00\""
  let tooManyLegacy := "{\"transactions\":{" ++ ",".intercalate tooManyLegacyEntries ++ "}}"
  check "decodeStore: legacy over maximumStoredTransactions is damaged"
    ((TxBroadcaster.decodeStore tooManyLegacy.toUTF8 now) matches .error (.damaged _))
  check "decodeStore: unversioned missing transactions is damaged"
    ((TxBroadcaster.decodeStore "{\"other\":1}".toUTF8 now) matches .error (.damaged _))
  check "decodeStore: unversioned unrecognized entry type is damaged"
    ((TxBroadcaster.decodeStore "{\"transactions\":{\"k\":123}}".toUTF8 now) matches .error (.damaged _))
  -- validatedRecords boundaries: bad feeRate, bad attempt, bad nextAttemptAt, >maximumStoredTransactions
  let mkV1Entry (extra : String) :=
    s!"\{\"version\":1,\"transactions\":\{\"{sampleTxidHex}\":\{\"rawTx\":\"{sampleRawHex}\"{extra}}}}"
  check "decodeStore: validatedRecords rejects zero/neg feeRate, out-of-range attempt, negative/far-future retry time"
    ((TxBroadcaster.decodeStore (mkV1Entry ",\"feeRateSatPerVByte\":0,\"attempt\":0,\"nextAttemptAt\":100").toUTF8 now matches .error (.damaged _)) &&
     (TxBroadcaster.decodeStore (mkV1Entry ",\"attempt\":-1,\"nextAttemptAt\":100").toUTF8 now matches .error (.damaged _)) &&
     (TxBroadcaster.decodeStore (mkV1Entry s!",\"attempt\":{TxBroadcaster.maximumAttempt + 1},\"nextAttemptAt\":100").toUTF8 now matches .error (.damaged _)) &&
     (TxBroadcaster.decodeStore (mkV1Entry ",\"attempt\":0,\"nextAttemptAt\":-1").toUTF8 now matches .error (.damaged _)) &&
     (TxBroadcaster.decodeStore (mkV1Entry ",\"attempt\":0,\"nextAttemptAt\":999999999999").toUTF8 now matches .error (.damaged _)))
  let tooManyV1Entries := (List.range (TxBroadcaster.maximumStoredTransactions + 1)).map fun i =>
    s!"\"k{i}\":\{\"rawTx\":\"00\",\"attempt\":0,\"nextAttemptAt\":100}"
  check "decodeStore: versioned over maximumStoredTransactions is damaged"
    ((TxBroadcaster.decodeStore ("{\"version\":1,\"transactions\":{" ++ ",".intercalate tooManyV1Entries ++ "}}").toUTF8 now) matches .error (.damaged _))
  -- peers.json formats
  let legacy := "[{\"host\":\"1.2.3.4\",\"port\":8333}]".toUTF8
  check "peers.json legacy array reads as persisted"
    ((PersistedPeers.decode legacy).map (·.map (·.source)) == some #[.persisted])
  let enc := PersistedPeers.encode #[c "1.2.3.4" .dnsSeed, c "::1" .manual]
  check "peers.json v2 encodes as JSONEncoder does"
    (String.fromUTF8! enc == "{\"version\":2,\"peers\":[{\"host\":\"1.2.3.4\",\"port\":8333,\"source\":\"dnsSeed\"},{\"host\":\"::1\",\"port\":8333,\"source\":\"manual\"}]}")
  check "peers.json v2 round trip" (PersistedPeers.decode enc == some #[c "1.2.3.4" .dnsSeed, c "::1" .manual])
  let censusEnc := PersistedPeers.encode #[c "5.6.7.8" .census]
  check "a census peer keeps the legacy source name \"fallback\""
    (((String.fromUTF8! censusEnc).splitOn "\"source\":\"fallback\"").length == 2 &&
      PersistedPeers.decode censusEnc == some #[c "5.6.7.8" .census])
  check "peers.json other versions are refused" ((PersistedPeers.decode "{\"version\":3,\"peers\":[]}".toUTF8).isNone)
  -- HTTP policy
  check "permits" (permits "https://1.1.1.1/dns-query" && permits "http://a:8080/x" && !permits "ftp://a/x" &&
    !permits "https://user@a/x" && !permits "https:///x" && !permits "http://a:0/" && !permits "http://a:70000/")
  let a := (parseURL "https://Census.example/p").get!
  check "redirect rules" (followsRedirect a (parseURL "https://census.example/q").get! &&
    !followsRedirect a (parseURL "http://census.example/q").get! && !followsRedirect a (parseURL "https://other.example/").get!)
  -- A local server for the curl fetch.
  let script := s!"{dir}/http_server.py"
  IO.FS.writeFile script ("import http.server, sys\n" ++
    "class H(http.server.BaseHTTPRequestHandler):\n" ++
    "    def log_message(self, *a): pass\n" ++
    "    def do_GET(self):\n" ++
    "        port = self.server.server_address[1]\n" ++
    "        if self.path == '/ok': self.reply(200, b'hello')\n" ++
    "        elif self.path == '/big': self.reply(200, b'x' * 5000)\n" ++
    "        elif self.path == '/accept': self.reply(200, (self.headers.get('Accept') or '').encode())\n" ++
    "        elif self.path == '/same': self.redirect('/ok')\n" ++
    "        elif self.path == '/other': self.redirect('http://localhost:%d/ok' % port)\n" ++
    "        else: self.reply(404, b'no')\n" ++
    "    def reply(self, code, body):\n" ++
    "        self.send_response(code); self.send_header('Content-Length', str(len(body))); self.end_headers(); self.wfile.write(body)\n" ++
    "    def redirect(self, loc):\n" ++
    "        self.send_response(302); self.send_header('Location', loc); self.send_header('Content-Length', '0'); self.end_headers()\n" ++
    "s = http.server.HTTPServer(('127.0.0.1', 0), H)\n" ++
    "print(s.server_address[1], flush=True)\n" ++
    "s.serve_forever()\n")
  let server ← IO.Process.spawn { cmd := "python3", args := #["-I", script], stdout := .piped, stderr := .null, stdin := .null }
  try
    let port := (← server.stdout.getLine).trimAscii.toString
    let client ← RoutedHTTPClient.new (curlFetch "/usr/bin/curl")
    let base := s!"http://127.0.0.1:{port}"
    let r1 ← (client.get s!"{base}/ok" 100).attempt
    check "http 200" (match r1 with | .ok b => b == "hello".toUTF8 | .error _ => false)
    let r2 ← (client.get s!"{base}/big" 4999).attempt
    check "http body over the cap is tooLarge" (match r2 with | .error (.http .tooLarge) => true | _ => false)
    let r2b ← (client.get s!"{base}/big" 5000).attempt
    check "http body at the cap is accepted" (match r2b with | .ok b => b.size == 5000 | _ => false)
    let r3 ← (client.get s!"{base}/same" 100).attempt
    check "same-host redirect followed" (match r3 with | .ok b => b == "hello".toUTF8 | .error _ => false)
    let r4 ← (client.get s!"{base}/other" 100).attempt
    check "cross-host redirect refused as HTTP 302" (match r4 with | .error (.http (.status 302)) => true | _ => false)
    let r5 ← (client.get s!"{base}/missing" 100).attempt
    check "http 404" (match r5 with | .error (.http (.status 404)) => true | _ => false)
    let r6 ← (client.get s!"{base}/accept" 100 (accept := some "application/dns-json")).attempt
    check "accept header sent" (match r6 with | .ok b => b == "application/dns-json".toUTF8 | _ => false)
    client.cancel
    let r7 ← (client.get s!"{base}/ok" 100).attempt
    check "cancelled client refuses" (match r7 with | .error (.http .unavailable) => true | _ => false)
  finally
    server.kill
  -- The census catalog (shipped with each build: no signature, no expiry).
  let now ← wallSeconds
  let today := now / 86_400
  let civil (days : Int) : String := Id.run do
    -- civil_from_days
    let z := days + 719468
    let era := (if z ≥ 0 then z else z - 146096) / 146097
    let doe := z - era * 146097
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let y := yoe + era * 400
    let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    let m := if mp < 10 then mp + 3 else mp - 9
    let y := if m ≤ 2 then y + 1 else y
    let p2 (x : Int) := if x < 10 then s!"0{x}" else toString x
    return s!"{y}-{p2 m}-{p2 d}"
  let entry (h : String) := s!"\{\"host\":\"{h}\",\"port\":8333,\"userAgent\":\"/Satoshi:28.0.0/\",\"startHeight\":900000}"
  let doc (date : String) (hosts : List String) :=
    s!"\{\"schemaVersion\":1,\"date\":\"{date}\",\"tip\":900010,\"networks\":\{\"clearnet\":[{",".intercalate (hosts.map entry)}],\"tor\":[]}}"
  let good := doc (civil today) ["9.9.9.9", "::FFFF:8.8.8.8", "2a01:4f8:0:0::1"]
  match CensusCatalog.decode good.toUTF8 with
  | .ok cat => check "census validates and canonicalizes" ((cat.clearnet.map (·.map (·.host))) == some #["2a01:4f8::1", "8.8.8.8", "9.9.9.9"])
                 s!"{cat.clearnet.map (·.map (·.host))}"
  | .error e => check "census validates and canonicalizes" false e.name
  let nameOf (r : Except CensusError CensusCatalog) := match r with | .ok _ => "ok" | .error e => e.name
  check "census of any age validates (no expiry)" (nameOf (CensusCatalog.decode (doc (civil (today - 400)) ["9.9.9.9"]).toUTF8) == "ok")
  check "census dated ahead validates (no clock)" (nameOf (CensusCatalog.decode (doc (civil (today + 1)) ["9.9.9.9"]).toUTF8) == "ok")
  check "census duplicate" (nameOf (CensusCatalog.decode (doc (civil today) ["9.9.9.9", "::ffff:9.9.9.9"]).toUTF8) == "duplicate")
  check "census diversity" (nameOf (CensusCatalog.decode (doc (civil today) ["9.9.9.9", "9.9.1.1"]).toUTF8) == "diversity")
  check "census private host" (nameOf (CensusCatalog.decode (doc (civil today) ["192.168.1.1"]).toUTF8) == "endpoint")
  -- every RFC reserved IPv4/IPv6 range is rejected; public IPv4, mapped public IPv4, and global IPv6 pass
  let privateHosts := [
    "0.0.0.1", "10.0.0.1", "100.64.0.1", "127.0.0.1", "169.254.1.1", "172.16.0.1",
    "192.0.0.1", "192.0.2.1", "192.88.99.1", "192.168.1.1", "198.18.0.1", "198.51.100.1",
    "203.0.113.1", "224.0.0.1", "::ffff:10.0.0.1", "fe80::1", "2001:0000::1",
    "2001:0db8::1", "2002::1", "3fff::1", "not-an-ip", " 1.1.1.1"
  ]
  check "census rejects every reserved IPv4/IPv6 range and non-canonical host"
    (privateHosts.all fun h => nameOf (CensusCatalog.decode (doc (civil today) [h]).toUTF8) == "endpoint")
  let publicHosts := ["1.1.1.1", "100.63.0.1", "172.32.0.1", "198.20.0.1", "::ffff:1.1.1.1", "2606:4700:4700::1111"]
  check "census accepts public IPv4, mapped IPv4, and global unicast IPv6"
    (publicHosts.all fun h => nameOf (CensusCatalog.decode (doc (civil today) [h]).toUTF8) == "ok")
  -- remaining CensusInvalid error cases (schema, date, size, height, decoding)
  let badSchema := s!"\{\"schemaVersion\":2,\"date\":\"{civil today}\",\"tip\":900010,\"networks\":\{\"clearnet\":[{entry "9.9.9.9"}]}}"
  let badDate := s!"\{\"schemaVersion\":1,\"date\":\"2026-02-30\",\"tip\":900010,\"networks\":\{\"clearnet\":[{entry "9.9.9.9"}]}}"
  let badHeight := s!"\{\"schemaVersion\":1,\"date\":\"{civil today}\",\"tip\":900010,\"networks\":\{\"clearnet\":[\{\"host\":\"9.9.9.9\",\"port\":8333,\"userAgent\":\"/Satoshi:28.0.0/\",\"startHeight\":100}]}}"
  check "census invalid schema, date, size, height, and decoding"
    (nameOf (CensusCatalog.decode badSchema.toUTF8) == "schema" &&
     nameOf (CensusCatalog.decode badDate.toUTF8) == "date" &&
     nameOf (CensusCatalog.decode (ByteArray.mk (Array.replicate (CensusCatalog.maximumBytes + 1) 32))) == "size" &&
     nameOf (CensusCatalog.decode badHeight.toUTF8) == "height" &&
     nameOf (CensusCatalog.decode "not-json".toUTF8) == "dataCorrupted")
  check "census thin" (nameOf (CensusCatalog.decode (doc (civil today) ["9.9.9.9"]).toUTF8 (minimumEntries := 50)) == "thin")
  check "census bad date" (CensusCatalog.day "2026-02-30" == none && CensusCatalog.day "2026-10-26" == some 20752)
  check "no bundled census outside an app bundle" (← CensusCatalog.bundled).isNone
  -- After Settings → Reset peers the rebuilt pool is told which peers it had (`avoidOnReset`): they are the
  -- census entries it dials last, after every other one; the manual peer, then the remembered one, still
  -- come first (`PeerPool.localCandidates`). Census entries are mainnet's: port 8333, one per netblock.
  let censusHosts := ["9.9.9.9", "8.8.8.8", "1.1.1.1", "4.2.2.2", "208.67.222.222", "64.6.64.6", "77.88.8.8", "94.140.14.14"]
  match CensusCatalog.decode (doc (civil today) censusHosts).toUTF8 with
  | .error e => check "reset order: the census list" false e.name
  | .ok census =>
    let at8333 (h : String) : PeerEndpoint := { host := h, port := 8333 }
    let manual := at8333 "185.70.40.1"
    let remembered := at8333 "51.15.0.1"
    let had := [at8333 "1.1.1.1", at8333 "77.88.8.8"]
    let peersFile := System.FilePath.mk dir / "reset-order-peers.json"
    IO.FS.writeBinFile peersFile (PersistedPeers.encode #[{ endpoint := remembered, source := .persisted }])
    let pool ← PeerPool.new NetworkParams.mainnet (manualPeers := #[manual]) (peersFile := some peersFile)
      (censusCatalog := some census) (avoidOnReset := had.toArray) (seedResolver := some { lookup := fun _ _ _ => pure #[] })
    -- the census is shuffled per round: twenty rounds, so an avoided peer dialled early would show
    let mut orders : Array (List PeerCandidate) := #[]
    for _ in [0:20] do orders := orders.push (← pool.localCandidates {}).toList
    let ok (order : List PeerCandidate) : Bool :=
      let census := order.drop 2
      order.take 2 == [{ endpoint := manual, source := .manual }, { endpoint := remembered, source := .persisted }] &&
      census.length == censusHosts.length && census.all (·.source == .census) &&
      ((census.drop (censusHosts.length - had.length)).map (·.endpoint)).all had.contains
    let bad := orders.find? (!ok ·)
    check "reset order: manual, remembered, the other census peers, then the census peers it had"
      bad.isNone s!"{(bad.getD []).map (·.endpoint.description)}"
    let firsts := (orders.map fun o => ((o.drop 2).take 1).map (·.endpoint)).toList.eraseDups.length
    check "reset order: the other census peers still in shuffled order" (firsts > 1) s!"{firsts} first choices"
    -- a peer it had that is already connected (or cooling off) is left out like any other
    let excluded ← pool.localCandidates (({} : Std.HashSet PeerEndpoint).insert (at8333 "1.1.1.1"))
    check "reset order: an excluded peer it had is not dialled"
      (excluded.size == censusHosts.length + 1 && !excluded.any (·.endpoint == at8333 "1.1.1.1") &&
       excluded.back?.map (·.endpoint) == some (at8333 "77.88.8.8"))
      s!"{excluded.map (·.endpoint.description)}"
  -- FilterSyncTests.overlayDeadlines: Tor and I2P peers get longer filter and block deadlines
  check "deadline: 100 clearnet filters, 30 s" (FilterSync.chunkTimeoutSeconds 100 == 30)
  check "deadline: 1000 clearnet filters, 120 s" (FilterSync.chunkTimeoutSeconds 1_000 == 120)
  check "deadline: 100 overlay filters, 120 s" (FilterSync.chunkTimeoutSeconds 100 (overlay := true) == 120)
  check "deadline: 1000 overlay filters, 1200 s" (FilterSync.chunkTimeoutSeconds 1_000 (overlay := true) == 1_200)
  check "deadline: a clearnet block keeps its 120 s" (FilterSync.blockTimeoutMs 120_000 false == 120_000)
  check "deadline: an overlay block gets at least 300 s" (FilterSync.blockTimeoutMs 30_000 true == 300_000)
  check "deadline: a longer overlay block deadline stands" (FilterSync.blockTimeoutMs 600_000 true == 600_000)
  -- FilterSync.frontier on a headers-only chain: nothing scanned, then the genesis block scanned
  let pool ← PeerPool.new NetworkParams.regtest (seedResolver := some { lookup := fun _ _ _ => pure #[] })
  let store ← match ← (HeaderStore.open NetworkParams.regtest none).toBaseIO with
    | .ok s => pure s | .error e => throw (IO.userError s!"headers: {e}")
  let open? (start : UInt32) : IO FilterSyncIO := do
    match ← (FilterSyncIO.new pool store start).toBaseIO with
    | .ok f => pure f | .error e => throw (IO.userError s!"filters: {e}")
  check "frontier: nothing scanned has no hash" ((← (← open? 0).frontier) == (0, none))
  check "frontier: the hash of the last block scanned" ((← (← open? 1).frontier) == (1, ← store.blockHash 0) &&
    (← store.blockHash 0).isSome)
  -- FilterSyncIO.new readProgressFile error cases: non-UTF8 and oversized progress file
  let nonUtf8Path := System.FilePath.mk dir / "non-utf8-filters.json"
  IO.FS.writeBinFile nonUtf8Path (ByteArray.mk #[0xFF, 0xFE, 0xFD])
  check "FilterSyncIO.new: non-UTF8 progress file reports damaged"
    (match ← (FilterSyncIO.new pool store 0 (some nonUtf8Path)).toBaseIO with
     | .error (.filterStorage (.damaged _)) => true | _ => false)
  let hugePath := System.FilePath.mk dir / "huge-filters.json"
  IO.FS.writeBinFile hugePath (ByteArray.mk (Array.replicate (FilterSync.maximumProgressBytes + 1) 0x20))
  check "FilterSyncIO.new: oversized progress file reports tooLarge"
    (match ← (FilterSyncIO.new pool store 0 (some hugePath)).toBaseIO with
     | .error (.filterStorage (.tooLarge _)) => true | _ => false)
  let _ := dir

/-! ## Against the node -/

def regtest := NetworkParams.regtest
def noSeeds : SeedResolver := { lookup := fun _ _ _ => pure #[] }

/-- Collects a stream's elements on a thread of its own. -/
def collect {α ε} (s : EventStream α ε) : IO (IO.Ref (Array α)) := do
  let r ← IO.mkRef #[]
  spawn do
    repeat
      match ← s.next with
      | .value a => r.modify (·.push a)
      | .finished _ => break
  return r

def scriptOf (n : Node) (addr : String) : IO ByteArray := do
  let info ← Json.parse (← n.wallet #["getaddressinfo", addr]) |> IO.ofExcept
  return ofHex! (jsonStr info "scriptPubKey")

def nodeFilterHeader (n : Node) (height : Nat) : IO String := do
  let hash ← n.cli #["getblockhash", toString height]
  let j ← n.json #["getblockfilter", hash]
  return jsonStr j "header"

/-! ## A scripted fake peer (Lean TCP server) for the failure paths -/

inductive FakeMode where
  /-- Accepts and never speaks. -/
  | silent
  /-- Answers version without NODE_COMPACT_FILTERS. -/
  | noFilters
  /-- Speaks the wrong network magic. -/
  | badMagic
  /-- Handshakes, then answers getheaders with one header that does not connect. -/
  | strayHeader
  /-- Handshakes, then never answers. -/
  | mute

def fakePeer (mode : FakeMode) : IO UInt16 := do
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
  server.listen 8
  let port := (← server.getSockName).port
  spawn do
    let keep := server
    let sock ← keep.accept.block
    let magic := regtest.magic
    let send (m : PeerMessage) : IO Unit :=
      (sock.send (MessageFramer.frame m.command m.payload (if mode matches .badMagic then ofHex! "deadbeef" else magic))).block
    let version (services : UInt64) : PeerMessage := .version {
      version := 70016
      services := services
      timestamp := 0
      receiver := .unspecified
      sender := .unspecified
      nonce := 7
      userAgent := "/fake:0/"
      startHeight := 0
      relay := false }
    let mut framer : MessageFramer := { magic }
    let mut alive := true
    while alive do
      let some chunk ← (sock.recv? 65536).block | break
      framer := framer.append chunk
      repeat
        match framer.nextMessage with
        | .ok (some (cmd, payload), f) =>
          framer := f
          match mode, cmd with
          | .silent, _ => pure ()
          | .noFilters, "version" => send (version 0); send .verack
          | .badMagic, "version" => send (version 64)
          | .strayHeader, "version" | .mute, "version" => send (version 64); send .verack
          | .strayHeader, "getheaders" =>
            let h := BlockHeader.mk' 1 (ByteArray.mk (Array.replicate 32 9)) (ByteArray.mk (Array.replicate 32 1)) 1 0x207fffff 0
            send (.headers #[h])
          | _, _ => pure ()
          let _ := payload
        | .ok (none, _) => break
        | .error _ => alive := false; break
    discard <| sock.shutdown.toIO
  return port

/-- Upstream `PeerClosedRequestTests.closedPeerDoesNotWait` (#176): a request on a closed peer fails with
`notConnected` within the polling budget, long before its 90 s response deadline. -/
def closedPeerChecks : IO Unit := do
  for collectMany in [false, true] do
    let peer ← PeerConnection.new { host := "127.0.0.1", port := 1 } NetworkParams.signet
    peer.disconnect
    let outcome ← IO.mkRef (none : Option (Except NetError Unit))
    spawn do
      let r ← (if collectMany then
          discard <| peer.requestMany (.ping 1) "pong" 1 (timeoutMs := 90_000)
        else discard <| peer.request (.ping 1) #["pong"] (timeoutMs := 90_000)).attempt
      outcome.set (some r)
    let done ← waitUntil 5_000 (do return (← outcome.get).isSome)
    let kind := if collectMany then "requestMany" else "request"
    check s!"a closed peer fails without waiting for its response deadline ({kind})"
      (done && (match ← outcome.get with | some (.error (.peer .notConnected)) => true | _ => false))
      (match ← outcome.get with | some (.error e) => e.description | some (.ok ()) => "accepted" | none => "still waiting")

/-- A canonical one-input, one-output transaction without a witness, spending a made-up coin: fake peers
never look inside. -/
def fakeRawTx (tag : UInt8) : ByteArray :=
  ofHex! "0200000001" ++ ByteArray.mk (Array.replicate 32 tag) ++ ofHex! "00000000" ++ ofHex! "00ffffffff" ++
    ofHex! "01e803000000000000" ++ ofHex! "0151" ++ ofHex! "00000000"

/-! ## Peers that misbehave or go quiet -/

def filled (size : Nat) (tag : UInt8) : ByteArray := ByteArray.mk (Array.replicate size tag)

def connectedTo (e : PeerEndpoint) (pingIntervalMs : Nat := 60_000) (readIdleTimeoutMs : Nat := 150_000) :
    IO PeerConnection := do
  let c ← PeerConnection.new e regtest (pingIntervalMs := pingIntervalMs) (readIdleTimeoutMs := readIdleTimeoutMs)
  runNet "connect" (c.connect 5_000)
  return c

/-- A peer past `requestMany`'s byte bound (`burstTooLarge`), which is what limits what a peer can make us
hold: exactly at the bound the burst arrives, and one byte under it the connection goes. -/
def burstChecks : IO Unit := do
  let filter : PeerMessage := .cfilter { blockHash := filled 32 7, filter := filled 1_000 8 }
  let burst := 3 * filter.payload.size
  let node ← fakeNode regtest (answer := fun send m => do
    if m matches .getcfilters _ then for _ in [0:3] do send filter)
  let ask (c : PeerConnection) (limit : Nat) :=
    c.requestMany (.getcfilters { startHeight := 0, stopHash := filled 32 0 }) "cfilter" 3 (timeoutMs := 5_000)
      (maxTotalBytes := some limit)
  let fits ← connectedTo node
  let got ← (ask fits burst).attempt
  check "a burst exactly at its byte bound arrives" (match got with | .ok ms => ms.size == 3 | _ => false)
    (match got with | .error e => e.description | .ok ms => s!"{ms.size} messages")
  check "that peer stays connected" (← fits.isConnected)
  fits.disconnect
  let over ← connectedTo node
  let refused ← (ask over (burst - 1)).attempt
  check "a burst one byte past its bound is a protocol violation"
    (match refused with
     | .error (.peer (.protocolViolation why)) => why == s!"cfilter burst of {burst} bytes exceeds the {burst - 1}-byte bound"
     | _ => false)
    (match refused with | .error e => e.description | .ok _ => "accepted")
  check "and it tears the connection down" (!(← over.isConnected))

/-- The keepalive (`keepaliveTick`): pings on its interval hold a quiet connection open while the peer
answers, and a peer that stops is torn down once `readIdleTimeoutMs` passes, failing what waits on it. -/
def keepaliveChecks : IO Unit := do
  let pings ← IO.mkRef 0
  let answering ← fakeNode regtest (answer := fun _ m => do if m matches .ping _ then pings.modify (· + 1))
  let alive ← connectedTo answering (pingIntervalMs := 100) (readIdleTimeoutMs := 1_500)
  IO.sleep 2_000
  check "a peer answering the keepalive outlives the idle timeout" (← alive.isConnected)
  check "the keepalive pings on its interval" ((← pings.get) ≥ 3) s!"{← pings.get} pings in two seconds"
  alive.disconnect
  let silent ← fakeNode regtest (pongs := false)
  let quiet ← connectedTo silent (pingIntervalMs := 100) (readIdleTimeoutMs := 1_500)
  let start ← IO.monoMsNow
  let waiting ← IO.mkRef (none : Option (Except NetError PeerMessage))
  spawn do waiting.set (some (← (quiet.request (.ping 1) #["pong"] (timeoutMs := 30_000)).attempt))
  let gone ← waitUntil 8_000 (do return !(← quiet.isConnected)) (every := 20)
  let took := (← IO.monoMsNow) - start
  check "a silent peer is torn down after the idle timeout" (gone && took ≥ 1_450) s!"{took} ms"
  discard <| waitUntil 2_000 (do return (← waiting.get).isSome) (every := 20)
  check "what waited on it fails, naming the silence"
    (match ← waiting.get with
     | some (.error (.peer (.disconnected why))) => why.startsWith "no bytes received for"
     | _ => false)
    (match ← waiting.get with | some (.error e) => e.description | some (.ok _) => "answered" | none => "still waiting")

/-- A pool that loses its peer dials another (`pruneAndReplenish`, on the monitor's interval). -/
def replenishChecks : IO Unit := do
  let hangUpA ← IO.Promise.new (α := Unit)
  let hangUpB ← IO.Promise.new (α := Unit)
  let a ← fakeNode regtest (hangUp := some hangUpA)
  let b ← fakeNode regtest (hangUp := some hangUpB)
  let pool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[a, b]) (seedResolver := some noSeeds)
    (monitorIntervalMs := 100)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 1)
  let first := (← pool.connectedPeers).map (·.endpoint)
  (if first == #[a] then hangUpA else hangUpB).resolve ()
  let other := if first == #[a] then b else a
  let moved ← waitUntil 10_000 do
    let peers ← pool.connectedPeers
    return peers.map (·.endpoint) == #[other] && (← peers.allM (·.isConnected))
  check "a pool that loses its peer dials another" moved
    s!"on {(← pool.connectedPeers).map (·.endpoint.description)}"
  pool.stop

/-- Regtest headers on genesis, with a distinct merkle-root tag so competing chains diverge cleanly. -/
def minedHeadersTagged (count : Nat) (tag : UInt8) : Array BlockHeader := Id.run do
  let mut previous := HeaderChain.genesisHeader regtest
  let mut out := #[]
  for i in [0:count] do
    let time := regtest.genesisTime + (i.toUInt32 + 1) * 600
    let mut nonce : UInt32 := 0
    let mut h := BlockHeader.mk' 1 previous.hash (filled 32 tag) time regtest.genesisBits nonce
    while !(HeaderChain.checkedWork h regtest 1).isOk do
      nonce := nonce + 1
      h := BlockHeader.mk' 1 previous.hash (filled 32 tag) time regtest.genesisBits nonce
    out := out.push h
    previous := h
  return out

/-- Regtest headers on genesis, for a chain tall enough to have filter checkpoints. -/
def minedHeaders (count : Nat) : Array BlockHeader := minedHeadersTagged count 0

/-- A peer with no headers to give, answering the filter questions with these tags as its filter data. -/
def filterAnswers (checkpoint cfheader : UInt8) (send : PeerMessage → IO Unit) : PeerMessage → IO Unit
  | .getheaders _ => send (.headers #[])
  | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[filled 32 checkpoint] })
  | .getcfheaders r =>
    send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := filled 32 0, filterHashes := #[filled 32 cfheader] })
  | _ => pure ()

/-- Peers that disagree about filters, through a real `sync`. Two manual peers and a remembered one on `::1`
make two source classes, and a vote carried by one class alone is `refuseDisputedVote`: everyone is cooled off
and nobody is condemned, since one channel's word can't say who lied. -/
def voteChecks (dir : String) : IO Unit := do
  let store ← runNet "vote headers" (HeaderStore.open regtest none)
  discard <| runNet "vote chain" (store.connect (minedHeaders 1_000))
  let syncOn (pool : PeerPool) (seats : Nat) : IO (Except NetError Unit) := do
    let seated ← waitUntil 10_000 (do return (← pool.connectedPeers).size == seats)
    check s!"vote: {seats} peers seated" seated s!"{(← pool.connectedPeers).size}"
    let filters ← runNet "vote filters" (FilterSyncIO.new pool store 0)
    (filters.sync #[] (onMatch := fun _ => pure ())).attempt
  let mismatch (r : Except NetError Unit) (reason : String) : Bool :=
    match r with | .error (.filters (.checkpointMismatch why)) => why == reason | _ => false
  let show' (r : Except NetError Unit) := match r with | .error e => e.description | .ok () => "synced"
  -- no majority: two peers, two answers
  let a ← fakeNode regtest (startHeight := 1_000) (answer := filterAnswers 1 1)
  let b ← fakeNode regtest (startHeight := 1_000) (answer := filterAnswers 2 1)
  let split ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[a, b]) (seedResolver := some noSeeds)
  split.start
  let r ← syncOn split 2
  check "vote: two peers disagree on a checkpoint, and the sync is refused"
    (mismatch r "no cfcheckpt majority across 2 peers") (show' r)
  check "vote: both are dropped and refused"
    ((← split.connectedPeers).isEmpty && (← split.rejectionReason a) == some "cfcheckpt no majority" &&
     (← split.rejectionReason b) == some "cfcheckpt no majority" && !(← split.knownGood).contains a)
  split.stop
  let threePeers (name : String) (x y z : UInt8 × UInt8) : IO (PeerPool × PeerEndpoint × PeerEndpoint × PeerEndpoint) := do
    -- at our height: a peer far below it is evicted as stale before any vote
    let manualA ← fakeNode regtest (startHeight := 1_000) (answer := filterAnswers x.1 x.2)
    let manualB ← fakeNode regtest (startHeight := 1_000) (answer := filterAnswers y.1 y.2)
    let remembered ← fakeNode regtest (v6 := true) (startHeight := 1_000) (answer := filterAnswers z.1 z.2)
    let file : System.FilePath := s!"{dir}/{name}-peers.json"
    IO.FS.writeBinFile file (PersistedPeers.encode #[{ endpoint := remembered, source := .persisted }])
    let pool ← PeerPool.new regtest (peerCount := 3) (manualPeers := #[manualA, manualB]) (peersFile := some file)
      (seedResolver := some noSeeds)
    pool.start
    return (pool, manualA, manualB, remembered)
  let allCooled (pool : PeerPool) (peers : List PeerEndpoint) (reason : String) : IO Bool := do
    let judged ← peers.allM fun e => do
      return (← pool.isCoolingDown e) && (← pool.rejectionReason e) == some reason
    return judged && (← pool.connectedPeers).isEmpty
  -- a class outvotes another on the checkpoint
  let (pool, x, y, z) ← threePeers "checkpoint-vote" (1, 1) (1, 1) (2, 1)
  let r ← syncOn pool 3
  let reason := "cfcheckpt: one source class outvotes another"
  check "vote: one class outvoting another on a checkpoint is refused" (mismatch r reason) (show' r)
  check "vote: all three are cooled off" (← allCooled pool [x, y, z] reason)
  check "vote: and the remembered peer stays remembered" ((← pool.knownGood).contains z)
  pool.stop
  -- the same on the filter headers, the checkpoint agreed
  let (pool, x, y, z) ← threePeers "cfheaders-vote" (1, 1) (1, 1) (1, 2)
  let r ← syncOn pool 3
  let reason := "cfheaders at 0: one source class outvotes another"
  check "vote: one class outvoting another on filter headers is refused" (mismatch r reason) (show' r)
  check "vote: all three are cooled off again" (← allCooled pool [x, y, z] reason)
  pool.stop
  -- a majority spanning both classes is evidence, so its dissenter alone goes
  let (pool, x, y, z) ← threePeers "spanning-vote" (1, 1) (2, 1) (1, 1)
  let _ ← syncOn pool 3
  check "vote: a majority across classes condemns its dissenter"
    ((← pool.rejectionReason y) == some "cfcheckpt mismatch" && !(← pool.knownGood).contains y)
    s!"{← pool.rejectionReason y}"
  check "vote: and leaves the majority alone" (!(← pool.isCoolingDown x) && !(← pool.isCoolingDown z))
  pool.stop

/-- The window frees a txid when its fetch fails, so another peer's announcement fetches it: without this a
payment isn't seen until the next block (`handleNotfound`, `sendFailed`). -/
def mempoolRefetchChecks : IO Unit := do
  let tx ← match Transaction.decode (fakeRawTx 1) with
    | .ok t => pure t
    | .error _ => throw (IO.userError "fakeRawTx does not decode")
  let script := (tx.outputs[0]!).scriptPubKey
  let a : PeerEndpoint := { host := "127.0.0.1", port := 1 }
  let b : PeerEndpoint := { host := "127.0.0.1", port := 2 }
  let vectors : Array InventoryVector := #[{ type := InventoryType.tx, hash := tx.txid }]
  let announced : PeerMessage := .inv { vectors }
  let opened : MempoolWindow := (({ watchScripts := Std.HashSet.ofList [script] } : MempoolWindow).start).1
  let askedOf (es : Array MempoolEffect) : Array PeerEndpoint :=
    es.filterMap fun | .sendGetData p _ => some p | _ => none
  let paid (es : Array MempoolEffect) : Bool :=
    es.any fun | .emit (.paymentSeen _ amount _) => amount == 1_000 | _ => false
  let (w, first) := opened.handle announced a 100
  check "mempool: the first announcement is fetched" (askedOf first == #[a])
  let (w, second) := w.handle announced b 101
  check "mempool: a second one waits on the fetch" (askedOf second).isEmpty
  -- notfound for something else frees nothing
  let block : InventoryPayload := { vectors := #[{ type := InventoryType.block, hash := tx.txid }] }
  let (w, _) := w.handle (.notfound block) a 102
  check "mempool: a block's notfound frees no txid" (askedOf (w.handle announced b 103).2).isEmpty
  let (w, _) := w.handle (.notfound { vectors }) a 104
  let (_, late) := w.handle (.tx tx) a 105
  check "mempool: after notfound the transaction is no longer expected" !(paid late)
  let (w, third) := w.handle announced b 106
  check "mempool: after notfound, another peer's announcement fetches it" (askedOf third == #[b])
  let (_, seen) := w.handle (.tx tx) b 107
  check "mempool: and the payment is seen" (paid seen)
  -- the getdata could not be sent
  let (w, _) := opened.handle announced a 100
  let w := w.sendFailed vectors
  check "mempool: a failed send frees the request" w.inFlight.isEmpty
  let (w, retry) := w.handle announced b 101
  check "mempool: after a failed send, another peer's announcement fetches it" (askedOf retry == #[b])
  let (_, seen) := w.handle (.tx tx) b 102
  check "mempool: and that payment is seen" (paid seen)

/-! ## The network findings of the review (#92: 7, 8, 9, 10, 16, 17, 18) -/

/-- Finding 10: taking a message moves an offset and copies nothing of what follows it. -/
def framerOffsetChecks : IO Unit := do
  let ping := MessageFramer.frame "ping" (filled 8 1) regtest.magic
  let empty := MessageFramer.frame "verack" .empty regtest.magic
  let three := ping ++ empty ++ ping
  let f : MessageFramer := ({ magic := regtest.magic } : MessageFramer).append three
  match f.nextMessage with
  | .ok (some (command, payload), f1) =>
    check "framer: the first message, the buffer left as it was" (command == "ping" && payload == filled 8 1 &&
      f1.buffer.size == three.size && f1.offset == ping.size && f1.unread == empty.size + ping.size)
    match f1.nextMessage with
    | .ok (some (c2, p2), f2) =>
      check "framer: the next one starts where the first ended" (c2 == "verack" && p2.isEmpty && f2.offset == ping.size + empty.size)
      -- half of the third is here; the rest arrives with a fourth
      let cut : MessageFramer := { f2 with buffer := f2.buffer.extract 0 (f2.buffer.size - 10) }
      check "framer: part of a message is not a message" (match cut.nextMessage with | .ok (none, g) => g.offset == cut.offset | _ => false)
      let whole := cut.append (three.extract (three.size - 10) three.size ++ empty)
      check "framer: more bytes drop what was taken" (whole.offset == 0 && whole.buffer.size == ping.size + empty.size)
      match whole.nextMessage with
      | .ok (some (c3, p3), f3) =>
        check "framer: a message split across reads" (c3 == "ping" && p3 == filled 8 1 &&
          (match f3.nextMessage with | .ok (some (c4, _), f4) => c4 == "verack" && f4.unread == 0 | _ => false))
      | _ => check "framer: a message split across reads" false
    | _ => check "framer: the next one starts where the first ended" false
  | _ => check "framer: the first message, the buffer left as it was" false
  -- a megabyte of empty messages in one read: about 19 GB of copying before, the megabyte now (the time is
  -- printed, not judged)
  let count := 40_000
  let mut flood := ByteArray.emptyWithCapacity (count * empty.size)
  for _ in [0:count] do flood := flood ++ empty
  let mut g : MessageFramer := ({ magic := regtest.magic } : MessageFramer).append flood
  let started ← IO.monoMsNow
  let mut taken := 0
  repeat
    match g.nextMessage with
    | .ok (some _, rest) => g := rest; taken := taken + 1
    | _ => break
  let spent := (← IO.monoMsNow) - started
  check s!"framer: {count} empty messages in one read are all taken" (taken == count && g.unread == 0) s!"{spent} ms"

/-- Finding 16: a subscriber's queue is bounded by bytes, so a burst of small messages is kept whole. -/
def subscriberQueueChecks : IO Unit := do
  let s : EventStream Nat Unit ← EventStream.new 0 256 (some 100)
  for i in [0:5] do s.yield i 10
  check "stream: five light elements within the weight are all kept" ((← s.state.get).queue.map (·.1) == #[0, 1, 2, 3, 4])
  s.yield 5 80
  check "stream: past the weight the oldest go, down to it"
    ((← s.state.get).queue.map (·.1) == #[3, 4, 5] && (← s.state.get).queuedWeight == 100)
  s.yield 6 150
  check "stream: an element heavier than the limit is kept alone" ((← s.state.get).queue.map (·.1) == #[6])
  check "stream: reading gives the weight back"
    ((match ← s.next with | .value 6 => true | _ => false) && (← s.state.get).queuedWeight == 0)
  let counted : EventStream Nat Unit ← EventStream.new 0 2
  for i in [0:4] do counted.yield i
  check "stream: without a weight limit the capacity counts, as before" ((← counted.state.get).queue.map (·.1) == #[2, 3])
  -- five announcements in a burst, to a subscriber that is not reading
  let inv (tag : UInt8) : PeerMessage := .inv { vectors := #[{ type := InventoryType.tx, hash := filled 32 tag }] }
  let node ← fakeNode regtest (answer := fun send m => do
    if m matches .ping _ then for tag in [1, 2, 3, 4, 5] do send (inv tag))
  let c ← connectedTo node
  let stream ← c.events
  runNet "ping" (c.ping 5_000)
  let tags : IO (Array UInt8) := do
    return (← stream.state.get).queue.filterMap fun
      | (.message (.inv p), _) => p.vectors[0]?.map (·.hash.get! 0)
      | _ => none
  let all ← waitUntil 3_000 (do return (← tags).size == 5)
  check "a burst of five announcements reaches a subscriber that has not read yet" (all && (← tags) == #[1, 2, 3, 4, 5])
    s!"{← tags}"
  c.disconnect

/-- Finding 17: one peer's announcements hold a share of the fetches, not all of them. -/
def mempoolQuotaChecks : IO Unit := do
  let a : PeerEndpoint := { host := "127.0.0.1", port := 1 }
  let b : PeerEndpoint := { host := "127.0.0.1", port := 2 }
  let txid (i : Nat) : ByteArray := ByteArray.mk #[(i / 256).toUInt8, (i % 256).toUInt8] ++ filled 30 9
  let announce (first last : Nat) : PeerMessage :=
    .inv { vectors := (Array.range (last - first)).map fun i => { type := InventoryType.tx, hash := txid (first + i) } }
  let asked (es : Array MempoolEffect) (of : PeerEndpoint) : Array ByteArray :=
    es.flatMap fun | .sendGetData p r => if p == of then r.vectors.map (·.hash) else #[] | _ => #[]
  let opened : MempoolWindow := (({ watchScripts := {} } : MempoolWindow).start).1
  let quota := opened.maxInFlightPerPeer
  let (w, first) := opened.handle (announce 0 600) a 100
  check s!"mempool: one peer's 600 announcements fetch its share ({quota})"
    (asked first a == (Array.range quota).map txid && w.inFlightTo a.description == quota)
  let (w, more) := w.handle (announce 600 700) a 101
  check "mempool: and no more while those are out" ((asked more a).isEmpty && w.inFlight.size == quota)
  let (w, other) := w.handle (announce 0 600) b 102
  check "mempool: another peer's announcements of the rest are fetched from it"
    (asked other b == (Array.range quota).map (fun i => txid (quota + i)) && w.inFlightTo b.description == quota)
  let swept := w.sweep (100 + w.requestTimeout + 2)
  check "mempool: a share is free again once its fetches time out"
    (swept.inFlightTo a.description == 0 && (asked (swept.handle (announce 0 10) a 200).2 a).size == 10)
  let tight : MempoolWindow := (({ watchScripts := {}, maxInFlight := 10 } : MempoolWindow).start).1
  check "mempool: the limit across all peers still holds" ((asked (tight.handle (announce 0 600) a 100).2 a).size == 10)

/-- A fake node that keeps what it is sent and can be made to speak (`say`), once connected to. -/
structure TalkingNode where
  endpoint : PeerEndpoint
  heard : IO.Ref (Array PeerMessage)
  say : IO.Ref (Option (PeerMessage → IO Unit))

def talkingNode (onConnect : Array PeerMessage := #[]) : IO TalkingNode := do
  let heard ← IO.mkRef #[]
  let say ← IO.mkRef none
  let endpoint ← fakeNode regtest (answer := fun send m => do
    heard.modify (·.push m)
    if m matches .verack then
      say.set (some send)
      for first in onConnect do send first)
  return { endpoint, heard, say }

def TalkingNode.send (n : TalkingNode) (m : PeerMessage) : IO Unit := do
  let some send ← n.say.get | throw (IO.userError "the fake node was not connected to")
  send m

def TalkingNode.gotTx (n : TalkingNode) (txid : ByteArray) : IO Bool := do
  return (← n.heard.get).any fun | .tx t => t.txid == txid | _ => false

def TalkingNode.gotInv (n : TalkingNode) (txid : ByteArray) : IO Bool := do
  return (← n.heard.get).any fun | .inv p => p.vectors.any (·.hash == txid) | _ => false

/-- Finding 18: `getdata` is answered for a peer that was told of the transaction, while it is unconfirmed. -/
def serveOnlyTheToldChecks : IO Unit := do
  -- a fee filter above the payment's rate: this peer is never told of it
  let untold ← talkingNode (onConnect := #[.feefilter 50_000_000])
  let early ← talkingNode
  let second ← talkingNode
  let late ← talkingNode
  let pool ← PeerPool.new regtest (peerCount := 4) (manualPeers := #[untold.endpoint, early.endpoint, second.endpoint, late.endpoint])
    (seedResolver := some noSeeds)
  pool.start
  let seated ← waitUntil 5_000 (do return (← pool.connectedPeers).size == 4)
  let filtered ← waitUntil 3_000 (do
    return (← (← pool.connectedPeers).filterM fun c => do return (← c.feeFilter).isSome).size == 1)
  check "serve: four peers seated, one with a fee filter" (seated && filtered)
  let b ← runNet "serve broadcaster" (TxBroadcaster.new pool (rebroadcastBaseMs := 60_000))
  let events ← collect (← b.events)
  let txid ← runNet "serve broadcast" (b.broadcast (fakeRawTx 3) (feeRate := some 1.0))
  let told ← waitUntil 3_000 (do return (← early.gotInv txid) && (← second.gotInv txid) && (← late.gotInv txid))
  check "serve: the payment is announced to the three peers that take its fee, not the fourth"
    (told && !(← untold.gotInv txid))
  -- Empty getdata, non-tx vector, unknown txid, and duplicate txid vectors in one message
  let unknownHash := ByteArray.mk (Array.replicate 32 0x99)
  early.send (.getdata { vectors := #[] })
  early.send (.getdata { vectors := #[
    { type := InventoryType.block, hash := txid },
    { type := InventoryType.witnessTx, hash := unknownHash },
    { type := InventoryType.witnessTx, hash := txid },
    { type := InventoryType.witnessTx, hash := txid }] })
  check "serve: a peer that was told and asks is sent it" (← waitUntil 3_000 (early.gotTx txid))
  -- Re-asking from an already-served peer is silently ignored (served count stays 1)
  let ask : PeerMessage := .getdata { vectors := #[{ type := InventoryType.witnessTx, hash := txid }] }
  early.send ask
  let pinged (n : TalkingNode) (nonce : UInt64) : IO Bool := do
    n.send (.ping nonce)
    waitUntil 3_000 (do return (← n.heard.get).any fun | .pong k => k == nonce | _ => false)
  discard <| pinged early 40
  IO.sleep 150
  let earlyServedCount := ((← events.get).filter fun | .served t p => t == txid && p == early.endpoint | _ => false).size
  check "serve: duplicate vector and repeat getdata serve an announced peer only once" (earlyServedCount == 1)
    s!"{earlyServedCount}"
  -- Second announced peer asks (exercises `firstServe == false`)
  second.send ask
  check "serve: a second announced peer is also served" (← waitUntil 3_000 (second.gotTx txid))
  untold.send ask
  let read ← pinged untold 41
  IO.sleep 200
  check "serve: a peer that was never told asks and is sent nothing"
    (read && !(← untold.gotTx txid) &&
     !((← events.get).any fun | .requested t p => t == txid && p == untold.endpoint | _ => false))
  runNet "serve confirm" (b.markConfirmed txid 7)
  late.send ask
  let read ← pinged late 42
  IO.sleep 200
  check "serve: once confirmed it is sent to nobody, a peer that was told included" (read && !(← late.gotTx txid))
  b.shutdown
  pool.stop

/-- Finding 7: a payment broadcast while another change to the pending set is being saved stays, in memory
and in the file. Each round starts a broadcast and a cancel (or a confirmation) of an earlier payment at once;
before the lock, whichever saved second put back a set without the other's change. -/
def broadcastRaceChecks (dir : String) : IO Unit := do
  let pool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[]) (seedResolver := some noSeeds)
  let path : System.FilePath := s!"{dir}/race-broadcast.json"
  let b ← runNet "race broadcaster" (TxBroadcaster.new pool (some path) (rebroadcastBaseMs := 3_600_000))
  let rounds := 60
  let txidOf (tag : Nat) : IO ByteArray := do
    match Transaction.decode (fakeRawTx tag.toUInt8) with
    | .ok t => pure t.txid
    | .error _ => throw (IO.userError "fakeRawTx does not decode")
  let mut failures : Array String := #[]
  for i in [0:rounds] do
    let old := 2 * i + 10
    let new := 2 * i + 11
    discard <| runNet "race: the earlier payment" (b.broadcast (fakeRawTx old.toUInt8))
    let oldTxid ← txidOf old
    let sending ← IO.asTask (prio := .dedicated) (b.broadcast (fakeRawTx new.toUInt8)).toBaseIO
    let changing ← IO.asTask (prio := .dedicated)
      (if i % 2 == 0 then b.cancel oldTxid else b.markConfirmed oldTxid 5).toBaseIO
    for (name, result) in [("broadcast", (← IO.wait sending).map (fun r => r.map fun _ => ())), ("change", ← IO.wait changing)] do
      match result with
      | .ok (.ok ()) => pure ()
      | .ok (.error e) => failures := failures.push s!"{name} {i}: {e.description}"
      | .error e => failures := failures.push s!"{name} {i}: {e}"
  check "race: every broadcast, cancel and confirmation went through" failures.isEmpty s!"{failures}"
  let mut expected : Array ByteArray := #[]
  for i in [0:rounds] do expected := expected.push (← txidOf (2 * i + 11))
  let sorted (xs : Array ByteArray) : Array String := (xs.map hex).qsort (· < ·)
  let live := sorted (← b.pendingTxids)
  check s!"race: all {rounds} payments broadcast beside another change are still pending" (live == sorted expected)
    s!"{live.size} of {rounds}"
  -- the earlier ones: cancelled, or held as confirmed and so not pending
  let held := (← b.state.get).pending.size
  check "race: and each earlier one was cancelled or is held as confirmed" (held == rounds + rounds / 2) s!"{held} entries"
  b.shutdown
  let reloaded ← runNet "race reload" (TxBroadcaster.new pool (some path))
  check "race: the file holds the same payments" (sorted (← reloaded.pendingTxids) == sorted expected &&
    reloaded.persistenceState == .loaded (rounds + rounds / 2)) s!"{repr reloaded.persistenceState}"
  reloaded.shutdown

/-- Finding 8, headers: each header sync begins with the next seat, so a peer that answers every `getheaders`
with nothing holds one pass in two here, not every pass. -/
def headerTurnChecks : IO Unit := do
  let headers := minedHeaders 5
  let tip := headers.back!.hash
  let quiet ← fakeNode regtest (answer := fun send m => do
    if m matches .getheaders _ then send (.headers #[]))
  let honest ← fakeNode regtest (answer := fun send m => do
    if let .getheaders r := m then
      send (.headers (if r.locatorHashes[0]? == some tip then #[] else headers)))
  let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[quiet, honest]) (seedResolver := some noSeeds)
  pool.start
  let seated ← waitUntil 5_000 (do return (← pool.connectedPeers).size == 2)
  let store ← runNet "turn headers" (HeaderStore.open regtest none)
  let mut heights : Array UInt32 := #[]
  for _ in [0:2] do
    discard <| runNet "turn sync" (pool.syncHeaders store (timeoutPerPeerMs := 3_000))
    heights := heights.push (← store.height)
  check "header sync: two passes ask two seats, and the chain has the headers one of them held back"
    (seated && heights.back! == 5 && (← pool.connectedPeers).size == 2) s!"heights {heights}"
  -- catching up across all seated peers lands on the VERY FIRST pass even when the gap is only 2 headers
  check "header sync: all seated peers are asked on the first pass (no 100-block threshold)"
    (heights[0]? == some 5) s!"heights {heights}"
  pool.stop
  -- inflated handshake height (+2) is capped in effectiveStartHeight after an empty reply, and a non-manual
  -- peer that repeats empty replies past its claimed height is evicted on the second pass
  let headers2 := minedHeaders 3
  let tip2 := headers2.back!.hash
  let honest2 ← fakeNode regtest (startHeight := 3) (answer := fun send m => do
    if let .getheaders r := m then
      send (.headers (if r.locatorHashes[0]? == some tip2 then #[] else headers2)))
  let inflated ← fakeNode regtest (startHeight := 5) (answer := fun send m => do
    if m matches .getheaders _ then send (.headers #[]))
  let pool2 ← PeerPool.new { regtest with dnsSeeds := #["seed.local"] }
    (peerCount := 2) (manualPeers := #[honest2])
    (seedResolver := some { lookup := fun _ _ _ => pure #[inflated] })
  pool2.start
  let seated2 ← waitUntil 5_000 (do return (← pool2.connectedPeers).size == 2)
  let store2 ← runNet "inflated headers" (HeaderStore.open regtest none)
  discard <| runNet "inflated pass 1" (pool2.syncHeaders store2 (timeoutPerPeerMs := 3_000))
  let effAfter1 ← match (← pool2.connectedPeers).find? (·.endpoint == inflated) with
    | some p => some <$> pool2.effectiveStartHeight p
    | none => pure none
  check "header sync: empty reply caps inflated handshake height (+2) at current tip"
    (seated2 && (← store2.height) == 3 && effAfter1 == some 3 && (← pool2.connectedPeers).size == 2)
    s!"tip {← store2.height}, eff {effAfter1}, peers {(← pool2.connectedPeers).size}"
  discard <| runNet "inflated pass 2" (pool2.syncHeaders store2 (timeoutPerPeerMs := 3_000))
  let reasons2 ← pool2.rejectionReasons
  check "header sync: non-manual peer claiming > tip + 1 that replies empty twice is evicted and logged"
    (!(← pool2.connectedPeers).any (·.endpoint == inflated) &&
     (reasons2[inflated]?.map (fun r => decide ((r.splitOn "on 2 passes").length > 1))).getD false)
    s!"peers {(← pool2.connectedPeers).size}, reason {reasons2[inflated]?}"
  pool2.stop
  -- persisted knownGood peers are shuffled rather than dialed in fixed insertion order
  let tmpGood := System.FilePath.mk "/tmp" / s!"winnow-shuffle-good-{← IO.monoMsNow}.json"
  let savedPeers : Array PeerCandidate :=
    #["51.15.0.1", "51.16.0.1", "51.17.0.1", "51.18.0.1", "51.19.0.1", "51.20.0.1"].map fun h =>
      { endpoint := { host := h, port := 8333 }, source := .persisted }
  IO.FS.writeBinFile tmpGood (PersistedPeers.encode savedPeers)
  let poolGood ← PeerPool.new NetworkParams.mainnet (peersFile := some tmpGood) (seedResolver := some noSeeds)
  let mut goodFirsts : Array PeerEndpoint := #[]
  for _ in [0:20] do
    if let some first := (← poolGood.localCandidates {})[0]? then goodFirsts := goodFirsts.push first.endpoint
  try IO.FS.removeFile tmpGood catch _ => pure ()
  check "peer selection: persisted knownGood peers are shuffled"
    (goodFirsts.toList.eraseDups.length > 1) s!"{goodFirsts.toList.eraseDups.length} distinct firsts"

/-- A fake peer that handshakes normally, then hands the raw socket to `onGetHeaders` on `getheaders`. -/
def fakeRawOnGetHeaders (onGetHeaders : Std.Async.TCP.Socket.Client → IO Unit) : IO PeerEndpoint := do
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
  server.listen 8
  let port := (← server.getSockName).port
  spawn do
    let keep := server
    repeat
      let sock ← keep.accept.block
      spawn do
        let magic := regtest.magic
        let send (m : PeerMessage) : IO Unit :=
          (sock.send (MessageFramer.frame m.command m.payload magic)).block
        let mut framer : MessageFramer := { magic }
        repeat
          let some chunk ← (sock.recv? 65536).block | break
          if chunk.isEmpty then break
          framer := framer.append chunk
          let mut alive := true
          repeat
            match framer.nextMessage with
            | .ok (some (cmd, _), f) =>
              framer := f
              if cmd == "version" then
                send (.version { version := 70016, services := 64 ||| 1, timestamp := 0, receiver := .unspecified,
                                 sender := .unspecified, nonce := 9, userAgent := "/fake-raw:0/", startHeight := 3,
                                 relay := false })
                send .verack
              else if cmd == "getheaders" then
                onGetHeaders sock
            | .ok (none, _) => break
            | .error _ => alive := false; break
          if !alive then break
        discard <| sock.shutdown.toIO
  return { host := "127.0.0.1", port }

/-- Every branch of `PeerPool.catchUp`: stale-tip misbehavior, fork height merging (none→some and some→some),
header validation failure, transport timeout cooldown, non-transport protocol violation, bad-magic framing error,
2-pass unfulfilled-claim eviction in a secondary seat, and storage-unavailable early return without blaming peers. -/
def catchUpChecks (dir : String) : IO Unit := do
  let serve (hs : Array BlockHeader) (send : PeerMessage → IO Unit) : PeerMessage → IO Unit
    | .getheaders r =>
      let tip := hs.back?.map (·.hash)
      send (.headers (if tip.isSome && r.locatorHashes[0]? == tip then #[] else hs))
    | _ => pure ()
  let seatPool (primary : PeerEndpoint) (secondaries : Array PeerEndpoint) : IO (PeerPool × Bool) := do
    let gate ← IO.mkRef false
    let pool ← PeerPool.new { regtest with dnsSeeds := #["seed.local"] }
      (peerCount := 1 + secondaries.size) (manualPeers := #[primary])
      (seedResolver := some { lookup := fun _ _ _ => do
        discard <| waitUntil 5_000 gate.get
        return secondaries })
    spawn pool.start
    let p1 ← waitUntil 5_000 (do return (← pool.connectedPeers).size == 1) (every := 20)
    gate.set true
    let pAll ← waitUntil 5_000 (do return (← pool.connectedPeers).size == 1 + secondaries.size) (every := 20)
    return (pool, p1 && pAll)
  let baseHeaders := minedHeadersTagged 3 1
  -- 1. Stale claim (> 100 blocks ahead) in catchUp -> misbehaving
  let honest1 ← fakeNode regtest (startHeight := 3) (answer := serve baseHeaders)
  let liar ← fakeNode regtest (startHeight := 500) (answer := fun send m => do
    if m matches .getheaders _ then send (.headers #[]))
  let (pool1, s1) ← seatPool honest1 #[liar]
  let store1 ← runNet "catchUp liar headers" (HeaderStore.open regtest none)
  let out1 ← runNet "catchUp liar sync" (pool1.syncHeaders store1 (timeoutPerPeerMs := 3_000))
  let liarReason ← pool1.rejectionReason liar
  check "catchUp: secondary claiming > 100 blocks ahead with empty reply is marked misbehaving"
    (s1 && out1.connected == 3 && !(← pool1.connectedPeers).any (·.endpoint == liar) &&
     (liarReason.map (fun r => decide ((r.splitOn "claimed height 500").length > 1))).getD false)
    s!"connected {out1.connected}, reason {liarReason}"
  pool1.stop
  -- 2. Fork height merging: both none -> some and some -> some
  let forkA := minedHeadersTagged 2 10
  let forkB := minedHeadersTagged 3 11
  let forkC := minedHeadersTagged 5 12
  let quietF ← fakeNode regtest (startHeight := 2) (answer := fun send m => do
    if m matches .getheaders _ then send (.headers #[]))
  let pForkB ← fakeNode regtest (startHeight := 3) (answer := serve forkB)
  let pForkC ← fakeNode regtest (startHeight := 5) (answer := serve forkC)
  let storeFork1 ← runNet "catchUp fork1 store" (HeaderStore.open regtest none)
  discard <| runNet "catchUp fork1 seed" (storeFork1.connect forkA)
  let (poolF1, sf1) ← seatPool quietF #[pForkB]
  let outF1 ← runNet "catchUp fork1 sync" (poolF1.syncHeaders storeFork1 (timeoutPerPeerMs := 3_000))
  check "catchUp: merges minForkHeight when primary had no fork"
    (sf1 && (← storeFork1.height) == 3 && outF1.minForkHeight == some 0)
    s!"tip {← storeFork1.height}, fork {outF1.minForkHeight}"
  poolF1.stop
  let storeFork2 ← runNet "catchUp fork2 store" (HeaderStore.open regtest none)
  discard <| runNet "catchUp fork2 seed" (storeFork2.connect forkA)
  let (poolF2, sf2) ← seatPool pForkB #[pForkC]
  let outF2 ← runNet "catchUp fork2 sync" (poolF2.syncHeaders storeFork2 (timeoutPerPeerMs := 3_000))
  check "catchUp: merges minForkHeight when both primary and secondary reorg"
    (sf2 && (← storeFork2.height) == 5 && outF2.minForkHeight == some 0)
    s!"tip {← storeFork2.height}, fork {outF2.minForkHeight}"
  poolF2.stop
  -- 3. Error branches in catchUp: header doesNotConnect, transport timeout, protocolViolation, framing badMagic
  let strayNode ← fakeNode regtest (startHeight := 3) (answer := fun send m => do
    if m matches .getheaders _ then
      let bad := BlockHeader.mk' 1 (filled 32 9) (filled 32 1) 1 0x207fffff 0
      send (.headers #[bad]))
  let muteNode ← fakeNode regtest (startHeight := 3)
  let protoNode ← fakeRawOnGetHeaders fun sock =>
    (sock.send (MessageFramer.frame "headers" (ByteArray.mk #[0xFF]) regtest.magic)).block
  let badMagicNode ← fakeRawOnGetHeaders fun sock =>
    (sock.send (MessageFramer.frame "headers" (ByteArray.mk #[0x00]) (ofHex! "deadbeef"))).block
  let (poolErr, sErr) ← seatPool honest1 #[strayNode, muteNode, protoNode, badMagicNode]
  let storeErr ← runNet "catchUp err store" (HeaderStore.open regtest none)
  let outErr ← runNet "catchUp err sync" (poolErr.syncHeaders storeErr (timeoutPerPeerMs := 700))
  check "catchUp: bad headers, timeout, protocol violation, and framing errors are classified per peer"
    (sErr && outErr.connected == 3 &&
     (← poolErr.rejectionReason strayNode) == some (HeaderChainError.description .doesNotConnect) &&
     (← poolErr.isCoolingDown muteNode) &&
     (← poolErr.rejectionReason protoNode).isSome &&
     (← poolErr.rejectionReason badMagicNode).isSome &&
     (← poolErr.connectedPeers).map (·.endpoint) == #[honest1])
    s!"stray={← poolErr.rejectionReason strayNode} muteCool={← poolErr.isCoolingDown muteNode} proto={← poolErr.rejectionReason protoNode} magic={← poolErr.rejectionReason badMagicNode}"
  poolErr.stop
  -- 4. 2-pass unfulfilled claim eviction inside catchUp (inflated peer stays in secondary seat on both passes)
  let honest2 ← fakeNode regtest (startHeight := 3) (answer := serve baseHeaders)
  let inflatedSec ← fakeNode regtest (startHeight := 5) (answer := fun send m => do
    if m matches .getheaders _ then send (.headers #[]))
  let gate3 ← IO.mkRef false
  let poolEvict ← PeerPool.new { regtest with dnsSeeds := #["seed.local"] }
    (peerCount := 3) (manualPeers := #[honest1, honest2])
    (seedResolver := some { lookup := fun _ _ _ => do
      discard <| waitUntil 5_000 gate3.get
      return #[inflatedSec] })
  spawn poolEvict.start
  let sEv1 ← waitUntil 5_000 (do return (← poolEvict.connectedPeers).size == 2) (every := 20)
  gate3.set true
  let sEv2 ← waitUntil 5_000 (do return (← poolEvict.connectedPeers).size == 3) (every := 20)
  let storeEvict ← runNet "catchUp evict store" (HeaderStore.open regtest none)
  discard <| runNet "catchUp evict pass 1" (poolEvict.syncHeaders storeEvict (timeoutPerPeerMs := 3_000))
  discard <| runNet "catchUp evict pass 2" (poolEvict.syncHeaders storeEvict (timeoutPerPeerMs := 3_000))
  check "catchUp: secondary peer with 2 unfulfilled +2 claims is evicted during catchUp"
    (sEv1 && sEv2 && !(← poolEvict.connectedPeers).any (·.endpoint == inflatedSec) &&
     (← poolEvict.isCoolingDown inflatedSec))
    s!"peers {(← poolEvict.connectedPeers).size}, cool {← poolEvict.isCoolingDown inflatedSec}"
  poolEvict.stop
  -- 5. Storage unavailable during catchUp returns early without blaming the honest secondary peer
  let roDir := System.FilePath.mk s!"{dir}/catchup-gone"
  IO.FS.createDirAll roDir
  let storeGone ← runNet "catchUp gone store" (HeaderStore.open regtest (some (roDir / "headers.bin").toString))
  let quietGone ← fakeNode regtest (startHeight := 0) (answer := fun send m => do
    if m matches .getheaders _ then
      try IO.FS.removeDirAll roDir catch _ => pure ()
      send (.headers #[]))
  let (poolGone, sGone) ← seatPool quietGone #[honest1]
  let outGone ← runNet "catchUp gone sync" (poolGone.syncHeaders storeGone (timeoutPerPeerMs := 3_000))
  check "catchUp: storageUnavailable stops catchUp cleanly without rejecting the secondary peer"
    (sGone && outGone.connected == 0 && (← poolGone.connectedPeers).any (·.endpoint == honest1) &&
     (← poolGone.rejectionReason honest1).isNone)
    s!"connected {outGone.connected}, reason {← poolGone.rejectionReason honest1}"
  poolGone.stop
  -- 6. A secondary still on a branch with less work than the chain held (it has not heard of the blocks that
  -- won) told nothing wrong: it keeps its seat and is not refused for the session
  let lagging ← fakeNode regtest (startHeight := 1) (answer := serve (minedHeadersTagged 1 20))
  let storeLag ← runNet "catchUp lag store" (HeaderStore.open regtest none)
  discard <| runNet "catchUp lag seed" (storeLag.connect baseHeaders)
  let (poolLag, sLag) ← seatPool honest1 #[lagging]
  let outLag ← runNet "catchUp lag sync" (poolLag.syncHeaders storeLag (timeoutPerPeerMs := 3_000))
  check "catchUp: a secondary on a branch with less work keeps its seat and is not refused"
    (sLag && outLag.connected == 0 && (← storeLag.height) == 3 &&
     (← poolLag.connectedPeers).any (·.endpoint == lagging) && (← poolLag.rejectionReason lagging).isNone)
    s!"tip {← storeLag.height}, connected {outLag.connected}, reason {← poolLag.rejectionReason lagging}"
  poolLag.stop

/-- Finding 8, filters: a peer whose filters fail the scan is rested, so the next pass asks another. -/
def restedScanPeerChecks : IO Unit := do
  let headers := minedHeaders 3
  let hashes := #[(HeaderChain.genesisHeader regtest).hash] ++ headers.map (·.hash)
  let node ← fakeNode regtest (startHeight := 3) (answer := fun send m => do
    match m with
    | .getheaders _ => send (.headers #[])
    | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[] })
    | .getcfheaders r =>
      send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := filled 32 0, filterHashes := Array.replicate 4 (filled 32 1) })
    -- filters that are not the ones its own headers commit to
    | .getcfilters _ => for h in hashes do send (.cfilter { blockHash := h, filter := filled 40 9 })
    | _ => pure ())
  let pool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[node]) (seedResolver := some noSeeds)
  pool.start
  let seated ← waitUntil 5_000 (do return (← pool.connectedPeers).size == 1)
  let store ← runNet "rest headers" (HeaderStore.open regtest none)
  discard <| runNet "rest chain" (store.connect headers)
  let filters ← runNet "rest filters" (FilterSyncIO.new pool store 0)
  let r ← (filters.sync #[] (onMatch := fun _ => pure ())).attempt
  check "scan: filters that contradict their headers fail the pass"
    (seated && (match r with | .error (.filters (.filterHeaderMismatch 0)) => true | _ => false))
    (match r with | .error e => e.description | .ok () => "synced")
  check "scan: and the peer that sent them is rested, not left in its seat"
    ((← pool.isCoolingDown node) && (← pool.connectedPeers).isEmpty && (← filters.nextScanHeight) == 0)
  pool.stop

/-- A node whose filter index is a block behind drops `getcfheaders` for the tip without a word. It is asked again
and keeps its seat; and a node that was only slow, so answers twice, does not have its second answer taken for
the next request's. -/
def askedAgainChecks : IO Unit := do
  let headers := minedHeaders 1
  let hashes := #[(HeaderChain.genesisHeader regtest).hash] ++ headers.map (·.hash)
  let filter := filled 40 9
  let asked ← IO.mkRef 0
  let behind ← fakeNode regtest (startHeight := 1) (answer := fun send m => do
    match m with
    | .getheaders _ => send (.headers #[])
    | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[] })
    | .getcfheaders r =>
      if (← asked.modifyGet fun n => (n, n + 1)) > 0 then
        send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := filled 32 0,
                           filterHashes := Array.replicate 2 (GCSFilter.filterHash filter) })
    | .getcfilters _ => for h in hashes do send (.cfilter { blockHash := h, filter })
    | _ => pure ())
  let pool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[behind]) (seedResolver := some noSeeds)
  pool.start
  let seated ← waitUntil 5_000 (do return (← pool.connectedPeers).size == 1)
  let store ← runNet "again headers" (HeaderStore.open regtest none)
  discard <| runNet "again chain" (store.connect headers)
  let filters ← runNet "again filters" (FilterSyncIO.new pool store 0)
  let r ← (filters.sync #[] (onMatch := fun _ => pure ())).attempt
  check "ask again: a node whose filter index is behind is asked again, and the pass reaches the tip"
    (seated && r matches .ok () && (← asked.get) == 2 && (← filters.nextScanHeight) == 2)
    s!"{match r with | .ok () => "synced" | .error e => e.description}; asked {← asked.get}"
  check "ask again: and it keeps its seat" (!(← pool.isCoolingDown behind) && (← pool.connectedPeers).size == 1)
  pool.stop
  let slow ← fakeNode regtest (answer := fun send m => do
    if let .getcfheaders r := m then
      if r.startHeight == 0 then IO.sleep 400
      send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := filled 32 0, filterHashes := #[] }))
  let c ← connectedTo slow
  let ask (start : UInt32) (tag : UInt8) : IO Bool := do
    let r ← (c.request (.getcfheaders { startHeight := start, stopHash := filled 32 tag }) #["cfheaders"] 10_000
      (againMs := some 150)).attempt
    return match r with | .ok (.cfheaders m) => m.stopHash == filled 32 tag | _ => false
  let first ← ask 0 1
  let second ← ask 1 2
  check "ask again: a slow node's second answer is not taken for the next request's" (first && second) s!"{first}, {second}"
  c.disconnect

/-- A batch's filters come from every approved seat: two peers share the chunks of one batch, and a chunk a
peer fails goes to the other, so the pass finishes and only the peer that failed is rested. -/
def sharedScanChecks : IO Unit := do
  let blocks := 250
  let headers := minedHeaders blocks
  let hashes := #[(HeaderChain.genesisHeader regtest).hash] ++ headers.map (·.hash)
  let heightOf : Std.HashMap ByteArray Nat := (List.range hashes.size).foldl (fun m i => m.insert hashes[i]! i) {}
  let filter := filled 40 9
  -- a node whose filters are the ones its own headers commit to, counting the chunks it was asked for
  let node (asked : IO.Ref Nat) (honest : Bool) : IO PeerEndpoint := fakeNode regtest (startHeight := blocks.toInt32)
    (answer := fun send m => do
      match m with
      | .getheaders _ => send (.headers #[])
      | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[] })
      | .getcfheaders r =>
        let stop := heightOf[r.stopHash]?.getD 0
        send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := filled 32 0,
                           filterHashes := Array.replicate (stop + 1 - r.startHeight.toNat) (GCSFilter.filterHash filter) })
      | .getcfilters r =>
        asked.modify (· + 1)
        let stop := heightOf[r.stopHash]?.getD 0
        for h in [r.startHeight.toNat:stop + 1] do
          send (.cfilter { blockHash := hashes[h]!, filter := if honest then filter else filled 40 8 })
      | _ => pure ())
  let run (secondHonest : Bool) : IO (Except NetError Unit × Nat × Nat × Bool × Bool × UInt32) := do
    let a ← IO.mkRef 0
    let b ← IO.mkRef 0
    let first ← node a true
    let second ← node b secondHonest
    let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[first, second]) (seedResolver := some noSeeds)
    pool.start
    discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 2)
    let store ← runNet "shared headers" (HeaderStore.open regtest none)
    discard <| runNet "shared chain" (store.connect headers)
    let filters ← runNet "shared filters" (FilterSyncIO.new pool store 0)
    let r ← (filters.sync #[] (onMatch := fun _ => pure ())).attempt
    let out := (r, ← a.get, ← b.get, ← pool.isCoolingDown first, ← pool.isCoolingDown second, ← filters.nextScanHeight)
    pool.stop
    return out
  let (r, a, b, restedA, restedB, next) ← run true
  check "shared scan: two honest seats share one batch's chunks, and the pass reaches the tip"
    (r matches .ok () && a ≥ 1 && b ≥ 1 && a + b == 3 && !restedA && !restedB && next == (blocks + 1).toUInt32)
    s!"{match r with | .ok () => "synced" | .error e => e.description}; asked {a} and {b}; next {next}"
  let (r, a, _, restedA, restedB, next) ← run false
  check "shared scan: a chunk one seat fails goes to the other, and only the one that failed is rested"
    (r matches .ok () && a ≥ 3 && !restedA && restedB && next == (blocks + 1).toUInt32)
    s!"{match r with | .ok () => "synced" | .error e => e.description}; honest asked {a}; next {next}"

/-- A range scan cut by its byte or time cap keeps the contiguous prefix of verified chunks it finished:
with `stopAtCaps := true` it returns cleanly incomplete at the chunk end, a second run resumes from `h + 1`
without re-fetching earlier heights, and with `stopAtCaps := false` it still throws while persisting the
chunk end on disk. -/
def cappedRangeKeepsChunks (dir : String) : IO Unit := do
  let blocks := 2_500
  let headers := minedHeaders blocks
  let hashes := #[(HeaderChain.genesisHeader regtest).hash] ++ headers.map (·.hash)
  let heightOf : Std.HashMap ByteArray Nat := (List.range hashes.size).foldl (fun m i => m.insert hashes[i]! i) {}
  let filter := ByteArray.mk #[0]
  let fhash := GCSFilter.filterHash filter
  let fheaders : Array ByteArray := Id.run do
    let mut out := Array.mkEmpty hashes.size
    let mut prev := filled 32 0
    for _ in [0:hashes.size] do
      let next := sha256d (fhash ++ prev)
      out := out.push next
      prev := next
    return out
  let asked ← IO.mkRef (#[] : Array UInt32)
  let node : IO PeerEndpoint := fakeNode regtest (startHeight := blocks.toInt32)
    (answer := fun send m => do
      match m with
      | .getheaders _ => send (.headers #[])
      | .getcfcheckpt r =>
        let stop := heightOf[r.stopHash]?.getD 0
        let checkpoints := (Array.range (stop / 1000)).map fun k => fheaders[(k + 1) * 1000]!
        send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := checkpoints })
      | .getcfheaders r =>
        let stop := heightOf[r.stopHash]?.getD 0
        let prev := if r.startHeight == 0 then filled 32 0 else fheaders[r.startHeight.toNat - 1]!
        send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := prev,
                           filterHashes := Array.replicate (stop + 1 - r.startHeight.toNat) fhash })
      | .getcfilters r =>
        asked.modify (·.push r.startHeight)
        let stop := heightOf[r.stopHash]?.getD 0
        for h in [r.startHeight.toNat:stop + 1] do
          send (.cfilter { blockHash := hashes[h]!, filter })
      | _ => pure ())
  let first ← node
  let second ← node
  let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[first, second]) (seedResolver := some noSeeds)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 2)
  let store ← runNet "capped headers" (HeaderStore.open regtest none)
  discard <| runNet "capped chain" (store.connect headers)
  let filters ← runNet "capped filters" (FilterSyncIO.new pool store 0)
  let spk := ByteArray.mk #[0x51, 0x20] ++ filled 32 0x11
  let cap := RangeScanLimits.make (maxFilterBytes := 3 * 100 * filter.size + 50)
  let path1 : System.FilePath := s!"{dir}/capped-range-stop.json"
  let out1 ← runNet "capped range stopAtCaps" (filters.scanRange 0 2_499 #[spk] (limits := cap) (path := some path1)
    (onMatch := fun _ => pure ()) (stopAtCaps := true))
  let h := out1.scannedThrough.getD 0
  check "capped range: stopAtCaps returns incomplete at a chunk end"
    (!out1.isComplete && out1.scannedThrough.isSome && h ≥ 299 && h < 999 && (h + 1) % 100 == 0)
    s!"complete {out1.isComplete}, scannedThrough {out1.scannedThrough}"
  asked.set #[]
  let out2 ← runNet "capped range resume" (filters.scanRange 0 2_499 #[spk] (path := some path1)
    (onMatch := fun _ => pure ()) (stopAtCaps := true))
  let starts ← asked.get
  check "capped range: a second run resumes from h + 1, asks only past h, and finishes complete"
    (out2.isComplete && out2.scannedThrough == some 2_499 && !starts.isEmpty && starts.all (· > h) && starts.contains (h + 1))
    s!"complete {out2.isComplete}, scannedThrough {out2.scannedThrough}, starts {starts.qsort (· < ·)}"
  let path2 : System.FilePath := s!"{dir}/capped-range-throw.json"
  let r3 ← (filters.scanRange 0 2_499 #[spk] (limits := cap) (path := some path2) (onMatch := fun _ => pure ())).attempt
  let saved3 ← if ← fileExists path2 then some <$> IO.FS.readFile path2 else pure none
  let loaded3 := saved3.bind fun s => (RangeScanProgress.load (some s)).toOption.join
  check "capped range: without stopAtCaps the cap still throws and persists the chunk end"
    ((r3 matches .error (.range (.filterBytesExhausted ..))) && (loaded3.map (·.nextScanHeight)) == some (h + 1))
    s!"{match r3 with | .ok _ => "ok" | .error e => e.description}; saved next {loaded3.map (·.nextScanHeight)}"
  let out4 ← runNet "capped range zero time" (filters.scanRange 0 2_499 #[spk]
    (limits := RangeScanLimits.make (maxDurationMs := 0)) (onMatch := fun _ => pure ()) (stopAtCaps := true))
  check "capped range: stopAtCaps with no time left ends cleanly without reading a filter"
    (!out4.isComplete && out4.scannedThrough.isNone && out4.filterBytesRead == 0)
    s!"complete {out4.isComplete}, scannedThrough {out4.scannedThrough}, read {out4.filterBytesRead}"
  pool.stop

/-- A one-item BIP158 basic filter for `item` in the block `blockHash`, serialized (N, then the Golomb-Rice
bits): what a node would serve for a block that pays the script. -/
def oneItemFilter (blockHash item : ByteArray) : ByteArray := Id.run do
  let (k0, k1) := GCSFilter.keyWords (blockHash.extract 0 16)
  let v := GCSFilter.mulHi (sipHash k0 k1 item) GCSFilter.defaultM.toUInt64
  let p := GCSFilter.defaultP.toNat
  let mut bits : Array Bool := (Array.replicate (v >>> p.toUInt64).toNat true).push false
  for k in [0:p] do bits := bits.push (((v >>> (p - 1 - k).toUInt64) &&& 1) == 1)
  let mut bytes := ByteArray.empty
  let mut i := 0
  while i < bits.size do
    let mut b : UInt8 := 0
    for j in [0:8] do
      if bits[i + j]?.getD false then b := b ||| ((0x80 : UInt8) >>> j.toUInt8)
    bytes := bytes.push b
    i := i + 8
  return compactSize 1 ++ bytes

/-- Regtest headers on genesis whose blocks at `paying` heights hold one transaction each (their merkle root is
its txid), with those blocks: a chain whose filters can match and whose matched blocks check. -/
def payingChain (count : Nat) (paying : List Nat) : Array BlockHeader × Std.HashMap ByteArray Block := Id.run do
  let mut previous := HeaderChain.genesisHeader regtest
  let mut out := #[]
  let mut blocks : Std.HashMap ByteArray Block := {}
  for i in [0:count] do
    let height := i + 1
    let tx? := if paying.contains height then (Transaction.decode (fakeRawTx (height % 250).toUInt8)).toOption else none
    let root := (tx?.map (·.txid)).getD (filled 32 0)
    let time := regtest.genesisTime + (i.toUInt32 + 1) * 600
    let mut nonce : UInt32 := 0
    let mut h := BlockHeader.mk' 1 previous.hash root time regtest.genesisBits nonce
    while !(HeaderChain.checkedWork h regtest 1).isOk do
      nonce := nonce + 1
      h := BlockHeader.mk' 1 previous.hash root time regtest.genesisBits nonce
    out := out.push h
    if let some tx := tx? then blocks := blocks.insert h.hash { header := h, transactions := #[tx] }
    previous := h
  return (out, blocks)

/-- A node for `payingChain`: filters that match `spk` at the paying heights and are empty elsewhere, headers
that commit to them, each `getcfilters` answered after `delayMs`, and the paying blocks given or, with
`blocks := false`, refused as not found. -/
def payingNode (headers : Array BlockHeader) (blocks : Std.HashMap ByteArray Block) (spk : ByteArray)
    (delayMs : Nat := 0) (giveBlocks : Bool := true) (asked : Option (IO.Ref Nat) := none) : IO PeerEndpoint := do
  let hashes := #[(HeaderChain.genesisHeader regtest).hash] ++ headers.map (·.hash)
  let heightOf : Std.HashMap ByteArray Nat := (List.range hashes.size).foldl (fun m i => m.insert hashes[i]! i) {}
  let filters := hashes.map fun h => if blocks.contains h then oneItemFilter h spk else ByteArray.mk #[0]
  let fheaders : Array ByteArray := Id.run do
    let mut out := Array.mkEmpty hashes.size
    let mut prev := filled 32 0
    for f in filters do
      let next := sha256d (GCSFilter.filterHash f ++ prev)
      out := out.push next
      prev := next
    return out
  fakeNode regtest (startHeight := headers.size.toInt32) (answer := fun send m => do
    match m with
    | .getheaders _ => send (.headers #[])
    | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[] })
    | .getcfheaders r =>
      let stop := heightOf[r.stopHash]?.getD 0
      let prev := if r.startHeight == 0 then filled 32 0 else fheaders[r.startHeight.toNat - 1]!
      send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := prev,
                         filterHashes := (filters.extract r.startHeight.toNat (stop + 1)).map GCSFilter.filterHash })
    | .getcfilters r =>
      if let some a := asked then a.modify (· + 1)
      if delayMs > 0 then IO.sleep delayMs.toUInt32
      let stop := heightOf[r.stopHash]?.getD 0
      for h in [r.startHeight.toNat:stop + 1] do
        send (.cfilter { blockHash := hashes[h]!, filter := filters[h]! })
    | .getdata p =>
      match p.vectors[0]?.bind (fun v => blocks[v.hash]?) with
      | some b => if giveBlocks then send (.block b) else send (.notfound p)
      | none => send (.notfound p)
    | _ => pure ())

/-- A run cut by its minute while fetching still keeps the batch's first chunk, its payment delivered, so the
next run starts past it: before, the deadline refused the first hit it came to, nothing past it was kept, and
an account with a payment in a range longer than a run stopped at that payment on every run. -/
def timeCappedHitChecks : IO Unit := do
  let spk := ByteArray.mk #[0x51, 0x20] ++ filled 32 0x22
  let (headers, blocks) := payingChain 250 [50, 150]
  let first ← payingNode headers blocks spk (delayMs := 700)
  let second ← payingNode headers blocks spk (delayMs := 700)
  let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[first, second]) (seedResolver := some noSeeds)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 2)
  let store ← runNet "minute headers" (HeaderStore.open regtest none)
  discard <| runNet "minute chain" (store.connect headers)
  let filters ← runNet "minute filters" (FilterSyncIO.new pool store 0)
  let seen ← IO.mkRef (#[] : Array UInt32)
  let limits := RangeScanLimits.make (maxDurationMs := 400)
  let out1 ← runNet "minute run" (filters.scanRange 0 250 #[spk] (limits := limits)
    (onMatch := fun m => seen.modify (·.push m.height)) (stopAtCaps := true))
  let first1 ← seen.get
  check "time cap: a run cut while fetching keeps its first chunk and delivers the payment in it"
    (!out1.isComplete && out1.scannedThrough == some 99 && first1 == #[50])
    s!"complete {out1.isComplete}, scannedThrough {out1.scannedThrough}, delivered {first1}"
  seen.set #[]
  let out2 ← runNet "minute run again" (filters.scanRange 100 250 #[spk] (limits := limits)
    (onMatch := fun m => seen.modify (·.push m.height)) (stopAtCaps := true))
  let second2 ← seen.get
  check "time cap: the next run starts past it and reaches the next payment"
    ((out2.scannedThrough.getD 0) ≥ 199 && second2 == #[150])
    s!"complete {out2.isComplete}, scannedThrough {out2.scannedThrough}, delivered {second2}"
  pool.stop

/-- A matched block the seat that served its filter will not give comes from another seat, and only the seat
that withheld it is rested. -/
def blockFallbackChecks : IO Unit := do
  let spk := ByteArray.mk #[0x51, 0x20] ++ filled 32 0x33
  let (headers, blocks) := payingChain 250 [50, 150, 240]
  let a ← IO.mkRef 0
  -- the withholding seat answers filters at once, so it serves at least one of the three chunks
  let withholding ← payingNode headers blocks spk (giveBlocks := false) (asked := some a)
  let giving ← payingNode headers blocks spk (delayMs := 300)
  let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[withholding, giving]) (seedResolver := some noSeeds)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 2)
  let store ← runNet "fallback headers" (HeaderStore.open regtest none)
  discard <| runNet "fallback chain" (store.connect headers)
  let filters ← runNet "fallback filters" (FilterSyncIO.new pool store 0)
  let seen ← IO.mkRef (#[] : Array UInt32)
  let r ← (filters.sync #[spk] (onMatch := fun m => seen.modify (·.push m.height))).attempt
  let delivered ← seen.get
  let asked ← a.get
  check "block fallback: a block one seat withholds comes from the other, and the pass reaches the tip"
    (r matches .ok () && delivered == #[50, 150, 240] && asked ≥ 1 && (← filters.nextScanHeight) == 251)
    s!"{match r with | .ok () => "synced" | .error e => e.description}; delivered {delivered}; withholding asked {asked}"
  check "block fallback: only the seat that withheld it is rested"
    ((← pool.isCoolingDown withholding) && !(← pool.isCoolingDown giving))
  pool.stop

/-- Finding 9: a pin above the last checkpoint boundary that an answer agreed across source classes
contradicts is rewound, and the scan starts again below it; one class's word rewinds nothing. -/
def disputedPinChecks (dir : String) : IO Unit := do
  let pins (heights : List Nat) : Std.HashMap String String :=
    heights.foldl (fun m h => m.insert (toString h) (hex (filled 32 1))) {}
  check "disputed pin: back to the highest boundary pinned below it"
    (FilterSync.disputedAnchorBoundary (pins [999, 1000, 2000, 2500]) 2500 == some 2000 &&
     FilterSync.disputedAnchorBoundary (pins [999, 1000, 2000, 2500]) 2000 == some 1000)
  check "disputed pin: no boundary below it, so from the start"
    (FilterSync.disputedAnchorBoundary (pins [0, 500, 999]) 999 == none &&
     FilterSync.disputedAnchorBoundary (pins [1000]) 1000 == none)
  let answer : CFHeadersMessage := { stopHash := filled 32 0, previousFilterHeader := filled 32 2, filterHashes := #[] }
  check "disputed pin: an answer contradicts the pin under it, and only a pin that is there"
    (FilterSync.anchorDisputed answer 1000 (pins [999]) && !FilterSync.anchorDisputed answer 1000 (pins [998]) &&
     !FilterSync.anchorDisputed { answer with previousFilterHeader := filled 32 1 } 1000 (pins [999]) &&
     !FilterSync.anchorDisputed answer 0 (pins [0]))
  check "disputed pin: two known classes, an unknown one counting for nothing"
    (FilterSync.spansKnownClasses #[some .manual, some .persisted] && !FilterSync.spansKnownClasses #[some .manual, some .manual] &&
     !FilterSync.spansKnownClasses #[some .manual, none])
  -- through a real sync: the chain at 1000, the frontier at 1000 on a wrong pin at 999
  let store ← runNet "pin headers" (HeaderStore.open regtest none)
  discard <| runNet "pin chain" (store.connect (minedHeaders 1_000))
  let honest (send : PeerMessage → IO Unit) : PeerMessage → IO Unit
    | .getheaders _ => send (.headers #[])
    | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[filled 32 3] })
    | .getcfheaders r =>
      send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := filled 32 2, filterHashes := #[filled 32 4] })
    | _ => pure ()
  let wrong := "{\"nextScanHeight\":1000,\"filterHeaders\":{\"999\":\"" ++ hex (filled 32 1) ++ "\"}}"
  let run (name : String) (remembered : Bool) : IO (Except NetError Unit × FilterSyncIO × Array UInt32 × System.FilePath) := do
    let a ← fakeNode regtest (startHeight := 1_000) (answer := honest)
    let b ← fakeNode regtest (startHeight := 1_000) (answer := honest)
    let file : System.FilePath := s!"{dir}/{name}-peers.json"
    let mut seats := 2
    if remembered then
      let c ← fakeNode regtest (v6 := true) (startHeight := 1_000) (answer := honest)
      IO.FS.writeBinFile file (PersistedPeers.encode #[{ endpoint := c, source := .persisted }])
      seats := 3
    let pool ← PeerPool.new regtest (peerCount := seats) (manualPeers := #[a, b])
      (peersFile := if remembered then some file else none) (seedResolver := some noSeeds)
    pool.start
    let seated ← waitUntil 10_000 (do return (← pool.connectedPeers).size == seats)
    check s!"disputed pin ({name}): {seats} peers seated" seated
    let progress : System.FilePath := s!"{dir}/{name}-filters.json"
    IO.FS.writeFile progress wrong
    let filters ← runNet "pin filters" (FilterSyncIO.new pool store 990 (some progress))
    let rewound ← IO.mkRef (#[] : Array UInt32)
    let r ← (filters.sync #[] (onReorg := some fun h => rewound.modify (·.push h)) (onMatch := fun _ => pure ())).attempt
    pool.stop
    return (r, filters, ← rewound.get, progress)
  let (r, filters, rewound, progress) ← run "one-class" false
  check "disputed pin: one class's answer rewinds nothing, and the pass fails as it did"
    ((match r with | .error (.filters (.filterHeaderMismatch 1000)) => true | _ => false) && rewound.isEmpty &&
     (← filters.nextScanHeight) == 1000 && (← filters.pinnedFilterHeaders).contains "999")
    (match r with | .error e => e.description | .ok () => "synced")
  let _ := progress
  let (r, filters, rewound, progress) ← run "two-classes" true
  check "disputed pin: an answer across two classes rewinds it, the wallet told first"
    ((match r with | .ok () => true | _ => false) && rewound == #[989] && (← filters.nextScanHeight) == 990 &&
     (← filters.pinnedFilterHeaders).isEmpty)
    (match r with | .error e => e.description | .ok () => s!"told {rewound}")
  let saved ← IO.FS.readFile progress
  check "disputed pin: and the file starts again from the wallet's first height"
    (match Progress.ofJsonText saved with | .ok p => p.nextScanHeight == 990 && p.filterHeaders.isEmpty | .error _ => false) saved

/-- RFC 1928 reply descriptions (`PeerConnection.socksReplyDescription`) and every handshake, reply,
address-type, and early-EOF branch of `PeerConnection.negotiateSOCKS5` over a local scripted TCP server. -/
def socksNegotiationChecks : IO Unit := do
  let replyCodes : List (UInt8 × String) := [
    (0x01, "general failure"),
    (0x02, "connection not allowed by ruleset"),
    (0x03, "network unreachable"),
    (0x04, "host unreachable"),
    (0x05, "connection refused"),
    (0x06, "TTL expired"),
    (0x07, "command not supported"),
    (0x08, "address type not supported"),
    (0xFF, "reply code 255")]
  for (code, expected) in replyCodes do
    let got := PeerConnection.socksReplyDescription code
    check s!"socksReplyDescription 0x{hex (ByteArray.mk #[code])}" (got == expected) got
  let readExact (sock : Std.Async.TCP.Socket.Client) (n : Nat) : IO Bool := do
    let mut got := 0
    while got < n do
      match ← (sock.recv? (n - got).toUInt64).block.toBaseIO with
      | .ok (some chunk) =>
        if chunk.isEmpty then return false
        got := got + chunk.size
      | _ => return false
    return true
  let runSocks (dest : PeerEndpoint) (handler : Std.Async.TCP.Socket.Client → IO Unit) :
      IO (Except PeerError Unit) := do
    let server ← Std.Async.TCP.Socket.Server.mk
    server.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
    server.listen 4
    let port := (← server.getSockName).port
    let srv ← BaseIO.asTask (prio := .dedicated) (do
      try
        let keep := server
        let sock ← keep.accept.block
        try handler sock
        finally discard <| sock.shutdown.toIO
      catch _ => pure () : IO Unit).toBaseIO
    let client ← Std.Async.TCP.Socket.Client.mk
    (client.connect (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, port⟩)).block
    let res ← try (PeerConnection.negotiateSOCKS5 client dest).block
              finally discard <| client.shutdown.toIO
    discard <| IO.wait srv
    return res
  let target : PeerEndpoint := { host := "peer.example.onion", port := 8333 }
  let connectLen := 5 + target.host.utf8ByteSize + 2
  let afterConnect (reply : ByteArray) : Std.Async.TCP.Socket.Client → IO Unit := fun sock => do
    if !(← readExact sock 3) then return
    (sock.send (ByteArray.mk #[0x05, 0x00])).block
    if !(← readExact sock connectLen) then return
    if !reply.isEmpty then (sock.send reply).block
  let isOk : Except PeerError Unit → Bool
    | .ok () => true | .error _ => false
  let isErr (want : PeerError) : Except PeerError Unit → Bool
    | .error e => e == want | .ok () => false
  -- auth refused (05 FF)
  let rAuth ← runSocks target fun sock => do
    if ← readExact sock 3 then (sock.send (ByteArray.mk #[0x05, 0xFF])).block
  check "negotiateSOCKS5: auth refused (05 FF)"
    (isErr (.handshakeFailed "SOCKS5 proxy refused an unauthenticated connection") rAuth) s!"{repr rAuth}"
  -- early EOF during greeting
  let rEofGreeting ← runSocks target fun sock => do
    discard <| readExact sock 3
  check "negotiateSOCKS5: early EOF during greeting"
    (rEofGreeting matches .error (.disconnected _)) s!"{repr rEofGreeting}"
  -- oversized (>255 bytes) and empty destination names
  let oversized : PeerEndpoint := { host := String.ofList (List.replicate 256 'a'), port := 8333 }
  let rOver ← runSocks oversized fun sock => do
    if ← readExact sock 3 then (sock.send (ByteArray.mk #[0x05, 0x00])).block
  check "negotiateSOCKS5: oversized destination name (>255 bytes)"
    (isErr (.handshakeFailed "SOCKS5 destination name too long") rOver) s!"{repr rOver}"
  let rEmpty ← runSocks { host := "", port := 8333 } fun sock => do
    if ← readExact sock 3 then (sock.send (ByteArray.mk #[0x05, 0x00])).block
  check "negotiateSOCKS5: empty destination name"
    (isErr (.handshakeFailed "SOCKS5 destination name too long") rEmpty) s!"{repr rEmpty}"
  -- early EOF before reply header
  let rEofHead ← runSocks target (afterConnect ByteArray.empty)
  check "negotiateSOCKS5: early EOF before reply header"
    (rEofHead matches .error (.disconnected _)) s!"{repr rEofHead}"
  -- bad reply headers (wrong version 04 00 00 01 and non-zero reserved byte 05 00 01 01)
  let rBadVer ← runSocks target (afterConnect (ByteArray.mk #[0x04, 0x00, 0x00, 0x01]))
  check "negotiateSOCKS5: bad reply header version (04 00 00 01)"
    (isErr (.handshakeFailed "SOCKS5 proxy returned an invalid reply header") rBadVer) s!"{repr rBadVer}"
  let rBadRsv ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x01, 0x01]))
  check "negotiateSOCKS5: bad reply header reserved byte (05 00 01 01)"
    (isErr (.handshakeFailed "SOCKS5 proxy returned an invalid reply header") rBadRsv) s!"{repr rBadRsv}"
  -- non-zero reply code (05 05 00 01)
  let rRefused ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x05, 0x00, 0x01]))
  check "negotiateSOCKS5: non-zero reply code (05 05 00 01)"
    (isErr (.disconnected "SOCKS5 proxy: connection refused") rRefused) s!"{repr rRefused}"
  -- IPv4 (0x01), IPv6 (0x04), and domain (0x03) bound addresses
  let rV4 ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x00, 0x01, 127, 0, 0, 1, 0x20, 0x8D]))
  check "negotiateSOCKS5: IPv4 (0x01) bound address" (isOk rV4) s!"{repr rV4}"
  let rV6 ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x00, 0x04] ++ filled 16 0x01 ++ ByteArray.mk #[0x20, 0x8D]))
  check "negotiateSOCKS5: IPv6 (0x04) bound address" (isOk rV6) s!"{repr rV6}"
  let dom := "bound.example".toUTF8
  let rDom ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x00, 0x03, dom.size.toUInt8] ++ dom ++ ByteArray.mk #[0x20, 0x8D]))
  check "negotiateSOCKS5: domain (0x03) bound address" (isOk rDom) s!"{repr rDom}"
  let rDomEof ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x00, 0x03]))
  check "negotiateSOCKS5: domain (0x03) early EOF on length byte"
    (rDomEof matches .error (.disconnected _)) s!"{repr rDomEof}"
  -- unknown address type (0x09)
  let rUnknown ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x00, 0x09]))
  check "negotiateSOCKS5: unknown address type (0x09)"
    (isErr (.handshakeFailed "SOCKS5 proxy answered with an unknown address type") rUnknown) s!"{repr rUnknown}"
  -- early EOF during bound address payload
  let rPayloadEof ← runSocks target (afterConnect (ByteArray.mk #[0x05, 0x00, 0x00, 0x01, 127, 0]))
  check "negotiateSOCKS5: early EOF during bound address payload"
    (rPayloadEof matches .error (.disconnected _)) s!"{repr rPayloadEof}"

/-- `FilterSyncIO.sync` hooks (`afterHeaders`, `forwardTo`, `maxBlocks := some 0`, no-peers) and `jumpTo`. -/
def syncHookChecks : IO Unit := do
  let headers := minedHeaders 3
  let hashes := #[(HeaderChain.genesisHeader regtest).hash] ++ headers.map (·.hash)
  let heightOf : Std.HashMap ByteArray Nat := (List.range hashes.size).foldl (fun m i => m.insert hashes[i]! i) {}
  let filter := ByteArray.mk #[0]
  let fhash := GCSFilter.filterHash filter
  let fheaders : Array ByteArray := Id.run do
    let mut out := Array.mkEmpty hashes.size
    let mut prev := filled 32 0
    for _ in [0:hashes.size] do
      let next := sha256d (fhash ++ prev)
      out := out.push next
      prev := next
    return out
  let askedStarts ← IO.mkRef (#[] : Array UInt32)
  let node ← fakeNode regtest (startHeight := 3) (answer := fun send m => do
    match m with
    | .getheaders _ => send (.headers #[])
    | .getcfcheckpt r => send (.cfcheckpt { stopHash := r.stopHash, filterHeaders := #[] })
    | .getcfheaders r =>
      let stop := heightOf[r.stopHash]?.getD 0
      let prev := if r.startHeight == 0 then filled 32 0 else fheaders[r.startHeight.toNat - 1]!
      send (.cfheaders { stopHash := r.stopHash, previousFilterHeader := prev,
                         filterHashes := Array.replicate (stop + 1 - r.startHeight.toNat) fhash })
    | .getcfilters r =>
      askedStarts.modify (·.push r.startHeight)
      let stop := heightOf[r.stopHash]?.getD 0
      for h in [r.startHeight.toNat:stop + 1] do
        send (.cfilter { blockHash := hashes[h]!, filter })
    | _ => pure ())
  let store ← runNet "hook headers" (HeaderStore.open regtest none)
  discard <| runNet "hook chain" (store.connect headers)
  let emptyPool ← PeerPool.new regtest (peerCount := 1) (seedResolver := some noSeeds)
  let emptyFs ← runNet "hook empty filters" (FilterSyncIO.new emptyPool store 0)
  check "sync hooks: no connected peers throws noPeers"
    ((← (emptyFs.sync #[] (onMatch := fun _ => pure ())).attempt) matches .error (.filters .noPeers))
  let pool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[node]) (seedResolver := some noSeeds)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 1)
  let fs ← runNet "hook filters" (FilterSyncIO.new pool store 0)
  -- maxBlocks := some 0 returns cleanly without fetching filters
  runNet "hook maxBlocks 0" (fs.sync #[] (maxBlocks := some 0) (onMatch := fun _ => pure ()))
  check "sync hooks: maxBlocks := some 0 scans nothing"
    ((← fs.nextScanHeight) == 0 && (← askedStarts.get).isEmpty)
  -- forwardTo advances frontier to 2 before scanning, skipping heights 0..1
  runNet "hook forwardTo" (fs.sync #[] (onMatch := fun _ => pure ()) (forwardTo := some (pure (some 2))))
  check "sync hooks: forwardTo advances frontier and scans only remaining heights"
    ((← fs.nextScanHeight) == 4 && (← askedStarts.get) == #[2]) s!"asked {← askedStarts.get}, next {← fs.nextScanHeight}"
  -- already at tip with none hooks is a no-op
  askedStarts.set #[]
  runNet "hook at tip" (fs.sync #[] (onMatch := fun _ => pure ())
    (afterHeaders := some (pure none)) (forwardTo := some (pure none)))
  check "sync hooks: already at tip with none hooks scans nothing" ((← askedStarts.get).isEmpty)
  -- afterHeaders returning a fork fires onReorg, rewinds, and rescans from fork + 1
  let reorgs ← IO.mkRef (#[] : Array UInt32)
  runNet "hook afterHeaders" (fs.sync #[]
    (onReorg := some fun h => reorgs.modify (·.push h)) (onMatch := fun _ => pure ())
    (afterHeaders := some (pure (some 1))))
  check "sync hooks: afterHeaders fork fires onReorg and rescans from fork + 1"
    ((← reorgs.get) == #[1] && (← askedStarts.get) == #[2] && (← fs.nextScanHeight) == 4)
    s!"reorgs {← reorgs.get}, asked {← askedStarts.get}"
  -- jumpTo refuses backward/same and beyond-tip, accepts valid forward jump and keeps pins below target
  check "jumpTo: refuses non-advancing and beyond-tip targets"
    (!(← runNet "jumpTo same" (fs.jumpTo 4)) && !(← runNet "jumpTo beyond" (fs.jumpTo 5)))
  let fs2 ← runNet "hook jump filters" (FilterSyncIO.new pool store 0)
  runNet "hook jump seed" (fs2.sync #[] (maxBlocks := some 2) (onMatch := fun _ => pure ()))
  let jumped ← runNet "jumpTo valid" (fs2.jumpTo 3)
  check "jumpTo: advances frontier and preserves pins below target"
    (jumped && (← fs2.nextScanHeight) == 3 && (← fs2.pinnedFilterHeaders).contains "1" &&
     !(← fs2.pinnedFilterHeaders).contains "3")
  pool.stop

def hardeningChecks (dir : String) : IO Unit := do
  framerOffsetChecks
  subscriberQueueChecks
  mempoolQuotaChecks
  serveOnlyTheToldChecks
  broadcastRaceChecks dir
  headerTurnChecks
  catchUpChecks dir
  restedScanPeerChecks
  sharedScanChecks
  cappedRangeKeepsChunks dir
  timeCappedHitChecks
  blockFallbackChecks
  disputedPinChecks dir
  syncHookChecks

/-- The broadcaster giving up on peers that take the inv and never ask for the transaction (#39), over an
IPv4 and an IPv6 fake node (ephemeral, so high, ports): an announcement unanswered past
`announcementTimeoutMs` fails naming its peer's endpoint (`expireStaleAnnouncements`, `endpointOfKey`),
and a relay-only session whose seat has had its announcements ends with `seatsGone` (`canAnnounce`,
`endRelayOnlySessionIfSeatsGone`), leaving the payment pending. -/
def broadcastGiveUpChecks : IO Unit := do
  let v4 ← fakeNode regtest
  let v6 ← fakeNode regtest (v6 := true)
  let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[v4, v6]) (seedResolver := some noSeeds)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 2)
  let b ← runNet "give-up broadcaster" (TxBroadcaster.new pool (rebroadcastBaseMs := 200) (announcementTimeoutMs := 100))
  let events ← collect (← b.events)
  let txid ← runNet "give-up broadcast" (b.broadcast (fakeRawTx 1))
  let timedOut (ep : PeerEndpoint) : IO Bool := do
    return (← events.get).any fun | .failed t p r => t == txid && p == ep && r == "announcement timeout" | _ => false
  let both ← waitUntil 5_000 (do return (← timedOut v4) && (← timedOut v6))
  let failedAt := (← events.get).filterMap fun | .failed _ p r => some s!"{p.description} {r}" | _ => none
  check s!"announce timeout: each unanswered peer is named ({v4.description}, {v6.description})" both s!"{failedAt}"
  b.shutdown
  let b2 ← runNet "seat broadcaster" (TxBroadcaster.new pool (rebroadcastBaseMs := 200) (maxAnnouncementsPerPeer := 1))
  let events2 ← collect (← b2.events)
  let txid2 ← runNet "seat broadcast" (b2.broadcast (fakeRawTx 2))
  check "relay-only: a session opens over the fake seat" (← runNet "enterRelayOnly" (b2.enterRelayOnly 1))
  let ended ← waitUntil 5_000 (do return (← events2.get).any fun | .relaySessionEnded .seatsGone => true | _ => false)
  check "relay-only: a seat out of announcements that never asked ends the session (seatsGone)"
    (ended && !(← b2.isRelayOnly) && !(← pool.isRunning) && (← b2.pendingTxids) == #[txid2])
    (toString ((← events2.get).filterMap fun | .relaySessionEnded r => some r.rawValue | _ => none))
  b2.shutdown
  pool.stop
  -- stopped pool cannot enter relay-only; started pool trims seats, prunes dead relay seat, and stops on stopIfRelayOnly
  let rpool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[v4, v6]) (seedResolver := some noSeeds)
    (monitorIntervalMs := 50)
  check "relay-only: stopped pool keeps 0 seats" ((← rpool.enterRelayOnly 1) == 0)
  rpool.start
  discard <| waitUntil 5_000 (do return (← rpool.connectedPeers).size == 2)
  let kept ← rpool.enterRelayOnly 1
  check "relay-only: trims two peers down to one seat" (kept == 1 && (← rpool.connectedPeers).size == 1)
  if let some p := (← rpool.connectedPeers)[0]? then p.disconnect
  let pruned ← waitUntil 2_000 (do return (← rpool.connectedPeers).isEmpty)
  check "relay-only: monitor prunes a disconnected relay seat without redialling" pruned
  rpool.stopIfRelayOnly
  check "relay-only: stopIfRelayOnly stops the relay-only pool" (!(← rpool.isRunning))
  -- retractAnnouncement: a peer whose socket closed right before announce retracts cleanly without marking announced
  let rpool2 ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[v4]) (seedResolver := some noSeeds)
    (monitorIntervalMs := 60_000)
  rpool2.start
  discard <| waitUntil 5_000 (do return (← rpool2.connectedPeers).size == 1)
  let b3 ← runNet "retract broadcaster" (TxBroadcaster.new rpool2 (rebroadcastBaseMs := 60_000))
  let events3 ← collect (← b3.events)
  if let some p := (← rpool2.connectedPeers)[0]? then p.disconnect
  let txid3 ← runNet "retract broadcast" (b3.broadcast (fakeRawTx 3))
  let announcedZero ← waitUntil 2_000 (do
    return (← events3.get).any fun | .announced t n => t == txid3 && n == 0 | _ => false)
  check "retractAnnouncement: failed send retracts the peer announcement (announced 0)" announcedZero
  b3.shutdown
  rpool2.stop

/-- Upstream `PeerPoolTests` for #175: discovery as one completion stream of dials and seed answers. -/
def discoveryChecks (dir : String) : IO Unit := do
  let seeded : NetworkParams := { regtest with dnsSeeds := #["seed-a.test", "seed-b.test", "seed-c.test"] }
  -- localDialsDoNotWaitForSeeds
  let gate ← IO.Promise.new (α := Unit)
  let blocked : SeedResolver := { lookup := fun _ _ _ => do discard <| IO.wait gate.result?; pure #[] }
  let first ← fakeNode seeded
  let second ← fakeNode seeded
  let pool ← PeerPool.new seeded (peerCount := 2) (manualPeers := #[first, second]) (seedResolver := some blocked)
  spawn pool.start
  let connected ← waitUntil 20_000 (do return (← pool.connectedPeers).size == 2)
  gate.resolve ()
  check "ready local peers are seated without waiting for DNS" connected
  pool.stop
  -- seedResultsAreConsumedAsTheyArrive
  let gate2 ← IO.Promise.new (α := Unit)
  let node ← fakeNode seeded
  let halfBlocked : SeedResolver := { lookup := fun host _ _ => do
    if host == "seed-a.test" then return #[node]
    discard <| IO.wait gate2.result?
    return #[] }
  let pool2 ← PeerPool.new seeded (peerCount := 1) (seedResolver := some halfBlocked)
  spawn pool2.start
  let finished ← waitUntil 20_000 (do
    let s ← pool2.connectionStatus
    return s.connected == 1 && !s.dialing)
  gate2.resolve ()
  check "a usable seed result connects while other seeds are still waiting" finished
  pool2.stop
  -- diversityExhaustionStillResolvesSeeds
  let nodes ← (List.range 4).mapM fun _ => fakeNode seeded
  let file : System.FilePath := s!"{dir}/diversity-peers.json"
  IO.FS.writeBinFile file (PersistedPeers.encode (nodes.take 3 |>.toArray.map ({ endpoint := ·, source := .census })))
  let seedPeer := nodes[3]!
  let pool3 ← PeerPool.new seeded (peerCount := 3) (peersFile := some file) (maxParallelDials := 1)
    (seedResolver := some { lookup := fun _ _ _ => pure #[seedPeer] })
  pool3.start
  check "DNS still fills a seat after diversity skips remembered candidates"
    ((← pool3.connectedPeers).size == 3 && (← pool3.source seedPeer) == some .dnsSeed &&
     !(← pool3.connectionStatus).exhausted)
    s!"{(← pool3.connectedPeers).size} seated, seed peer {repr (← pool3.source seedPeer)}"
  pool3.stop
  -- fullPoolDoesNotWaitForSilentDial
  let good ← fakeNode regtest
  let silent ← fakeNode regtest (silent := true)
  let pool4 ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[silent, good]) (seedResolver := some noSeeds)
    (dialTimeoutMs := 90_000)
  spawn pool4.start
  let settled ← waitUntil 20_000 (do
    let s ← pool4.connectionStatus
    return s.connected == 1 && !s.dialing)
  check "a full pool closes silent surplus dials immediately" settled
  pool4.stop

def fakeChecks (dir : String) : IO Unit := do
  say "transport and pool failure paths (fake peers)"
  closedPeerChecks
  socksNegotiationChecks
  discoveryChecks dir
  let ep (port : UInt16) : PeerEndpoint := { host := "127.0.0.1", port }
  let silent ← fakePeer .silent
  let c1 ← PeerConnection.new (ep silent) regtest
  check "silent peer: handshake times out" (match ← (c1.connect 800).attempt with
    | .error (.peer .timeout) => true | _ => false)
  let nf ← fakePeer .noFilters
  let c2 ← PeerConnection.new (ep nf) regtest
  check "peer without compact filters is refused" (match ← (c2.connect 3_000).attempt with
    | .error (.peer (.missingCompactFilters 0)) => true | _ => false)
  let bm ← fakePeer .badMagic
  let c3 ← PeerConnection.new (ep bm) regtest
  check "wrong magic tears down as a framing error" (match ← (c3.connect 3_000).attempt with
    | .error (.framing .badMagic) => true | _ => false)
  -- Pool judgement: a data fault burns the peer, a timeout only cools it.
  let stray ← fakePeer .strayHeader
  let pool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[ep stray]) (seedResolver := some noSeeds)
  pool.start
  discard <| waitUntil 5_000 (do return (← pool.connectedPeers).size == 1)
  let store ← runNet "fake headers" (HeaderStore.open regtest none)
  let r ← (pool.syncHeaders store (timeoutPerPeerMs := 2_000)).attempt
  let reason ← pool.rejectionReason (ep stray)
  check "headers that do not connect: misbehaving, then exhausted"
    ((match r with | .error (.pool (.exhausted 1 _)) => true | _ => false) &&
     reason == some (HeaderChainError.description .doesNotConnect))
    (match r with | .error e => e.description | .ok _ => "ok")
  pool.stop
  let mute ← fakePeer .mute
  let pool2 ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[ep mute]) (seedResolver := some noSeeds)
  pool2.start
  discard <| waitUntil 5_000 (do return (← pool2.connectedPeers).size == 1)
  let r2 ← (pool2.syncHeaders store (timeoutPerPeerMs := 800)).attempt
  check "a peer that stops answering is cooled off, not banned"
    ((match r2 with | .error (.pool (.allPeersCoolingDown 1 _)) => true | _ => false) &&
     (← pool2.isCoolingDown (ep mute)) && (← pool2.knownGood).isEmpty == false)
    (match r2 with | .error e => e.description | .ok _ => "ok")
  pool2.stop
  broadcastGiveUpChecks
  burstChecks
  keepaliveChecks
  askedAgainChecks
  replenishChecks
  voteChecks dir
  mempoolRefetchChecks
  hardeningChecks dir

/-- 3b. Restore-only range scans (#226): a back-scan for the funded script below the forward frontier. -/
def rangeChecks (dir : String) (pool : PeerPool) (store : HeaderStore) (fs : FilterSyncIO) (spk : ByteArray)
    (tip fundHeight : Nat) (filtersPath : System.FilePath) : IO Unit := do
  let rangePath : System.FilePath := s!"{dir}/range.json"
  let rfs ← runNet "range filters" (FilterSyncIO.new pool store 0 none)
  let rtip := tip.toUInt32
  let rangeMatches ← IO.mkRef (#[] : Array Nat)
  let forwardBefore ← fs.nextScanHeight
  let out ← runNet "scanRange" (rfs.scanRange 1 rtip #[spk] (path := some rangePath)
    (onMatch := fun m => rangeMatches.modify (·.push m.height.toNat)))
  check "range: finds the payment, the run complete" ((← rangeMatches.get).contains fundHeight && out.isComplete &&
    out.matchedHeights.contains fundHeight.toUInt32 && out.iteration == 1 && out.filterBytesRead > 0) s!"{repr out}"
  check "range: the forward frontiers are untouched" ((← fs.nextScanHeight) == forwardBefore && (← rfs.nextScanHeight) == 0)
  check "range: the receipt names the node" (out.crossCheck.any (·.agreed.any (·.source == some .manual)))
  let again ← runNet "scanRange again" (rfs.scanRange 1 rtip #[spk] (path := some rangePath) (onMatch := fun _ => pure ()))
  check "range: a finished pass resumes as finished, reading nothing" (again.isComplete && again.matchedHeights.isEmpty &&
    again.filterBytesRead == 0)
  let other := ByteArray.mk #[0x51, 0x20] ++ ByteArray.mk (Array.replicate 32 0x44)
  let pass2 ← runNet "scanRange pass 2" (rfs.scanRange 1 rtip #[spk, other] (path := some rangePath)
    (onMatch := fun _ => pure ()))
  check "range: a new script set is the next pass over the range" (pass2.iteration == 2 && pass2.isComplete &&
    pass2.matchedHeights.contains fundHeight.toUInt32)
  let refused {α} (x : NetM α) (ok : RangeScanError → Bool) : IO Bool := do
    match ← x.toBaseIO with | .error (.range e) => return ok e | _ => return false
  let budgetPath : System.FilePath := s!"{dir}/range-budget.json"
  let overBudget ← (rfs.scanRange 1 rtip #[spk] (RangeScanLimits.make (maxFilterBytes := 1)) (some budgetPath) (fun _ => pure ())).attempt
  check "range: a run past its byte budget refuses, the batch committing nothing"
    ((match overBudget with | .error (.range (.filterBytesExhausted r 1)) => r > 1 | _ => false) && !(← fileExists budgetPath))
    (match overBudget with | .ok o => s!"ok {repr o}" | .error e => e.description)
  check "range: and resumes with a budget" ((← runNet "scanRange budget" (rfs.scanRange 1 rtip #[spk]
    (path := some budgetPath) (onMatch := fun _ => pure ()))).isComplete)
  check "range: no time budget is refused before a filter is read"
    (← refused (rfs.scanRange 1 rtip #[spk] (RangeScanLimits.make (maxDurationMs := 0)) none (fun _ => pure ()))
      (fun | .runTimedOut 0 => true | _ => false))
  let strictRange ← runNet "strict range" (FilterSyncIO.new pool store 0 none (crossCheckPolicy := .requireDistinctSources))
  check "range: the strict policy refuses one class before a filter is fetched"
    (match ← (strictRange.scanRange 1 rtip #[spk] (onMatch := fun _ => pure ())).toBaseIO with
     | .error (.filters (.crossCheckUnavailable _)) => true | _ => false)
  if rtip < 3000 then
    -- 2001 would run: its anchor at 2000 is itself a boundary the reference speaks for
    check "range: a range that reaches no checkpoint, with no anchor, is refused"
      (← refused (rfs.scanRange 2101 rtip #[spk] (onMatch := fun _ => pure ()))
        (fun | .rangeSpansNoCheckpoint 2101 _ => true | _ => false))
  check "range: shape refusals" ((← refused (rfs.scanRange 10 9 #[spk] (onMatch := fun _ => pure ()))
      (fun | .invalidRange 10 9 => true | _ => false)) &&
    (← refused (rfs.scanRange 10 10 #[] (onMatch := fun _ => pure ())) (· == .noWatchScripts)) &&
    (← refused (rfs.scanRange 10 11 #[spk] (RangeScanLimits.make (maxBlocks := 1)) none (fun _ => pure ()))
      (fun | .rangeTooWide 2 1 => true | _ => false)) &&
    (← refused (rfs.scanRange 10 10 #[spk, other] (RangeScanLimits.make (maxScripts := 1)) none (fun _ => pure ()))
      (fun | .tooManyScripts 2 1 => true | _ => false)) &&
    (← refused (rfs.scanRange 10 (rtip + 1) #[spk] (onMatch := fun _ => pure ()))
      (fun | .rangeAboveChain t _ => t == rtip + 1 | _ => false)))
  check "range: the forward loader refuses a range record"
    (match ← (FilterSyncIO.new pool store 0 (some rangePath)).toBaseIO with
     | .error (.filterStorage (.damaged _)) => true | _ => false)
  check "range: the range loader refuses forward progress"
    (← refused (rfs.scanRange 1 rtip #[spk] (path := some filtersPath) (onMatch := fun _ => pure ()))
      (fun | .recordDamaged r => (r.splitOn "not a range-scan record").length > 1 | _ => false))
  -- the record's rules
  let fp := RangeScanProgress.fingerprint #[spk]
  check "range: a repeated script is the same set, in any order"
    (RangeScanProgress.fingerprint #[spk, other, other] == RangeScanProgress.fingerprint #[other, spk] &&
     fp != RangeScanProgress.fingerprint #[spk, other])
  let capped : RangeScanProgress := { fromHeight := 1, toHeight := rtip, nextScanHeight := 1, watchFingerprint := fp, iteration := 1 }
  check "range: the pass cap refuses at its boundary"
    ((match RangeScanProgress.resumed (some capped) 1 rtip (RangeScanProgress.fingerprint #[other])
        (RangeScanLimits.make (maxIterations := 1)) with
      | .error (.tooManyIterations 2 1) => true | _ => false) &&
     (RangeScanProgress.resumed (some capped) 1 rtip (RangeScanProgress.fingerprint #[other])
        (RangeScanLimits.make (maxIterations := 2))).toBool)
  check "range: a pass number past the ceiling is damage"
    (match RangeScanProgress.load (some ({ capped with iteration := 51 }).toJson.compress) with
     | .error (.recordDamaged "the pass number is out of range") => true | _ => false)
  let greedy := RangeScanLimits.make 0xFFFFFFFF 1_000_000 (2 ^ 40) 86_400_000 1_000
  check "range: no cap can be raised past its ceiling" (greedy.maxBlocks == 262_800 && greedy.maxScripts == 20_000 &&
    greedy.maxFilterBytes == 1_073_741_824 && greedy.maxDurationMs == 3_600_000 && greedy.maxIterations == 50)
  let hdr := hex (ByteArray.mk (Array.replicate 32 7))
  let wide : Std.HashMap String String := (List.range 3200).foldl (fun m h => m.insert (toString (h + 1)) hdr) ({} : Std.HashMap String String)
  check "range: pruning keeps the anchor below the range" ((RangeScan.prunedRangeHeaders wide 3201 1).contains "0" == false &&
    (RangeScan.prunedRangeHeaders wide 3201 2).contains "1" && !(FilterSync.prunedFilterHeaders wide 3201).contains "2")

/-- Copies `src` to `dst` until either side closes. -/
partial def pump (src dst : Std.Async.TCP.Socket.Client) : IO Unit := do
  match ← (src.recv? 65536).block.toBaseIO with
  | .ok (some chunk) =>
    if chunk.isEmpty then discard <| dst.shutdown.toIO
    else match ← (dst.send chunk).block.toBaseIO with
      | .ok () => pump src dst
      | .error _ => discard <| src.shutdown.toIO
  | _ => discard <| dst.shutdown.toIO

/-- A SOCKS5 gateway stand-in: the no-authentication greeting, then CONNECT by name (address type 3), every
name forwarded to `target`. Records the names it was asked for; with `refuse`, answers CONNECT with reply 5. -/
def fakeSocks (target : PeerEndpoint) (refuse : Bool := false) : IO (PeerEndpoint × IO.Ref (Array String)) := do
  let asked ← IO.mkRef (#[] : Array String)
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
  server.listen 8
  let port := (← server.getSockName).port
  spawn do
    let keep := server
    repeat
      let sock ← keep.accept.block
      spawn do
        let buf ← IO.mkRef ByteArray.empty
        let take (n : Nat) : IO (Option ByteArray) := do
          while (← buf.get).size < n do
            let some chunk ← (sock.recv? 4096).block | return none
            if chunk.isEmpty then return none
            buf.modify (· ++ chunk)
          let b ← buf.get
          buf.set (b.extract n b.size)
          return some (b.extract 0 n)
        -- any greeting that offers no-authentication (curl also offers GSS-API)
        let some hello ← take 2 | return
        let some methods ← take hello[1]!.toNat | return
        unless hello[0]! == 5 && methods.toList.contains 0 do discard <| sock.shutdown.toIO; return
        (sock.send (ByteArray.mk #[5, 0])).block
        let some head ← take 5 | return
        unless head[0]! == 5 && head[1]! == 1 && head[3]! == 3 do discard <| sock.shutdown.toIO; return
        let some rest ← take (head[4]!.toNat + 2) | return
        asked.modify (·.push (String.fromUTF8! (rest.extract 0 head[4]!.toNat)))
        if refuse then
          (sock.send (ByteArray.mk #[5, 5, 0, 1, 0, 0, 0, 0, 0, 0])).block
          discard <| sock.shutdown.toIO
          return
        let up ← Std.Async.TCP.Socket.Client.mk
        (up.connect (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, target.port⟩)).block
        (sock.send (ByteArray.mk #[5, 0, 0, 1, 127, 0, 0, 1, 0, 0])).block
        let left ← buf.get
        if !left.isEmpty then (up.send left).block
        spawn (pump up sock)
        pump sock up
  return ({ host := "127.0.0.1", port }, asked)

/-- The routing gate (`RoutingTests.i2pOnlyClientRefusesPublicHosts`,
`PeerGatewayTests.torHTTPUsesTheGatewayForRemoteResolution`): I2P alone makes no HTTP request at all;
Tor alone fetches through its gateway, which is asked for the URL's host by name. -/
def routedHTTPChecks (dir : String) : IO Unit := do
  say "routed HTTP (the gateway gate)"
  let calls ← IO.mkRef 0
  let counting : HttpFetch := fun _ => do calls.modify (· + 1); return .response 200 none "OK".toUTF8
  let i2pOnly : PeerGatewayConfiguration := { networks := [.i2p], i2pProxy := some { host := "100.74.30.8", port := 4447 } }
  let refusing ← RoutedHTTPClient.ofGateways counting i2pOnly
  check "i2p only: the client is not enabled" (!refusing.enabled)
  check "i2p only: a public host is unavailable"
    (match ← (refusing.get "http://127.0.0.1:1/census/peers.json" 8).attempt with | .error (.http .unavailable) => true | _ => false)
  check "i2p only: nothing was fetched" ((← calls.get) == 0)
  let disabled ← RoutedHTTPClient.new counting (enabled := false)
  check "a disabled client refuses" ((match ← (disabled.get "https://example.com" 1024).attempt with
    | .error (.http .unavailable) => true | _ => false) && (← calls.get) == 0)
  let badProxy ← RoutedHTTPClient.new counting (proxy := some { host := "a b", port := 9050 })
  check "an implausible proxy disables the client" (!badProxy.enabled)
  let torOnly : PeerGatewayConfiguration := { networks := [.tor], torProxy := some { host := "100.74.30.9", port := 9050 } }
  let viaTor ← RoutedHTTPClient.ofGateways counting torOnly
  let both : PeerGatewayConfiguration := { networks := [.clearnet, .tor], torProxy := some { host := "100.74.30.9", port := 9050 } }
  check "tor only: through the gateway; with clearnet: direct"
    (viaTor.enabled && viaTor.proxy == torOnly.torProxy && (← RoutedHTTPClient.ofGateways counting both).proxy.isNone)
  let seen ← IO.mkRef (none : Option HttpRequest)
  let recording : HttpFetch := fun r => do seen.set (some r); return .response 200 none "OK".toUTF8
  discard <| ((← RoutedHTTPClient.ofGateways recording torOnly).get "https://example.com/x" 8).attempt
  check "tor only: every hop names the proxy, with the longer limits" (match ← seen.get with
    | some r => r.socks == torOnly.torProxy && r.requestTimeoutSeconds == 90 && r.resourceTimeoutSeconds == 180
    | none => false)
  -- The curl fetch through a SOCKS5 gateway to the local Python server (offlineChecks wrote its script).
  let server ← IO.Process.spawn { cmd := "python3", args := #["-I", s!"{dir}/http_server.py"], stdout := .piped,
                                  stderr := .null, stdin := .null }
  try
    let port := (← server.stdout.getLine).trimAscii.toString
    let (gateway, asked) ← fakeSocks { host := "127.0.0.1", port := port.toNat!.toUInt16 }
    let http ← RoutedHTTPClient.new (curlFetch "/usr/bin/curl") (proxy := some gateway)
    let body ← (http.get "http://gateway-http.invalid/ok" 100).attempt
    check "tor: the body arrives through the gateway" (match body with | .ok b => b == "hello".toUTF8 | _ => false)
      (match body with | .error e => e.description | .ok b => s!"{b.size} bytes")
    check "tor: the gateway was asked for the URL's host by name" ((← asked.get) == #["gateway-http.invalid"])
      s!"{← asked.get}"
    http.cancel
  finally
    server.kill

/-- A name as DNS carries it: each label after its length, then a zero. -/
def dnsName (host : String) : ByteArray :=
  (host.splitOn ".").foldl (fun b l => b ++ ByteArray.mk #[l.utf8ByteSize.toUInt8] ++ l.toUTF8) ByteArray.empty ++ ByteArray.mk #[0]

/-- A MagicDNS answer to a PTR query for `host`: the one name `target`. -/
def dnsPointer (id : UInt16) (host target : String) (slack : UInt16 := 0) : ByteArray :=
  let u16 (v : UInt16) : ByteArray := ByteArray.mk #[(v >>> 8).toUInt8, (v &&& 255).toUInt8]
  let name := dnsName target
  u16 id ++ u16 0x8180 ++ u16 1 ++ u16 1 ++ u16 0 ++ u16 0 ++ dnsName host ++ u16 12 ++ u16 1 ++
    ByteArray.mk #[0xc0, 12] ++ u16 12 ++ u16 1 ++ ByteArray.mk #[0, 0, 0, 60] ++ u16 (name.size.toUInt16 + slack) ++ name ++
    ByteArray.mk (Array.replicate slack.toNat 0)

/-- A MagicDNS answer for `host`: `addresses` as A records under a compression pointer to the question. -/
def dnsAnswer (id : UInt16) (host : String) (addresses : List (List UInt8)) (flags : UInt16 := 0x8180) : ByteArray := Id.run do
  let u16 (v : UInt16) : ByteArray := ByteArray.mk #[(v >>> 8).toUInt8, (v &&& 255).toUInt8]
  let mut b := u16 id ++ u16 flags ++ u16 1 ++ u16 addresses.length.toUInt16 ++ u16 0 ++ u16 0
  b := b ++ dnsName host ++ u16 1 ++ u16 1
  for a in addresses do
    b := b ++ ByteArray.mk #[0xc0, 12] ++ u16 1 ++ u16 1 ++ ByteArray.mk #[0, 0, 0, 60] ++ u16 4 ++ ByteArray.mk a.toArray
  return b

/-- 10. Tor and I2P gateways (#181, #189, #190, #193): configuration, MagicDNS answers, discovery, and a
regtest node reached by an onion name through a SOCKS5 stand-in. -/
def gatewayChecks (n : Node) : IO Unit := do
  say "gateways (Tor/I2P through SOCKS5)"
  let onion : PeerEndpoint := { host := String.ofList (List.replicate 56 'a') ++ ".onion", port := 18444 }
  let garlic : PeerEndpoint := { host := String.ofList (List.replicate 52 'b') ++ ".b32.i2p", port := 0 }
  let gw : PeerEndpoint := { host := "100.101.102.103", port := 9050 }
  check "parseProxy: host:port and [IPv6]:port"
    ((PeerGatewayConfiguration.parseProxy " 100.101.102.103:9050 ").toOption == some gw &&
     (PeerGatewayConfiguration.parseProxy "[::1]:4447").toOption == some { host := "::1", port := 4447 } &&
     (PeerGatewayConfiguration.parseProxy "gateway.local:9050").toOption == some { host := "gateway.local", port := 9050 })
  check "parseProxy refuses URLs, bare IPv6, port 0, overlay hosts"
    (["http://x:1", "::1:9050", "x:0", "x:70000", "x", "a@b:1", onion.host ++ ":9050", ""].all fun t =>
      match PeerGatewayConfiguration.parseProxy t with | .error .address => true | _ => false)
  let tor : PeerGatewayConfiguration := { networks := [.tor], torProxy := some gw }
  check "a selected overlay needs its gateway" (!({ networks := [.tor] } : PeerGatewayConfiguration).isValid &&
    !({ networks := [] } : PeerGatewayConfiguration).isValid && tor.isValid && ({} : PeerGatewayConfiguration).isValid)
  check "Tor-only permits canonical onions, not clearnet or I2P"
    (tor.permits onion && !tor.permits { host := "1.2.3.4", port := 8333 } && !tor.permits garlic &&
     !tor.permits { onion with host := "short.onion" } && !tor.permits { onion with port := 0 })
  check "an onion goes through the Tor gateway, clearnet direct"
    (tor.proxy onion == some gw && ({} : PeerGatewayConfiguration).proxy { host := "1.2.3.4", port := 8333 } == none)
  check "HTTP without clearnet goes through Tor; I2P alone has none"
    (tor.permitsHTTP && tor.httpProxy == some gw && ({} : PeerGatewayConfiguration).httpProxy == none &&
     !({ networks := [.i2p], i2pProxy := some gw } : PeerGatewayConfiguration).permitsHTTP)
  let both : PeerGatewayConfiguration := { networks := [.i2p, .tor], torProxy := some gw, i2pProxy := some { gw with port := 4447 } }
  check "configuration JSON round trip (networks in canonical order)"
    (PeerGatewayConfiguration.ofJson? both.toJson == some { both with networks := [.tor, .i2p] } &&
     PeerGatewayConfiguration.ofJson? ({} : PeerGatewayConfiguration).toJson == some {})
  -- MagicDNS
  let q : GatewayDNSQuery := { host := "winnow-tor-gateway", id := 0x1234 }
  check "DNS query bytes" (q.bytes == ByteArray.mk #[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 18] ++
    "winnow-tor-gateway".toUTF8 ++ ByteArray.mk #[0, 0, 1, 0, 1])
  check "DNS answer: tailnet A records only"
    (q.addresses (dnsAnswer 0x1234 "winnow-tor-gateway" [[100, 101, 102, 103], [8, 8, 8, 8], [100, 100, 100, 100], [100, 128, 0, 1]])
      == ["100.101.102.103"])
  check "DNS answer: wrong id, truncated, error rcode, other name give nothing"
    (q.addresses (dnsAnswer 0x4321 "winnow-tor-gateway" [[100, 101, 102, 103]]) == [] &&
     q.addresses ((dnsAnswer 0x1234 "winnow-tor-gateway" [[100, 101, 102, 103]]).extract 0 40) == [] &&
     q.addresses (dnsAnswer 0x1234 "winnow-tor-gateway" [[100, 101, 102, 103]] (flags := 0x8183)) == [] &&
     q.addresses (dnsAnswer 0x1234 "winnow-i2p-gateway" [[100, 101, 102, 103]]) == [])
  let full : GatewayDNSQuery := { host := "gw.example.ts.net", id := 0x1234 }
  check "DNS query bytes: a full name goes label by label"
    (full.bytes == ByteArray.mk #[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] ++ ByteArray.mk #[2] ++ "gw".toUTF8 ++
      ByteArray.mk #[7] ++ "example".toUTF8 ++ ByteArray.mk #[2] ++ "ts".toUTF8 ++ ByteArray.mk #[3] ++ "net".toUTF8 ++
      ByteArray.mk #[0, 0, 1, 0, 1])
  let back : GatewayDNSQuery := { host := reverseName "100.101.102.9", id := 0x1234, pointer := true }
  check "PTR: the question, and the name in its answer"
    (back.host == "9.102.101.100.in-addr.arpa" && back.bytes.extract (back.bytes.size - 4) back.bytes.size == ByteArray.mk #[0, 12, 0, 1] &&
     back.pointerName (dnsPointer 0x1234 back.host "Phone.example.ts.net") == some "phone.example.ts.net")
  check "PTR: another question's answer, a length that does not end with the name, or an A answer give nothing"
    ((back.pointerName (dnsPointer 0x4321 back.host "phone.example.ts.net")).isNone &&
     (back.pointerName (dnsPointer 0x1234 "8.102.101.100.in-addr.arpa" "phone.example.ts.net")).isNone &&
     (back.pointerName (dnsPointer 0x1234 back.host "phone.example.ts.net" (slack := 1))).isNone &&
     (back.pointerName (dnsAnswer 0x1234 back.host [[100, 101, 102, 103]])).isNone &&
     ({ back with pointer := false }.pointerName (dnsPointer 0x1234 back.host "phone.example.ts.net")).isNone &&
     back.addresses (dnsPointer 0x1234 back.host "phone.example.ts.net") == [])
  check "the tailnet suffix is what follows the device's own label, if DNS could carry it"
    (tailnetSuffix? "phone.example.ts.net" == some "example.ts.net" &&
     ["phone", "", "phone.", "phone..net", "phone.ex ample.net", "phone." ++ String.ofList (List.replicate 64 'a') ++ ".net",
      "phone." ++ ".".intercalate (List.replicate 120 "a")].all fun d => (tailnetSuffix? d).isNone)
  -- A MagicDNS that knows devices by full name only, as Tailscale's does: the bare name is NXDOMAIN.
  let asks ← IO.mkRef (#[] : Array String)
  let magic (device : String) (q : GatewayDNSQuery) : IO (Option ByteArray) := do
    asks.modify (·.push q.host)
    if q.pointer then return some (dnsPointer q.id q.host device)
    if q.host == "winnow-tor-gateway.example.ts.net" then return some (dnsAnswer q.id q.host [[100, 101, 102, 103]])
    return some (dnsAnswer q.id q.host [] (flags := 0x8183))
  check "MagicDNS: a gateway is found by its full name, under this device's own suffix"
    ((← resolveMagicDNS "winnow-tor-gateway" (magic "phone.example.ts.net") (pure (some "100.101.102.9"))) == ["100.101.102.103"] &&
     (← asks.get) == #["9.102.101.100.in-addr.arpa", "winnow-tor-gateway.example.ts.net"]) s!"{← asks.get}"
  check "MagicDNS: no such gateway, another tailnet, or no tailnet address gives nothing"
    ((← resolveMagicDNS "winnow-i2p-gateway" (magic "phone.example.ts.net") (pure (some "100.101.102.9"))) == [] &&
     (← resolveMagicDNS "winnow-tor-gateway" (magic "phone.other.ts.net") (pure (some "100.101.102.9"))) == [] &&
     (← resolveMagicDNS "winnow-tor-gateway" (magic "phone.example.ts.net") (pure none)) == [])
  asks.set #[]
  check "MagicDNS: only the two gateway names are ever asked for"
    ((← resolveMagicDNS "example.com" (magic "phone.example.ts.net") (pure (some "100.101.102.9"))) == [] && (← asks.get) == #[])
  let bare (q : GatewayDNSQuery) : IO (Option ByteArray) :=
    return if q.pointer then none else if q.host == "winnow-tor-gateway" then some (dnsAnswer q.id q.host [[100, 101, 102, 103]]) else none
  check "MagicDNS: the bare name still works where it is answered"
    ((← resolveMagicDNS "winnow-tor-gateway" bare (pure (some "100.101.102.9"))) == ["100.101.102.103"])
  check "tailnet range is 100.64/10 without MagicDNS"
    (isTailnetIPv4 "100.64.0.1" && isTailnetIPv4 "100.127.255.254" && !isTailnetIPv4 "100.128.0.1" &&
     !isTailnetIPv4 "100.63.0.1" && !isTailnetIPv4 "100.100.100.100" && !isTailnetIPv4 "10.0.0.1")
  let resolveTor : String → IO (List String) := fun h => pure (if h == "winnow-tor-gateway" then ["8.8.8.8", "100.101.102.103"] else [])
  let found ← discoverGateways resolveTor (fun _ => pure true)
  check "discovery: a Tor gateway alone drops clearnet" (found == { networks := [.tor], torProxy := some gw })
  let none_ ← discoverGateways resolveTor (fun _ => pure false)
  check "discovery: no gateway answering keeps clearnet" (none_ == {})
  -- Through the stand-in, to the regtest node.
  let (proxy, asked) ← fakeSocks n.endpoint
  check "SOCKS probe: the stand-in answers 05 00" (← probeSOCKS proxy)
  check "SOCKS probe: a Bitcoin node is not a gateway" !(← probeSOCKS n.endpoint)
  let c ← PeerConnection.new onion regtest (socksProxy := some proxy)
  runNet "connect through SOCKS5" (c.connect 10_000)
  check "an onion peer handshakes through the gateway"
    ((← c.isConnected) && (← c.peerUserAgent).startsWith "/Satoshi:")
  check "the gateway was given the onion name, unresolved" ((← asked.get).contains onion.host) s!"{← asked.get}"
  c.disconnect
  let (refusing, _) ← fakeSocks n.endpoint (refuse := true)
  let r ← PeerConnection.new onion regtest (socksProxy := some refusing)
  check "a gateway that cannot reach the peer is a transport failure"
    (match ← (r.connect 5_000).attempt with
      | .error e@(.peer (.disconnected m)) => e.isTransportPeerError && m == "SOCKS5 proxy: connection refused"
      | _ => false)
  -- The pool: Tor only, so the clearnet manual peer is never dialled and no seed is resolved.
  let seedAsks ← IO.mkRef 0
  let counting : SeedResolver := { lookup := fun _ _ _ => do seedAsks.modify (· + 1); pure #[] }
  asked.set #[]
  let pool ← PeerPool.new regtest (peerCount := 2) (manualPeers := #[n.endpoint, onion]) (seedResolver := some counting)
    (gateways := { networks := [.tor], torProxy := some proxy })
  pool.start
  check "Tor-only pool seats the onion through the gateway"
    (← waitUntil 10_000 (do return (← pool.connectedPeers).any (·.endpoint == onion)))
  discard <| waitUntil 3_000 (do return (← pool.connectionStatus).exhausted)
  let seated := (← pool.connectedPeers).map (·.endpoint)
  check "Tor-only pool never dials clearnet nor resolves seeds"
    (seated == #[onion] && (← seedAsks.get) == 0 && (← asked.get) == #[onion.host]) s!"{seated.map (·.host)}"
  pool.stop

/-- FilterSync's pure steps that the IO scan runs: `batches` (the cfheaders requests of a batch, and
`batchStop`, which the forward and range scans step by) and `verifiedBlock` on a real block, a block the
filter did not name, and one whose transactions were changed. -/
def filterSyncPure (n : Node) : IO Unit := do
  check "batches: one short batch" (FilterSync.batches 5 9 == #[(5, 9)])
  check "batches: split at maxRangePerRequest" (FilterSync.batches 0 2_500 == #[(0, 999), (1_000, 1_999), (2_000, 2_500)])
  check "batches: a single block" (FilterSync.batches 7 7 == #[(7, 7)])
  check "batches: none past the ceiling" (FilterSync.batches 10 9 == #[])
  check "batches: up to the last representable height"
    (FilterSync.batches 0xFFFFFC17 0xFFFFFFFE == #[(0xFFFFFC17, 0xFFFFFFFE)])
  let hash ← n.cli #["getblockhash", "101"]
  let raw := ofHex! (← n.cli #["getblock", hash, "0"])
  match Block.decode raw with
  | .error e => check "verifiedBlock: decode block 101" false e.name
  | .ok b =>
    let named := ofDisplayHex! hash
    check "verifiedBlock: the block the filter named" (FilterSync.verifiedBlock b named 101 matches .ok _)
    check "verifiedBlock: another block's hash"
      (match FilterSync.verifiedBlock b (ofDisplayHex! (← n.cli #["getblockhash", "100"])) 101 with
       | .error (.badPeerResponse why) => why == "block hash mismatch at 101" | _ => false)
    -- the coinbase's last byte (its lock time): the header still names the block, the merkle root no longer matches
    match Block.decode (raw.set! (raw.size - 1) (raw[raw.size - 1]! ^^^ 0x01)) with
    | .error e => check "verifiedBlock: decode the changed block" false e.name
    | .ok changed =>
      check "verifiedBlock: changed transactions"
        (match FilterSync.verifiedBlock changed named 101 with
         | .error (.badPeerResponse why) => why == "merkle root mismatch at 101" | _ => false)

/-- A reorg under a confirmed send (#38), on the node: filter sync reports the fork, and
`TxBroadcaster.rollBack` (as the app's `rollBackStores` calls it from `onReorg`) makes the tombstone
pending again, saved and announced; a reload keeps it pending, and it confirms again on the new branch.
`b` holds `txid` as a tombstone at `confirmedAt` and is shut down here; the scan is one of its own over
`store`, from just below that block. -/
def reorgUnderSendChecks (n : Node) (pool : PeerPool) (store : HeaderStore) (b : TxBroadcaster)
    (txid raw : ByteArray) (confirmedAt : Nat) (dest : String) (broadcastPath : System.FilePath)
    (mineAddr otherAddr : String) : IO Unit := do
  let events ← collect (← b.events)
  let destSpk ← scriptOf n dest
  let fs ← runNet "send filters" (FilterSyncIO.new pool store (confirmedAt - 2).toUInt32)
  n.waitFilterIndex
  runNet "filter sync to the tip" (fs.sync #[destSpk] (onMatch := fun _ => pure ()))
  discard <| n.cli #["invalidateblock", ← n.cli #["getblockhash", toString confirmedAt]]
  -- the heavier branch leaves the send out, so it waits in the node's mempool
  for _ in [0:2] do discard <| n.cli #["generateblock", otherAddr, "[]"]
  n.waitFilterIndex
  let sendForks ← IO.mkRef (#[] : Array UInt32)
  runNet "filter sync over the reorg" (fs.sync #[destSpk]
    (onReorg := some fun fork => do sendForks.modify (·.push fork); b.rollBack fork) (onMatch := fun _ => pure ()))
  check "reorg under a send: reported at the block below its confirmation"
    ((← sendForks.get) == #[(confirmedAt - 1).toUInt32]) s!"{← sendForks.get}"
  check "reorg under a send: pending again" ((← b.pendingTxids) == #[txid] && (← b.rawTransaction txid) == some raw)
  check "reorg under a send: announced again" (← waitUntil 5_000 (do
    return (← events.get).any fun | .announced t k => t == txid && k ≥ 1 | _ => false))
  b.shutdown
  let reloaded ← runNet "broadcaster reload after the reorg" (TxBroadcaster.new pool (some broadcastPath))
  check "reorg under a send: still pending after a reload" (reloaded.persistenceState == .loaded 1 && (← reloaded.pendingTxids) == #[txid])
  let reloadedEvents ← collect (← reloaded.events)
  n.mine 1 mineAddr
  n.waitFilterIndex
  let matched ← IO.mkRef (#[] : Array UInt32)
  runNet "filter sync, the send mined again" (fs.sync #[destSpk] (onMatch := fun m => do
    if m.block.transactions.any (·.txid == txid) then
      matched.modify (·.push m.height)
      reloaded.markConfirmed txid m.height))
  let reconfirmed ← waitUntil 5_000 (do return (← reloadedEvents.get).any fun | .confirmed t => t == txid | _ => false)
  check "reorg under a send: confirmed again on the new branch"
    (reconfirmed && (← reloaded.pendingTxids).isEmpty && (← matched.get) == #[(← n.height).toUInt32]) s!"matched at {← matched.get}"
  reloaded.shutdown

def nodeChecks (dir : String) (n : Node) : IO Unit := do
  say s!"node: bitcoind regtest pid {n.pid}, p2p {n.p2p}"
  let mineAddr ← n.ensureBankWallet
  let otherAddr ← n.wallet #["getnewaddress"]
  filterSyncPure n
  -- 1. Handshake
  let c ← PeerConnection.new n.endpoint regtest
  runNet "connect" (c.connect 10_000)
  let ua ← c.peerUserAgent
  check "handshake: version/verack completed" ((← c.isConnected) && ua.startsWith "/Satoshi:") ua
  check "handshake: peer signals NODE_COMPACT_FILTERS" ((← c.peerServices) &&& PeerConnection.nodeCompactFilters != 0)
  let info ← n.json #["getpeerinfo"]
  let subvers := match info with | .arr xs => xs.map (jsonStr · "subver") | _ => #[]
  check "node sees our user agent /winnow:0.1/" (subvers.contains "/winnow:0.1/") s!"{subvers}"
  runNet "ping" c.ping
  check "ping answered with pong" true
  let refused ← PeerConnection.new { host := "127.0.0.1", port := 1 } regtest
  check "refused dial is a transport error" (match ← (refused.connect 2_000).attempt with
    | .error e => e.isTransportPeerError | .ok _ => false)
  -- Chain: a funded watch script, then enough blocks for several header and filter batches.
  let watchAddr ← n.wallet #["getnewaddress"]
  let spk ← scriptOf n watchAddr
  let fundTxid ← n.wallet #["sendtoaddress", watchAddr, "1.0"]
  n.mine 1 mineAddr
  let fundHeight ← n.height
  n.mineElsewhere 2100
  let tip ← n.height
  say s!"  chain: tip {tip}, funding tx {fundTxid} at {fundHeight}"
  -- 2. Header sync through the pool
  let peersPath : System.FilePath := s!"{dir}/peers.json"
  let headersPath : System.FilePath := s!"{dir}/headers.bin"
  let filtersPath : System.FilePath := s!"{dir}/filters.json"
  let pool ← PeerPool.new regtest (manualPeers := #[n.endpoint]) (peersFile := some peersPath) (seedResolver := some noSeeds)
  pool.start
  check "pool seats the manual peer" (← waitUntil 10_000 (do return (← pool.connectedPeers).size == 1))
  let status ← pool.connectionStatus
  check "pool reports exhaustion below target" (status.exhausted && status.connected == 1 && status.target == 3)
  let store ← runNet "open headers" (HeaderStore.open regtest (some headersPath))
  let outcome ← runNet "syncHeaders" (pool.syncHeaders store)
  let best ← n.cli #["getbestblockhash"]
  check "header sync reaches the node's tip" ((← store.height).toNat == tip && displayHex (← store.tipHash) == best)
    s!"{outcome.connected} headers, tip {← store.height}"
  let reopened ← runNet "reopen headers" (HeaderStore.open regtest (some headersPath))
  let fileBytes ← IO.FS.readBinFile headersPath
  check "headers.bin round trip" ((← reopened.height) == (← store.height) && (← reopened.tipHash) == (← store.tipHash) &&
    fileBytes == (← store.snapshot).fileBytes) s!"{fileBytes.size} bytes"
  -- 3. Compact filters
  n.waitFilterIndex
  let fs ← runNet "filters open" (FilterSyncIO.new pool store 0 (some filtersPath))
  let matched ← IO.mkRef (#[] : Array (UInt32 × Bool))
  runNet "filter sync" (fs.sync #[spk] (onMatch := fun m => do
    let has := m.block.transactions.any (fun t => displayHex t.txid == fundTxid)
    matched.modify (·.push (m.height, has))))
  let ms ← matched.get
  check "filter sync matches the funded script's block" (ms.any fun (h, has) => h.toNat == fundHeight && has) s!"{ms.map (·.1)}"
  check "filter sync scans to the tip" ((← fs.nextScanHeight).toNat == tip + 1)
  check "frontier after a sync: the tip's height and hash"
    ((← fs.frontier) == ((tip + 1).toUInt32, some (ofDisplayHex! (← n.cli #["getblockhash", toString tip]))))
  let pinned ← fs.filterHeader tip.toUInt32
  check "pinned filter header equals the node's" ((pinned.map displayHex) == some (← nodeFilterHeader n tip))
  let receipt ← (fs.transaction (ofDisplayHex! fundTxid) fundHeight.toUInt32).attempt
  check "historical receipt fetched from its block" (match receipt with | .ok t => displayHex t.txid == fundTxid | _ => false)
  let fs2 ← runNet "filters reopen" (FilterSyncIO.new pool store 0 (some filtersPath))
  check "filters.json round trip" (fs2.persistenceState == .loaded && (← fs2.nextScanHeight) == (← fs.nextScanHeight) &&
    (← fs2.pinnedFilterHeaders).size == (← fs.pinnedFilterHeaders).size) s!"{(← fs.pinnedFilterHeaders).size} pinned"
  -- 3a. The cross-check receipt (#226): who agreed, through which class, persisted with the frontier.
  let xcheck ← fs.lastCrossCheck
  check "receipt: the node, as a manual peer, about the tip" (match xcheck with
    | some r => r.tipHeight.toNat == tip && r.answerDigest.length == 64 &&
        r.agreed == #[{ endpoint := n.endpoint.description, source := some .manual }]
    | none => false) s!"{repr xcheck}"
  check "receipt: one class, so not distinct sources" (xcheck.any (!·.spansDistinctSources))
  check "receipt: persisted with the frontier" ((← fs2.lastCrossCheck) == xcheck)
  let strictPath : System.FilePath := s!"{dir}/strict-filters.json"
  let strict ← runNet "strict filters" (FilterSyncIO.new pool store 0 (some strictPath) (crossCheckPolicy := .requireDistinctSources))
  check "receipt: requireDistinctSources refuses one class, having scanned nothing"
    ((match ← (strict.sync #[spk] (onMatch := fun _ => pure ())).toBaseIO with
      | .error (.filters (.crossCheckUnavailable _)) => true | _ => false) && (← strict.nextScanHeight) == 0 &&
     !(← fileExists strictPath))
  -- the file names what it is, and the rules a receipt is held to
  let some r := xcheck | throw (IO.userError "no receipt")
  let withRecord : Progress := { nextScanHeight := 5, crossCheck := some r, record := some "range" }
  check "progress: a range record is refused by the forward loader"
    (match FilterSync.load (some withRecord.toJson.compress) 0 with | .error (.damaged _) => true | _ => false)
  let badDigest : CrossCheckReceipt := { r with answerDigest := "00" }
  let withBadDigest : Progress := { nextScanHeight := 5, crossCheck := some badDigest }
  check "progress: a bad digest is refused" (match FilterSync.load (some withBadDigest.toJson.compress) 0 with
    | .error (.damaged _) => true | _ => false)
  let withReceipt : Progress := { nextScanHeight := 5, crossCheck := some r }
  let unknownClass := withReceipt.toJson.compress.replace "\"manual\"" "\"tailnet\""
  check "progress: an unknown source class reads as none" (match FilterSync.load (some unknownClass) 0 with
    | .ok (_, p) => p.crossCheck.any (·.agreed.all (·.source.isNone)) | .error _ => false)
  check "progress: a rollback drops the receipt" (match FilterSync.rollBack withReceipt 2 with
    | some p => p.crossCheck.isNone && p.nextScanHeight == 3 | none => false)
  -- 3b. Restore-only range scans (#226)
  rangeChecks dir pool store fs spk tip fundHeight filtersPath
  -- 4. A reorg: invalidate three blocks, mine four elsewhere.
  let tipBefore ← n.height
  let forkAt := tipBefore - 3
  discard <| n.cli #["invalidateblock", ← n.cli #["getblockhash", toString (forkAt + 1)]]
  n.mine 4 otherAddr
  let tipAfter ← n.height
  n.waitFilterIndex
  let reorgs ← IO.mkRef (#[] : Array UInt32)
  runNet "filter sync after reorg" (fs.sync #[spk] (onReorg := some fun h => reorgs.modify (·.push h)) (onMatch := fun _ => pure ()))
  check "reorg reported at the fork before filters resume" ((← reorgs.get) == #[forkAt.toUInt32]) s!"{← reorgs.get}"
  check "reorg: headers follow the heavier branch" ((← store.height).toNat == tipAfter &&
    displayHex (← store.tipHash) == (← n.cli #["getbestblockhash"]))
  check "reorg: filters rescanned on the new branch" ((← fs.nextScanHeight).toNat == tipAfter + 1 &&
    ((← fs.filterHeader tipAfter.toUInt32).map displayHex) == some (← nodeFilterHeader n tipAfter))
  -- 5. A stale sibling of equal work, then a heavier branch.
  let oldTip ← store.tipHash
  discard <| n.cli #["invalidateblock", ← n.cli #["getbestblockhash"]]
  -- A fresh coinbase address, or the sibling would be the invalidated block itself.
  n.mine 1 (← n.wallet #["getnewaddress"])
  let sib ← runNet "sync sibling" (store.sync c)
  check "equal-work sibling is a stale sibling, tip kept" (sib.staleSiblings ≥ 1 && (← store.tipHash) == oldTip)
    s!"staleSiblings {sib.staleSiblings}"
  n.mine 1 (← n.wallet #["getnewaddress"])
  let heavier ← runNet "sync heavier" (store.sync c)
  check "heavier sibling branch replaces the tip" (heavier.minForkHeight == some (tipAfter - 1).toUInt32 &&
    displayHex (← store.tipHash) == (← n.cli #["getbestblockhash"])) s!"fork {heavier.minForkHeight}"
  -- 6. The mempool window, on a relaying connection.
  let relayPool ← PeerPool.new regtest (peerCount := 1) (manualPeers := #[n.endpoint]) (relayPreference := true)
    (seedResolver := some noSeeds)
  relayPool.start
  discard <| waitUntil 10_000 (do return (← relayPool.connectedPeers).size == 1)
  let seenAddr ← n.wallet #["getnewaddress"]
  let seenSpk ← scriptOf n seenAddr
  let window ← MempoolWindowIO.new relayPool #[seenSpk]
  let wevents ← collect (← window.events)
  window.start 600
  let seenTxid ← n.wallet #["sendtoaddress", seenAddr, "0.5"]
  let gotIt ← waitUntil 45_000 (do
    return (← wevents.get).any fun | .paymentSeen t a _ => displayHex t == seenTxid && a == 50_000_000 | _ => false)
  check "mempool window sees the payment" gotIt
  -- 7. Broadcast a raw transaction the node has not seen.
  let dest ← n.wallet #["getnewaddress"]
  let rawUnfunded ← n.wallet #["createrawtransaction", "[]", s!"\{\"{dest}\":0.1}"]
  let funded ← Json.parse (← n.wallet #["fundrawtransaction", rawUnfunded]) |> IO.ofExcept
  let signed ← Json.parse (← n.wallet #["signrawtransactionwithwallet", jsonStr funded "hex"]) |> IO.ofExcept
  let raw := ofHex! (jsonStr signed "hex")
  let broadcastPath : System.FilePath := s!"{dir}/broadcast.json"
  let b ← runNet "broadcaster" (TxBroadcaster.new pool (some broadcastPath))
  let bevents ← collect (← b.events)
  let expectedTxid := ((Transaction.decode raw).toOption.map (·.txid)).getD .empty
  window.watchEcho expectedTxid
  let txid ← runNet "broadcast" (b.broadcast raw (some 20.0))
  let inMempool ← waitUntil 20_000 (do
    let mp ← n.json #["getrawmempool"]
    return match mp with | .arr xs => xs.any (· == Json.str (displayHex txid)) | _ => false)
  check "broadcast: the node accepted the transaction" inMempool (displayHex txid)
  check "broadcast: announced, requested, served" ((← bevents.get).any (fun | .served t _ => t == txid | _ => false) &&
    (← b.wasServed txid))
  let echoed ← waitUntil 45_000 (do
    return (← wevents.get).any fun | .txidEchoed t _ => t == txid | _ => false)
  check "mempool window: the broadcast echoes back from the network" echoed
  window.stop
  check "mempool window closes" !(← window.isRunning)
  relayPool.stop
  b.shutdown
  let b2 ← runNet "broadcaster reload" (TxBroadcaster.new pool (some broadcastPath))
  check "broadcast.json round trip" (b2.persistenceState == .loaded 1 && (← b2.pendingTxids) == #[txid] &&
    (← b2.rawTransaction txid) == some raw && (← b2.wasServed txid))
  -- 7b. A relay-only session over the pending payment (#226): the pool keeps one seat, refuses header and
  -- filter sync, comes back with start(); the drain then ends the session and leaves the resumed pool alone.
  let b2events ← collect (← b2.events)
  check "relay-only: the pool is running with its seat" ((← pool.isRunning) && (← pool.connectedPeers).size == 1)
  check "relay-only: a session opens over a pending payment" (← runNet "enterRelayOnly" (b2.enterRelayOnly 1))
  check "relay-only: the pool is narrowed to one seat" ((← pool.mode) == .relayOnly && (← pool.connectedPeers).size == 1 &&
    (← pool.connectionStatus).target == 1)
  check "relay-only: header sync is refused"
    (match ← (pool.syncHeaders store).toBaseIO with | .error (.pool .relayOnly) => true | _ => false)
  check "relay-only: filter sync is refused"
    (match ← (fs.sync #[spk] (onMatch := fun _ => pure ())).toBaseIO with | .error (.filters .relayOnly) => true | _ => false)
  pool.start
  check "relay-only: start() resumes full service" ((← pool.mode) == .full && (← pool.isRunning))
  n.mine 1 mineAddr
  let confirmedAt ← n.height
  runNet "markConfirmed" (b2.markConfirmed txid confirmedAt.toUInt32)
  let drained ← waitUntil 5_000 (do
    return (← b2events.get).any fun | .relaySessionEnded .drained => true | _ => false)
  check "relay-only: the drain ends the session" (drained && !(← b2.isRelayOnly))
  check "relay-only: and leaves a pool its caller resumed running" ((← pool.isRunning) && (← pool.mode) == .full)
  check "relay-only: nothing pending, no session, and the pool goes quiet"
    (!(← runNet "enterRelayOnly again" (b2.enterRelayOnly 1)) && !(← pool.isRunning))
  pool.start
  discard <| waitUntil 20_000 (do return (← pool.connectedPeers).size == 1)
  b2.shutdown
  let b3 ← runNet "broadcaster reload 2" (TxBroadcaster.new pool (some broadcastPath))
  check "confirmed tombstone persists and is silent" ((← b3.pendingTxids).isEmpty && (← b3.rawTransaction txid).isNone &&
    b3.persistenceState == .loaded 1)
  reorgUnderSendChecks n pool store b3 txid raw confirmedAt dest broadcastPath mineAddr otherAddr
  -- 7c. A payment broadcast while no peer is seated reaches the node once one is, not on the 60 s retry.
  pool.stop
  let b4 ← runNet "broadcaster, no peers" (TxBroadcaster.new pool (some broadcastPath))
  let rawUnfunded4 ← n.wallet #["createrawtransaction", "[]", s!"\{\"{dest}\":0.1}"]
  let funded4 ← Json.parse (← n.wallet #["fundrawtransaction", rawUnfunded4]) |> IO.ofExcept
  let signed4 ← Json.parse (← n.wallet #["signrawtransactionwithwallet", jsonStr funded4 "hex"]) |> IO.ofExcept
  let txid4 ← runNet "broadcast, no peers" (b4.broadcast (ofHex! (jsonStr signed4 "hex")) (some 20.0))
  pool.start
  let relayed ← waitUntil 20_000 (do
    let mp ← n.json #["getrawmempool"]
    return match mp with | .arr xs => xs.any (· == Json.str (displayHex txid4)) | _ => false)
  check "broadcast with no peer seated: relayed as soon as one is" relayed (displayHex txid4)
  b4.shutdown
  -- 8. A fresh Lean scan from genesis.
  n.waitFilterIndex
  let freshStore ← runNet "fresh headers" (HeaderStore.open regtest (some s!"{dir}/fresh-headers.bin"))
  let freshFilters ← runNet "fresh filters" (FilterSyncIO.new pool freshStore 0 (some s!"{dir}/fresh-filters.json"))
  let freshMatches ← IO.mkRef (#[] : Array Nat)
  runNet "fresh filter sync" (freshFilters.sync #[spk] (onMatch := fun m => freshMatches.modify (·.push m.height.toNat)))
  let leanMatches := (← freshMatches.get).qsort (· < ·)
  let leanTip ← freshStore.height
  -- The broadcast transaction may spend the watched coin, so its block can match too.
  check "fresh scan from genesis: tip and match" (leanTip.toNat == (← n.height) && leanMatches.contains fundHeight) s!"{leanMatches}"
def main (args : List String) : IO UInt32 := runMain "io-test" (progress := true) do
  let tmp ← IO.FS.createTempDir
  let dir := tmp.toString
  say s!"io-test: work dir {dir}"
  try
    if args.contains "--offline" then
      offlineChecks dir
      fakeChecks dir
      routedHTTPChecks dir
    else
      withNode dir fun n => do
        offlineChecks dir
        fakeChecks dir
        routedHTTPChecks dir
        nodeChecks dir n
        gatewayChecks n
  finally
    try IO.FS.removeDirAll tmp catch _ => pure ()
