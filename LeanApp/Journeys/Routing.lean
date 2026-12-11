import LeanNative.Journey
import LeanNative.Journey.English
import Journeys.Screens

/-! # Journeys over the overlay networks

The fixture's SOCKS5 gateway (scripts/socks-gateway, started by scripts/ui-fixture) stands in for the Tor gateway
a person runs: a CONNECT to any .onion name reaches the regtest node, and anything else is refused. So the app can
be put on Tor alone, as a person puts it, and a payment found through the gateway. -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- The node as a Tor hidden service, for the gateway (any name ending in .onion reaches it): a v3 onion name, 56
base32 characters, as Winnow dials only a canonical one. -/
def onionPeer (h : Host) : String :=
  s!"{String.ofList ((List.replicate 4 "winnowregtestnode".toList).flatten.take 56)}.onion:{h.p2p}"

/-- Whether the gateway was asked for `peer` and gave it. -/
def gatewayGave (h : Host) (peer : String) : IO Bool := do
  let text ← try IO.FS.readFile h.socksLog catch _ => pure ""
  return (text.splitOn "\n").contains s!"{peer} ok"

/-- Settings → Peers and routing: the wallet's peer is the node's onion name in place of the local address,
routing is Manual with Tor alone through the gateway, and a payment from the node is then found through it. The
gateway saw the app ask for the name, the peers page shows a Tor peer, and clearnet is never used. -/
def torOnly : Journey :=
  journey "Tor-only manual peer routing through a SOCKS gateway"
    "A person replaces the local clearnet peer with an onion address, switches Gateway routing to Manual with Tor peers alone through the fixture's SOCKS gateway, and receives a payment strictly over Tor."
    (slug := "torOnly")
  where
    let r ← Run.new "toronly"
    let h := r.host
    expect (h.socksGateway != 0) "the fixture has no SOCKS gateway (scripts/ui-fixture start)"
    r.launch "toronly"
    createWallet

    step "Fund the wallet to '5,000,000 sats' over the initial local peer" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding

    step "Switch 'Gateway routing' to 'Manual' with 'Tor peers' enabled and connect to the onion peer" do
      openSettings
      scrolled networkPeersButton
      click "Peers and routing"
      scrolled (.button "Remove")
      click "Remove"
      scrolled manualPeerField
      enter (onionPeer h) into "host:port"
      click "Add"
      scrolled gatewayRoutingMode
      choose "Manual" from "Gateway routing"
      turnOn "Tor peers"
      turnOff "Clearnet peers"
      enter s!"127.0.0.1:{h.socksGateway}" into "Tor SOCKS gateway — host:port"
      scrolled applyPeerRouting
      click "Apply routing"
      checkpoint "70-tor-routing" "Peers and routing shows 'Manual' routing with 'Tor peers' enabled"
      waitUntil 60 "the gateway was never asked for the node's onion name" (every := 0.5) do gatewayGave h (onionPeer h)
      -- the page's list is what the last Refresh read
      waitUntil 60 "the peers page shows no Tor peer" (every := 1) do
        scrolled (.button "Refresh")
        tap (.button "Refresh")
        if !(← exists? peerNetwork) then return false
        return (← text peerNetwork).startsWith "Tor"
      seePrefix (Find.id peerNetwork) "Tor" (within := 5)
      see (Find.id peerEndpoint) is (onionPeer h)

    step "Receive a payment through Tor to reach '5,500,000 sats' with zero clearnet traffic" do
      backToWalletList
      let address ← Receive.address
      Receive.close
      let tx ← h.fund address recoveryPayment
      waitForBalance (funding + recoveryPayment)
      waitFor (historyPayment tx) 30
      checkpoint "71-tor-funded" "Home displays the '5,500,000 sats' balance funded through Tor"
      let refused := ((← IO.FS.readFile h.socksLog).splitOn "\n").filter (·.endsWith "refused")
      expect refused.isEmpty s!"the app asked the gateway for clearnet: {refused}"

/-- What the fixture's proxy in front of the node does: `pass`, `drop` or `stall` (scripts/peer-proxy). -/
def Host.peerMode (h : Host) (mode : String) : IO Unit := do
  let tmp := h.peerProxyControl ++ ".tmp"
  IO.FS.writeFile tmp (Json.mkObj [("mode", Json.str mode)]).compress
  IO.FS.rename tmp h.peerProxyControl

/-- The wallet's one peer is the fixture's proxy in front of the node. It drops every connection, as a peer that
went away does: Home says so, and when it serves again the wallet reconnects by itself and finds a payment. It
then stalls, keeping the connection open and answering nothing, as a peer that stopped answering does: the wallet
gives it up and says so, and once it answers again finds the next payment. -/
def peerFailures : Journey :=
  journey "Home warns when the peer drops or stalls and recovers automatically"
    "Connected through the fixture's peer proxy, Home surfaces a network warning whenever the peer drops connections or stalls silently, then automatically reconnects and discovers new payments once the proxy resumes."
    (slug := "peerFailures")
  where
    let r ← Run.new "peerfail"
    let h := r.host
    expect (h.peerProxy != 0) "the fixture has no peer proxy (scripts/ui-fixture start)"
    h.peerMode "pass"
    r.launch "peerfail" [("WINNOW_E2E_PEER", s!"127.0.0.1:{h.peerProxy}")]
    createWallet
    let address ← stepResult "Sync through the peer proxy and reach '5,000,000 sats'" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding
      pure address
    try
      step "Peer drops connections and Home displays 'homeNetworkWarning'" do
        h.peerMode "drop"
        isEnabled (Find.id homeNetworkWarning) (within := 120)
        checkpoint "90-peer-dropped" "Home displays balance '5,000,000 sats' alongside the network warning"

      step "Peer serves again and Home reaches '8,000,000 sats' with the warning cleared" do
        h.peerMode "pass"
        discard <| h.fund address smallCoin
        waitForBalance (funding + smallCoin) (within := 120)
        seeNo (Find.id homeNetworkWarning) (within := 60)

      step "Peer stalls on an open connection and Home displays 'homeNetworkWarning'" do
        h.peerMode "stall"
        h.mine 1
        isEnabled (Find.id homeNetworkWarning) (within := 240)
        checkpoint "91-peer-stalled" "Home displays balance '8,000,000 sats' alongside the stalled-peer warning"

      step "Peer answers again and Home discovers the payment to reach '8,500,000 sats'" do
        h.peerMode "pass"
        discard <| h.fund address recoveryPayment
        waitForBalance (funding + smallCoin + recoveryPayment) (within := 180)
    finally
      h.peerMode "pass"

end WinnowJourneys
