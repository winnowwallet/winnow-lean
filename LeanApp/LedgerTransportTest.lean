import Lean.Data.Json
import Winnow.Ledger
import WinnowApp.Real.LedgerTransport
import TestKit.Check
import TestKit.Fixtures

/-! `ledger-transport-test`: the app's Ledger transport (`WinnowApp.Real.LedgerTransport`) against a
fake Bluetooth peripheral that speaks the shell's `ble.*` capabilities. The peripheral is the Lean
Ledger simulator behind real framing: it answers the frame-size request, reassembles the 0x05 frames
it is written, hands each APDU to the simulator and notifies the framed reply. The transport must give
the same answers as the simulator called directly, at a small frame size (many frames per APDU) and a
real one, and report Swift's messages for each failure. -/

open Lean Winnow Winnow.Keys Winnow.Ledger WinnowApp.Real TestKit

/-- What the fake peripheral does differently, to exercise each failure. -/
inductive Fault where
  | none | poweredOff | refused | missingCharacteristic | silentAfterSubscribe
  deriving BEq

structure Peripheral where
  notifications : Array ByteArray := #[]
  device : BluetoothFraming.Reassembler := {}
  closed : Nat := 0
  apdus : Nat := 0

def fakeAsk (state : IO.Ref Peripheral) (sim : IO.Ref Simulator) (frameSize : Nat) (fault : Fault) : Ask :=
  fun name args => do
    let service := Bluetooth.serviceIdentifiers[0]!
    let notify := Bluetooth.notifyCharacteristic service
    let write := Bluetooth.writeCharacteristic service
    let answer : Json ← match name with
      | "ble.state" => pure (Json.mkObj [("state", .str (if fault == .poweredOff then "poweredOff" else "poweredOn"))])
      | "ble.connect" =>
        if fault == .refused then pure (Json.mkObj [("ok", .bool false), ("error", .str "refused")])
        else
          let chars := if fault == .missingCharacteristic then #[notify] else #[notify, write]
          pure (Json.mkObj [("ok", .bool true), ("id", .str "p1"), ("service", .str service),
            ("characteristics", toJson chars)])
      | "ble.subscribe" => pure (Json.mkObj [("ok", .bool true)])
      | "ble.write" =>
        let bytes := (ofHex? ((args.getObjValAs? String "hex").toOption.getD "")).getD .empty
        if fault == .silentAfterSubscribe then pure (Json.mkObj [("ok", .bool true)])
        else if bytes == BluetoothFraming.mtuRequest then
          let reply := ByteArray.mk #[0x08, 0, 0, 0, 0, frameSize.toUInt8]
          state.modify fun p => { p with notifications := p.notifications.push reply }
          pure (Json.mkObj [("ok", .bool true)])
        else
          let p ← state.get
          match p.device.receive bytes with
          | .error _ => pure (Json.mkObj [("ok", .bool false), ("error", .str "bad-hex")])
          | .ok (device, none) =>
            state.set { p with device }
            pure (Json.mkObj [("ok", .bool true)])
          | .ok (device, some apdu) =>
            let reply ← Simulator.transport sim apdu
            match BluetoothFraming.frames reply frameSize with
            | .ok frames => state.set { p with device, notifications := p.notifications ++ frames, apdus := p.apdus + 1 }
            | .error _ => state.set { p with device }
            pure (Json.mkObj [("ok", .bool true)])
      | "ble.read" =>
        let p ← state.get
        if h : 0 < p.notifications.size then
          state.set { p with notifications := p.notifications.extract 1 p.notifications.size }
          pure (Json.mkObj [("hex", .str (hex p.notifications[0]))])
        else pure (Json.mkObj [("error", .str "timeout")])
      | "ble.close" =>
        state.modify fun p => { p with closed := p.closed + 1 }
        pure (Json.mkObj [("ok", .bool true)])
      | _ => pure (Json.mkObj [("error", .str s!"unknown capability {name}")])
    pure (Task.pure answer)

def main : IO UInt32 := runMain "ledger-transport-test" do
  let device ← master 0xB2
  -- the same answers over Bluetooth as from the simulator directly, at two frame sizes
  let direct ← (Program.runIO (Simulator.transport (← IO.mkRef (Simulator.new device)))
    (Multisig.signerExpression .signet)).run
  let directFp ← (Program.runIO (Simulator.transport (← IO.mkRef (Simulator.new device))) Client.masterFingerprint).run
  for size in [23, 153] do
    let state ← IO.mkRef ({} : Peripheral)
    let sim ← IO.mkRef (Simulator.new device)
    let ask := fakeAsk state sim size .none
    let r ← withLedger (openLedger ask) (Multisig.signerExpression .signet)
    check s!"signer expression over Bluetooth, frame size {size}" (match r, direct with
      | .ok a, .ok b => a == b | _, _ => false)
    let fp ← withLedger (openLedger ask) Client.masterFingerprint
    check s!"fingerprint over Bluetooth, frame size {size}" (match fp, directFp with
      | .ok a, .ok b => a == b && a == device.fingerprint | _, _ => false)
    let p ← state.get
    check s!"closed after each operation, frame size {size}" (p.closed == 2)
    check s!"every APDU answered, frame size {size}" (p.apdus > 0 && p.notifications.isEmpty)
  -- failures carry Swift's messages
  let expectFailure (fault : Fault) (message : String) : IO Unit := do
    let state ← IO.mkRef ({} : Peripheral)
    let sim ← IO.mkRef (Simulator.new device)
    let r ← (try
        let _ ← withLedger (openLedger (fakeAsk state sim 153 fault)) Client.masterFingerprint
        pure none
      catch e => pure (some (toString e)))
    check s!"failure {message}" (match r with
      | some text => (text.splitOn message).length > 1 | none => false)
  expectFailure .poweredOff "Bluetooth is off"
  expectFailure .refused "the Ledger refused the connection"
  expectFailure .missingCharacteristic "the Ledger service is missing its characteristics"
  expectFailure .silentAfterSubscribe "the Ledger did not answer in time"
  -- a failed open closes the connection it made
  let state ← IO.mkRef ({} : Peripheral)
  let sim ← IO.mkRef (Simulator.new device)
  let _ ← (try (some <$> withLedger (openLedger (fakeAsk state sim 153 .silentAfterSubscribe)) Client.masterFingerprint)
    catch _ => pure none)
  check "a failed open closes the connection" ((← state.get).closed == 1)
  -- the nearby scan: the Ledger services for 4 s, each advertisement as the card reads it; nothing on a refusal
  let asked ← IO.mkRef (none : Option Json)
  let scanAsk (answer : Json) : Ask := fun name args => do
    if name == "ble.scan" then asked.set (some args)
    pure (Task.pure answer)
  let seen ← scanLedgers (scanAsk (Json.mkObj [("ok", .bool true), ("devices", Json.arr #[
    Json.mkObj [("id", .str "a1"), ("name", .str "Nano X 1A2B"), ("rssi", toJson (-61 : Int))],
    Json.mkObj [("id", .str "b2"), ("name", Json.null), ("rssi", Json.null)]])]))
  let args := (← asked.get).getD Json.null
  check "scan: asks for the Ledger services" ((args.getObjValAs? (Array String) "services").toOption ==
    some Bluetooth.serviceIdentifiers)
  check "scan: for 4 s" ((args.getObjValAs? Nat "seconds").toOption == some 4)
  check "scan: each Ledger seen, a nameless one as Nano" (seen.map (fun l => (l.id, l.name, l.rssi)) ==
    [("a1", "Nano X 1A2B", some (-61)), ("b2", "Nano", none)])
  check "scan: Bluetooth off sees nothing" ((← scanLedgers (scanAsk (Json.mkObj [("ok", .bool false), ("error", .str "poweredOff")]))).isEmpty)
  -- bleFailure covers all error codes and Bluetooth readiness states
  check "bleFailure error codes"
    (bleFailure "timeout" == "the Ledger did not answer in time" &&
     bleFailure "refused" == "the Ledger refused the connection" &&
     bleFailure "disconnected" == "the Ledger disconnected" &&
     bleFailure "no-service" == "the device offers no Ledger service" &&
     bleFailure "busy" == "another Ledger request is still running" &&
     bleFailure "poweredOff" == "Bluetooth is off. Turn it on in Control Center" &&
     bleFailure "unauthorized" == "Bluetooth access is off for Winnow. Turn it on in Settings" &&
     bleFailure "unsupported" == "this device has no Bluetooth Low Energy" &&
     bleFailure "unknown-code" == "a write to the Ledger failed")
  -- askBluetooth triggers ble.state cleanly
  let btAsked ← IO.mkRef false
  askBluetooth fun name _ => do
    if name == "ble.state" then btAsked.set true
    pure (Task.pure (Json.mkObj [("state", .str "poweredOn")]))
  check "askBluetooth queries ble.state" (← btAsked.get)
  -- scanLedgers also handles ok=true with non-array or empty devices, and error responses
  check "scan: ok without devices returns empty"
    ((← scanLedgers (scanAsk (Json.mkObj [("ok", .bool true)]))).isEmpty)
  -- readFrameSize skips spurious non-MTU notifications before a valid MTU reply, and times out after >8 spurious frames
  let service := Bluetooth.serviceIdentifiers[0]!
  let notify := Bluetooth.notifyCharacteristic service
  let write := Bluetooth.writeCharacteristic service
  let spuriousState ← IO.mkRef (0 : Nat)
  let spuriousAsk (maxSpurious : Nat) : Ask := fun name _ => do
    let answer : Json ← match name with
      | "ble.state" => pure (Json.mkObj [("state", .str "poweredOn")])
      | "ble.connect" => pure (Json.mkObj [("ok", .bool true), ("id", .str "p1"), ("service", .str service),
          ("characteristics", toJson #[notify, write])])
      | "ble.subscribe" | "ble.write" | "ble.close" => pure (Json.mkObj [("ok", .bool true)])
      | "ble.read" =>
        let k ← spuriousState.modifyGet fun n => (n, n + 1)
        if k < maxSpurious then
          pure (Json.mkObj [("hex", .str (hex (ByteArray.mk #[0x01, 0x02])))])
        else
          pure (Json.mkObj [("hex", .str (hex (ByteArray.mk #[0x08, 0, 0, 0, 0, 64])))])
      | _ => pure (Json.mkObj [("ok", .bool true)])
    pure (Task.pure answer)
  let sessOk ← (do
    let s ← openLedger (spuriousAsk 2)
    s.close
    pure true).toBaseIO
  check "openLedger: readFrameSize skips 2 non-MTU notifications then succeeds" (sessOk matches .ok true)
  spuriousState.set 0
  let sessTimeout ← (do
    let _ ← openLedger (spuriousAsk 20)
    pure ()).toBaseIO
  check "openLedger: >8 non-MTU notifications time out" (sessTimeout matches .error _)
  -- unauthorized state fails immediately without polling
  let unauthAsk : Ask := fun _ _ => pure (Task.pure (Json.mkObj [("state", .str "unauthorized")]))
  let unauthRes ← (do let _ ← openLedger unauthAsk; pure ()).toBaseIO
  check "openLedger: unauthorized state fails" (unauthRes matches .error _)
  -- collectReply shares a single whole-reply deadline across continuation frames and passes shrinking timeouts
  let clk ← IO.mkRef (0 : Nat)
  let timeoutsSeen ← IO.mkRef (#[] : Array Nat)
  let frameIdx ← IO.mkRef (0 : Nat)
  let slowAsk : Ask := fun name args => do
    if name == "ble.read" then
      let t := (args.getObjValAs? Nat "timeout").toOption.getD 0
      timeoutsSeen.modify (·.push t)
      let i ← frameIdx.modifyGet fun n => (n, n + 1)
      clk.modify (· + 250_000)
      let frame :=
        if i == 0 then ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x10, 0xAA]
        else ByteArray.mk #[0x05, (i >>> 8).toUInt8, (i &&& 0xFF).toUInt8, 0xBB]
      pure (Task.pure (Json.mkObj [("hex", .str (hex frame))]))
    else
      pure (Task.pure (Json.mkObj [("ok", .bool true)]))
  let slowRes ← (collectReply slowAsk "p1" notify {} 600_000 clk.get).toBaseIO
  let seenT ← timeoutsSeen.get
  check "collectReply: whole-reply deadline stops slow multi-frame trickle with shrinking per-read timeouts"
    ((match slowRes with | .error e => (toString e |>.splitOn "did not answer in time").length > 1 | .ok _ => false)
      && seenT == #[600, 350, 100])
