import WinnowZcash
import TestKit.Fuzz

/-! # zcash-fuzz: deterministic mutation fuzzer for Zcash protobuf, gRPC, and CompactTxStreamer

Uses `TestKit.Fuzz` (`LEAN_ABORT_ON_PANIC=1`, stall watchdog, deterministic SplitMix64 generator,
and `--iterations N` / `--seed` / `--target` CLI flags). Run from `Zcash/`:

    .lake/build/bin/zcash-fuzz --iterations 5000
-/

open Winnow Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.Net.Protobuf Winnow.Zcash.Net.Grpc
open TestKit.Fuzz

private def bytesOf (n : Nat) (seed : Nat) : ByteArray :=
  ByteArray.mk ((Array.range n).map fun i => (seed * 37 + i * 11).toUInt8)

private def roundTripTarget {α : Type} [BEq α] (name : String)
    (decode : ByteArray → Except ProtoError α) (encode : α → ByteArray)
    (seeds : Array ByteArray) (tokens : Array ByteArray := #[]) : Target where
  name
  seeds
  tokens
  check _ input := do
    match decode input with
    | .error _ => return false
    | .ok parsed =>
      let reencoded := encode parsed
      match decode reencoded with
      | .error e =>
        require false s!"{name} failed re-decode after encode: {e.description}"
        return true
      | .ok again =>
        require (again == parsed) s!"{name} round-trip mismatch after re-decode"
        return true

private def sampleBlockBytes : ByteArray :=
  ({
    protoVersion := 4
    height := 3_600_000
    hash := bytesOf 32 1
    prevHash := bytesOf 32 2
    time := 1_765_000_000
    header := bytesOf 140 3
    vtx := #[{
      index := 0
      hash := bytesOf 32 4
      fee := 10_000
      spends := #[{ nf := bytesOf 32 5 }]
      outputs := #[{ cmu := bytesOf 32 6, epk := bytesOf 32 7, ciphertext := bytesOf 52 8 }]
      actions := #[{ nullifier := bytesOf 32 9, cmx := bytesOf 32 10, ephemeralKey := bytesOf 32 11, ciphertext := bytesOf 52 12 }]
      ironwoodActions := #[{ nullifier := bytesOf 32 13, cmx := bytesOf 32 14, ephemeralKey := bytesOf 32 15, ciphertext := bytesOf 52 16 }]
      issuances := #[{
        assetDescHash := bytesOf 32 17, finalize := true, ik := bytesOf 33 18, issuedAmount := 500
        notes := #[{ recipient := bytesOf 43 19, value := 500, rho := bytesOf 32 20, rseed := bytesOf 32 21 }]
      }]
    }]
  } : CompactBlock).encode

private def sampleLightdInfoBytes : ByteArray :=
  ({
    version := "0.11.0", vendor := "Zaino", taddrSupport := true, chainName := "main",
    saplingActivationHeight := 419_200, consensusBranchId := "77190ad9", blockHeight := 3_661_775
  } : LightdInfo).encode

private def sampleTreeStateBytes : ByteArray :=
  ({
    network := "main", height := 3_600_000, hash := "000000abcdef", time := 1_765_000_000,
    saplingTree := "01", orchardTree := "02", ironwoodTree := "03"
  } : TreeState).encode

private def sampleSendResponseBytes : ByteArray :=
  ({ errorCode := -25, errorMessage := "bad-txns-in-belowout" } : SendResponse).encode

private def sampleSubtreeRootBytes : ByteArray :=
  ({ rootHash := bytesOf 32 1, completingBlockHash := bytesOf 32 2, completingBlockHeight := 3_500_000 } : SubtreeRoot).encode

private def sampleUtxosBytes : ByteArray :=
  ({ addressUtxos := #[{ address := "t1A", txid := bytesOf 32 3, index := 0, script := bytesOf 25 0x76, valueZat := 1000, height := 3_500_000 }] } : GetAddressUtxosReplyList).encode

private def protoTokens : Array ByteArray := #[
  ByteArray.mk #[0x08, 0x01],
  ByteArray.mk #[0x12, 0x00],
  ByteArray.mk #[0x4a, 0x00],
  ByteArray.mk #[0x52, 0x00],
  ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01],
  ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]
]

private def varintTarget : Target where
  name := "protobuf-varint"
  seeds := #[
    appendVarint .empty 0,
    appendVarint .empty 128,
    appendVarint .empty 0xFFFFFFFFFFFFFFFF
  ]
  tokens := protoTokens
  check _ input := do
    match Cursor.ofBytes input >>= Cursor.readVarint with
    | .error _ => return false
    | .ok (v, rest) =>
      let consumed := input.size - rest.remaining
      require (1 ≤ consumed && consumed ≤ 10) s!"varint consumed {consumed} bytes"
      let reencoded := appendVarint .empty v
      match Cursor.ofBytes reencoded >>= Cursor.readVarint with
      | .ok (v2, rest2) =>
        require (v2 == v && rest2.atEnd) "varint re-decode mismatch"
        return true
      | .error e =>
        require false s!"varint re-decode failed: {e.description}"
        return true

private def grpcTarget : Target where
  name := "grpc-frames"
  seeds := #[
    Grpc.emptyRequestFrame,
    (Grpc.encodeFrame sampleLightdInfoBytes).toOption.getD .empty,
    (Grpc.encodeFrames #[sampleTreeStateBytes, sampleSendResponseBytes]).toOption.getD .empty
  ]
  tokens := #[ByteArray.mk #[0, 0, 0, 0, 0], ByteArray.mk #[1, 0, 0, 0, 0], ByteArray.mk #[0, 0xff, 0xff, 0xff, 0xff]]
  check _ input := do
    match Grpc.decodeFrames input with
    | .error _ => return false
    | .ok frames =>
      match Grpc.encodeFrames frames with
      | .error e =>
        require false s!"grpc encodeFrames failed: {e.description}"
        return true
      | .ok reencoded =>
        require (reencoded == input) "grpc frames round-trip mismatch"
        return true

def targets : Array Target := #[
  varintTarget,
  grpcTarget,
  roundTripTarget "compact-block" CompactBlock.decode CompactBlock.encode #[sampleBlockBytes] protoTokens,
  roundTripTarget "lightd-info" LightdInfo.decode LightdInfo.encode #[sampleLightdInfoBytes] protoTokens,
  roundTripTarget "tree-state" TreeState.decode TreeState.encode #[sampleTreeStateBytes] protoTokens,
  roundTripTarget "send-response" SendResponse.decode SendResponse.encode #[sampleSendResponseBytes] protoTokens,
  roundTripTarget "subtree-root" SubtreeRoot.decode SubtreeRoot.encode #[sampleSubtreeRootBytes] protoTokens,
  roundTripTarget "utxo-list" GetAddressUtxosReplyList.decode GetAddressUtxosReplyList.encode #[sampleUtxosBytes] protoTokens
]

def main (args : List String) : IO UInt32 :=
  TestKit.Fuzz.main targets "Vectors/fuzz" args
