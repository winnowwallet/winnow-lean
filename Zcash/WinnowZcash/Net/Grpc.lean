import Winnow.Bytes

/-! # gRPC over HTTP/2 length-prefixed framing

Each gRPC message frame on the wire is:
* 1 byte `compressedFlag` (`0` = uncompressed; any non-zero flag is rejected);
* 4-byte big-endian unsigned payload length;
* `length` bytes of protobuf payload.

Supports both unary replies (requiring exactly one frame) and server-streaming replies (zero or more
consecutive frames covering the entire HTTP response body with no trailing partial frame). -/

namespace Winnow.Zcash.Net.Grpc

def defaultMaxFrameBytes : Nat := 16 * 1024 * 1024
def defaultMaxFrames : Nat := 100_000

inductive GrpcError where
  | compressedFrame (flag : UInt8)
  | truncatedHeader
  | truncatedPayload (expected available : Nat)
  | frameTooLarge (size limit : Nat)
  | tooManyFrames (limit : Nat)
  | emptyResponse
  | unexpectedMultipleFrames (count : Nat)
  deriving BEq, Repr, Inhabited

namespace GrpcError

def description : GrpcError → String
  | .compressedFrame f => s!"compressed gRPC frames are unsupported (flag {f})"
  | .truncatedHeader => "truncated 5-byte gRPC frame header"
  | .truncatedPayload exp avail => s!"truncated gRPC payload (expected {exp} bytes, got {avail})"
  | .frameTooLarge s l => s!"gRPC frame of {s} bytes exceeds {l}-byte limit"
  | .tooManyFrames l => s!"gRPC stream exceeded {l}-frame limit"
  | .emptyResponse => "gRPC unary response contained no message frame"
  | .unexpectedMultipleFrames n => s!"expected 1 unary gRPC frame, got {n}"

end GrpcError

def emptyRequestFrame : ByteArray := ⟨#[0, 0, 0, 0, 0]⟩

def encodeFrame (payload : ByteArray) (maxFrameBytes : Nat := defaultMaxFrameBytes) : Except GrpcError ByteArray :=
  if payload.size > maxFrameBytes || payload.size > 0xFFFFFFFF then
    .error (.frameTooLarge payload.size maxFrameBytes)
  else
    .ok (ByteArray.mk #[0] ++ Winnow.u32BE payload.size.toUInt32 ++ payload)

def encodeFrames (payloads : Array ByteArray) (maxFrameBytes : Nat := defaultMaxFrameBytes) : Except GrpcError ByteArray := do
  let mut out := ByteArray.empty
  for p in payloads do
    out := out ++ (← encodeFrame p maxFrameBytes)
  return out

private def readU32BEAt (b : ByteArray) (pos : Nat) (h : pos + 4 ≤ b.size) : Nat :=
  let b0 := (b[pos]'(by omega)).toNat
  let b1 := (b[pos + 1]'(by omega)).toNat
  let b2 := (b[pos + 2]'(by omega)).toNat
  let b3 := (b[pos + 3]'(by omega)).toNat
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

/-- Decodes zero or more gRPC frames consuming the entire `body`. Rejects `flag != 0`, truncated headers
or payloads, oversized frames, and frame counts above `maxFrames`. -/
def decodeFrames (body : ByteArray) (maxFrameBytes : Nat := defaultMaxFrameBytes)
    (maxFrames : Nat := defaultMaxFrames) : Except GrpcError (Array ByteArray) :=
  let rec loop (pos : Nat) (frames : Array ByteArray) (fuel : Nat) : Except GrpcError (Array ByteArray) := do
    if pos == body.size then
      .ok frames
    else match fuel with
      | 0 => .error (.tooManyFrames maxFrames)
      | fuel + 1 =>
        if hHdr : pos + 5 ≤ body.size then
          let flag := body[pos]'(by omega)
          if flag != 0 then
            .error (.compressedFrame flag)
          else
            let len := readU32BEAt body (pos + 1) (by omega)
            if len > maxFrameBytes then
              .error (.frameTooLarge len maxFrameBytes)
            else
              let avail := body.size - (pos + 5)
              if len > avail then
                .error (.truncatedPayload len avail)
              else if frames.size ≥ maxFrames then
                .error (.tooManyFrames maxFrames)
              else
                let endPos := pos + 5 + len
                let payload := body.extract (pos + 5) endPos
                loop endPos (frames.push payload) fuel
        else
          .error .truncatedHeader
  loop 0 #[] (body.size + 1)

/-- Decodes a unary gRPC HTTP response body, requiring exactly one uncompressed frame. -/
def decodeUnary (body : ByteArray) (maxFrameBytes : Nat := defaultMaxFrameBytes) : Except GrpcError ByteArray := do
  let frames ← decodeFrames body maxFrameBytes 2
  if h : frames.size == 1 then
    return frames[0]'(by simp_all)
  else if frames.isEmpty then
    .error .emptyResponse
  else
    .error (.unexpectedMultipleFrames frames.size)

end Winnow.Zcash.Net.Grpc
