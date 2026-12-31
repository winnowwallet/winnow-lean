/-! # UTF8: Swift's lossy UTF-8 decoding

`String(decoding: bytes, as: UTF8.self)` in one place, with no imports, so that the wire reader (Tx) and
the key and records files (Keys, the app) share it without pulling in Keys/Unicode's tables.

Exercised by `crypto-test`'s `utf8` section against Swift's own output (`Vectors/swift-utf8-decoding.json`,
written by `scripts/swift-utf8-vectors`), and through its callers: `records-test` (sealed records),
`io-test` (version messages' user agents) and the keys oracle's `walletSecret.parse`. -/

namespace Winnow.Text

/-- Zero-copy lossy UTF-8 decoder over a `ByteSpan` view of `b`, with scalar `USize` / `UInt32` cursors. -/
def decodeUTF8LossySpan (b : @& ByteArray) (s : @& ByteSpan) : String := Id.run do
  let n : USize := s.len
  let mut out := ""
  let mut i : USize := 0
  while i < n do
    let b0 := s.getU8 b i
    if b0 < 0x80 then
      out := out.push (Char.ofNat b0.toNat)
      i := i + 1
    else
      -- Sequence length and allowed second-byte range: refuses overlongs (E0 80–9F, F0 80–8F),
      -- surrogates (ED A0–BF), and code points past U+10FFFF (F4 90–BF).
      let len : USize :=
        if 0xC2 ≤ b0 && b0 ≤ 0xDF then 2
        else if 0xE0 ≤ b0 && b0 ≤ 0xEF then 3
        else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then 4
        else 0
      if len == 0 then
        out := out.push '\uFFFD'
        i := i + 1
      else
        let lo : UInt8 :=
          if b0 == 0xE0 then 0xA0
          else if b0 == 0xF0 then 0x90
          else 0x80
        let hi : UInt8 :=
          if b0 == 0xED then 0x9F
          else if b0 == 0xF4 then 0x8F
          else 0xBF
        let rem := n - i
        let mut good : USize := 1
        if 1 < rem then
          let b1 := s.getU8 b (i + 1)
          if lo ≤ b1 && b1 ≤ hi then
            good := 2
            if len ≥ 3 && 2 < rem then
              let b2 := s.getU8 b (i + 2)
              if 0x80 ≤ b2 && b2 ≤ 0xBF then
                good := 3
                if len ≥ 4 && 3 < rem then
                  let b3 := s.getU8 b (i + 3)
                  if 0x80 ≤ b3 && b3 ≤ 0xBF then good := 4
        if good == len then
          let mask : UInt32 := if len == 2 then 0x1F else if len == 3 then 0x0F else 0x07
          let mut cp : UInt32 := b0.toUInt32 &&& mask
          let mut k : USize := 1
          while k < len do
            cp := (cp <<< 6) ||| ((s.getU8 b (i + k)).toUInt32 &&& 0x3F)
            k := k + 1
          out := out.push (Char.ofNat cp.toNat)
          i := i + len
        else
          out := out.push '\uFFFD'
          i := i + good
  return out

/-- `String(decoding: bytes, as: UTF8.self)`: ill-formed sequences become U+FFFD, one per maximal subpart
(Unicode §3.9, "U+FFFD Substitution of Maximal Subparts"): a lead byte that cannot start a sequence (80–C1,
F5–FF) is one subpart; otherwise the lead and every continuation byte that still fits its sequence is one,
so a truncated sequence is one U+FFFD and the byte that broke it starts afresh. -/
def decodeUTF8Lossy (b : @& ByteArray) : String :=
  decodeUTF8LossySpan b (ByteSpan.whole b)

end Winnow.Text
