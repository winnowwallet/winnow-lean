/-! # BIP SHRINCS parameters, constants, error types, bit decomposition, and leaf selection

Port of `impl/shrincs.py` parameters and helpers into `PqcCt.Shrincs` (zero OS dependency,
zero `Winnow` dependency, bounds-clean indexing). -/

namespace PqcCt.Shrincs

/-! ## Helper functions -/

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
@[inline] def ceildiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `n` copies of byte `b`. -/
@[inline] def replicateByte (b : UInt8) (n : Nat) : ByteArray := ⟨Array.replicate n b⟩

/-- `n` zero bytes. -/
@[inline] def zeros (n : Nat) : ByteArray := replicateByte 0 n

/-- Push a `UInt16` in big-endian byte order. -/
@[inline] def pushU16BE (out : ByteArray) (x : UInt16) : ByteArray :=
  out.push (x >>> 8).toUInt8 |>.push x.toUInt8

/-- Push a `UInt32` in big-endian byte order. -/
@[inline] def pushU32BE (out : ByteArray) (x : UInt32) : ByteArray :=
  out.push (x >>> 24).toUInt8
    |>.push (x >>> 16).toUInt8
    |>.push (x >>> 8).toUInt8
    |>.push x.toUInt8

/-- Push a `UInt64` in big-endian byte order. -/
@[inline] def pushU64BE (out : ByteArray) (x : UInt64) : ByteArray :=
  out.push (x >>> 56).toUInt8
    |>.push (x >>> 48).toUInt8
    |>.push (x >>> 40).toUInt8
    |>.push (x >>> 32).toUInt8
    |>.push (x >>> 24).toUInt8
    |>.push (x >>> 16).toUInt8
    |>.push (x >>> 8).toUInt8
    |>.push x.toUInt8

/-- Fixed-width `n`-byte big-endian encoding of natural number `x` (`to_bytes(x, n)`). -/
def toBytesBE (x : Nat) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push (UInt8.ofNat ((x >>> (8 * (n - 1 - i))) &&& 0xff))
  return out

/-- Big-endian natural number decoded from `s` (`from_bytes(s)`). -/
def fromBytesBE (s : ByteArray) : Nat :=
  s.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- Lexicographic `<` on byte arrays (self-contained so `PqcCt` stays independent of `Winnow`). -/
def byteArrayLexLt (a b : ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for hi : i in [0:n] do
    let hlt : i < n := hi.upper
    let ba := a[i]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))
    let bb := b[i]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _))
    if ba < bb then return true
    if ba > bb then return false
  return a.size < b.size

/-- Decomposes `x` into `outLen` big-endian groups of `b` bits in `[0, 2^b)`. -/
def base2b (x : ByteArray) (b : Nat) (outLen : Nat) : Array Nat := Id.run do
  if b == 0 || outLen == 0 then return #[]
  let mut baseb := Array.emptyWithCapacity outLen
  let mut j : Nat := 0
  let mut bits : Nat := 0
  let mut total : Nat := 0
  for _ in [0:outLen] do
    let need := if b > bits then ceildiv (b - bits) 8 else 0
    for _ in [0:need] do
      let byteVal : Nat := if h : j < x.size then (x[j]'h).toNat else 0
      total := (total <<< 8) + byteVal
      j := j + 1
      bits := bits + 8
    bits := bits - b
    baseb := baseb.push (total >>> bits)
    total := total % (1 <<< bits)
  return baseb

/-! ## Parameters -/

def WOTS_C_CHAIN_BITS : Nat := 4
def WOTS_TW_CHAIN_BITS : Nat := 4
def SPHX_LAYER_COUNT : Nat := 5
def SPHX_XMSS_HEIGHT : Nat := 9
def SPHX_FORS_HEIGHT : Nat := 13
def SPHX_FORS_COUNT : Nat := 10
def FXMSS_HEIGHT : Nat := 255
def FXMSS_HEIGHT_U8 : UInt8 := 255
def BXMSS_MAX_DEPTH : Nat := 64
def FXMSS_INDEX_BITS : Nat := 64

def STATELESS_SIGNATURE_BUDGET : Nat := 2 ^ 40
def SHRINCS_SECURITY_BITS : Nat := 128

/-! ## Derived constants -/

def WOTS_TW_CHAIN_COUNT1 : Nat := ceildiv 128 WOTS_TW_CHAIN_BITS
def WOTS_TW_CHECKSUM_MAX : Nat := WOTS_TW_CHAIN_COUNT1 * (2 ^ WOTS_TW_CHAIN_BITS - 1)
def WOTS_TW_CHAIN_COUNT2 : Nat :=
  1 + ((List.range WOTS_TW_CHAIN_COUNT1).filter fun n =>
    n ≥ 1 && 2 ^ (WOTS_TW_CHAIN_BITS * n) ≤ WOTS_TW_CHECKSUM_MAX).length
def WOTS_TW_CHAIN_COUNT : Nat := WOTS_TW_CHAIN_COUNT1 + WOTS_TW_CHAIN_COUNT2
def WOTS_TW_CHAINS_SIZE : Nat := WOTS_TW_CHAIN_COUNT * 16
def WOTS_C_CHAIN_COUNT : Nat := ceildiv 128 WOTS_C_CHAIN_BITS
def WOTS_C_CHAINS_SIZE : Nat := WOTS_C_CHAIN_COUNT * 16
def WOTS_C_CONSTANT_SUM : Nat :=
  ceildiv
    ((WOTS_C_CHAIN_COUNT - 1) * (2 ^ WOTS_C_CHAIN_BITS - 1)
      + 2 ^ WOTS_C_CHAIN_BITS
      - 2 ^ (WOTS_C_CHAIN_BITS * WOTS_C_CHAIN_COUNT - 128))
    2
def SPHX_XMSS_SIGNATURE_SIZE : Nat := WOTS_TW_CHAINS_SIZE + 16 * SPHX_XMSS_HEIGHT
def HYPERTREE_SIGNATURE_SIZE : Nat := SPHX_LAYER_COUNT * SPHX_XMSS_SIGNATURE_SIZE
def FXMSS_SIGNATURE_SIZE_MIN : Nat := 2 + WOTS_C_CHAINS_SIZE + 16
def FXMSS_SIGNATURE_SIZE_MAX : Nat := 2 + WOTS_C_CHAINS_SIZE + 16 * FXMSS_HEIGHT
def SHRINCS_SF_SIGNATURE_SIZE_MIN : Nat := 1 + 16 + 1 + FXMSS_SIGNATURE_SIZE_MIN
def SHRINCS_SF_SIGNATURE_SIZE_MAX : Nat := 1 + 16 + 8 + FXMSS_SIGNATURE_SIZE_MAX
def FORS_DIGEST_SIZE : Nat := ceildiv (SPHX_FORS_COUNT * SPHX_FORS_HEIGHT) 8
def FORS_SIGNATURE_SIZE : Nat := 16 * SPHX_FORS_COUNT * (SPHX_FORS_HEIGHT + 1)
def SPHX_TREE_INDEX_BITS : Nat := SPHX_XMSS_HEIGHT * (SPHX_LAYER_COUNT - 1)
def SPHX_DIGEST_TREE_INDEX_SIZE : Nat := ceildiv SPHX_TREE_INDEX_BITS 8
def SPHX_DIGEST_LEAF_INDEX_SIZE : Nat := ceildiv SPHX_XMSS_HEIGHT 8
def SPHX_DIGEST_PREFIX_SIZE : Nat :=
  FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE + SPHX_DIGEST_LEAF_INDEX_SIZE
def SPHX_SIGNATURE_SIZE : Nat := 16 + FORS_SIGNATURE_SIZE + HYPERTREE_SIGNATURE_SIZE
def SHRINCS_SL_SIGNATURE_SIZE : Nat := 1 + SPHX_SIGNATURE_SIZE

def SHRINCS_SEED_SIZE : Nat := 48
def SHRINCS_SECKEY_SIZE : Nat := 82
def SHRINCS_PUBKEY_SIZE : Nat := 48
def SHRINCS_SF_STRUCTURE_SIZE : Nat := 2
def SHRINCS_MAX_CTX_SIZE : Nat := 255

/-! ## FXMSS tree shapes and ADRS type flags -/

def FXMSS_SHAPE_UNBALANCED : UInt8 := 0
def FXMSS_SHAPE_BALANCED : UInt8 := 1

def SL_WOTS_TW_HASH : UInt8 := 0
def SL_WOTS_TW_PK : UInt8 := 1
def SL_XMSS_TREE : UInt8 := 2
def SL_FORS_TREE : UInt8 := 3
def SL_FORS_ROOTS : UInt8 := 4
def SL_WOTS_TW_PRF : UInt8 := 5
def SL_FORS_PRF : UInt8 := 6
def SF_WOTS_C_HASH : UInt8 := 16
def SF_WOTS_C_PK : UInt8 := 17
def SF_FXMSS_TREE : UInt8 := 18
def SF_WOTS_C_PRF : UInt8 := 21
def SF_WOTS_C_GRIND : UInt8 := 22

/-! ## Typed errors -/

inductive ShrincsError where
  | contextTooLong
  | invalidFxmssStructure
  | wotsCGrindExhausted
  | invalidSeedLength (actual : Nat)
  | invalidSeckeyLength (actual : Nat)
  | invalidPubkeyLength (actual : Nat)
  | invalidOptRandLength (actual : Nat)
  deriving DecidableEq, Repr, BEq

def ShrincsError.name : ShrincsError → String
  | .contextTooLong => "contextTooLong"
  | .invalidFxmssStructure => "invalidFxmssStructure"
  | .wotsCGrindExhausted => "wotsCGrindExhausted"
  | .invalidSeedLength _ => "invalidSeedLength"
  | .invalidSeckeyLength _ => "invalidSeckeyLength"
  | .invalidPubkeyLength _ => "invalidPubkeyLength"
  | .invalidOptRandLength _ => "invalidOptRandLength"

/-! ## FXMSS structure validation and leaf selection -/

inductive FxmssShape where
  | unbalanced
  | balanced
  deriving DecidableEq, Repr, BEq, Inhabited

def FxmssShape.toByte : FxmssShape → UInt8
  | .unbalanced => FXMSS_SHAPE_UNBALANCED
  | .balanced => FXMSS_SHAPE_BALANCED

def FxmssShape.ofByte? (b : UInt8) : Option FxmssShape :=
  if b == FXMSS_SHAPE_UNBALANCED then some .unbalanced
  else if b == FXMSS_SHAPE_BALANCED then some .balanced
  else none

def validFxmssStructure (treeShape treeDepth : UInt8) : Bool :=
  (treeShape == FXMSS_SHAPE_UNBALANCED || treeShape == FXMSS_SHAPE_BALANCED) &&
  treeDepth != 0 &&
  (treeShape != FXMSS_SHAPE_BALANCED || treeDepth.toNat ≤ BXMSS_MAX_DEPTH)

def parseFxmssStructure (sfStructure : ByteArray) : Except ShrincsError (UInt8 × UInt8) :=
  if h : sfStructure.size = 2 then
    let shape := sfStructure[0]'(by omega)
    let depth := sfStructure[1]'(by omega)
    if validFxmssStructure shape depth then .ok (shape, depth)
    else .error .invalidFxmssStructure
  else .error .invalidFxmssStructure

def sfLeafSelect (sfStructure : ByteArray) (stateCtr : Option UInt64) : Option (UInt64 × UInt8) :=
  if h : sfStructure.size = 2 then
    let treeShape := sfStructure[0]'(by omega)
    let treeDepth := sfStructure[1]'(by omega)
    if !validFxmssStructure treeShape treeDepth then
      none
    else
      match stateCtr with
      | none => none
      | some ctr =>
        if treeShape == FXMSS_SHAPE_UNBALANCED then
          if ctr.toNat == treeDepth.toNat then
            some (0, UInt8.ofNat (FXMSS_HEIGHT - treeDepth.toNat))
          else if ctr.toNat < treeDepth.toNat then
            some (1, UInt8.ofNat (FXMSS_HEIGHT - 1 - ctr.toNat))
          else
            none
        else if treeShape == FXMSS_SHAPE_BALANCED then
          if treeDepth.toNat ≥ FXMSS_INDEX_BITS || ctr.toNat < (1 <<< treeDepth.toNat) then
            some (ctr, UInt8.ofNat (FXMSS_HEIGHT - treeDepth.toNat))
          else
            none
        else
          none
  else
    none

def statefulCapacity (sfStructure : ByteArray) : Option Nat :=
  match parseFxmssStructure sfStructure with
  | .error _ => none
  | .ok (shape, depth) =>
    if shape == FXMSS_SHAPE_UNBALANCED then some (depth.toNat + 1)
    else some (1 <<< depth.toNat)

end PqcCt.Shrincs
