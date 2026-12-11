import Winnow.Shrincs.Params

/-! # BIP SHRINCS typed 22-byte ADRS structures

All 12 typed tweakable-hash addresses from `impl/shrincs.py`:
9-byte common prefix (`height : UInt8`, `index : UInt64`), 1-byte type tag, and
three 32-bit big-endian payload words (`word1`, `word2`, `word3`). -/

namespace Winnow.Shrincs

/-- Appends a 22-byte big-endian ADRS encoding to `out`. -/
@[inline] def pushAddress (out : ByteArray) (height : UInt8) (index : UInt64) (addrType : UInt8)
    (word1 : UInt32 := 0) (word2 : UInt32 := 0) (word3 : UInt32 := 0) : ByteArray :=
  let out := out.push height
  let out := pushU64BE out index
  let out := out.push addrType
  let out := pushU32BE out word1
  let out := pushU32BE out word2
  pushU32BE out word3

/-- Serializes the common prefix, address type, and three payload words to 22 bytes (`Address.pack`). -/
@[inline] def packAddress (height : UInt8) (index : UInt64) (addrType : UInt8)
    (word1 : UInt32 := 0) (word2 : UInt32 := 0) (word3 : UInt32 := 0) : ByteArray :=
  pushAddress (ByteArray.emptyWithCapacity 22) height index addrType word1 word2 word3

/-! ## Stateless (SLH-DSA) addresses -/

structure WotsTwHash where
  height : UInt8
  index : UInt64
  keypairIndex : UInt32
  chainIndex : UInt32
  hashIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def WotsTwHash.pushInto (a : WotsTwHash) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_WOTS_TW_HASH a.keypairIndex a.chainIndex a.hashIndex

def WotsTwHash.serialize (a : WotsTwHash) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure WotsTwPrf where
  height : UInt8
  index : UInt64
  keypairIndex : UInt32
  chainIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def WotsTwPrf.pushInto (a : WotsTwPrf) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_WOTS_TW_PRF a.keypairIndex a.chainIndex 0

def WotsTwPrf.serialize (a : WotsTwPrf) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure WotsTwPk where
  height : UInt8
  index : UInt64
  keypairIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def WotsTwPk.pushInto (a : WotsTwPk) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_WOTS_TW_PK a.keypairIndex 0 0

def WotsTwPk.serialize (a : WotsTwPk) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure XmssTree where
  height : UInt8
  index : UInt64
  treeHeight : UInt32
  treeIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def XmssTree.pushInto (a : XmssTree) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_XMSS_TREE 0 a.treeHeight a.treeIndex

def XmssTree.serialize (a : XmssTree) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure ForsTree where
  height : UInt8
  index : UInt64
  keypairIndex : UInt32
  treeHeight : UInt32
  treeIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def ForsTree.pushInto (a : ForsTree) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_FORS_TREE a.keypairIndex a.treeHeight a.treeIndex

def ForsTree.serialize (a : ForsTree) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure ForsRoots where
  height : UInt8
  index : UInt64
  keypairIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def ForsRoots.pushInto (a : ForsRoots) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_FORS_ROOTS a.keypairIndex 0 0

def ForsRoots.serialize (a : ForsRoots) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure ForsPrf where
  height : UInt8
  index : UInt64
  keypairIndex : UInt32
  treeIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def ForsPrf.pushInto (a : ForsPrf) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SL_FORS_PRF a.keypairIndex 0 a.treeIndex

def ForsPrf.serialize (a : ForsPrf) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

/-! ## Stateful (FXMSS) addresses -/

structure WotsCHash where
  height : UInt8
  index : UInt64
  chainIndex : UInt32
  hashIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def WotsCHash.pushInto (a : WotsCHash) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SF_WOTS_C_HASH 0 a.chainIndex a.hashIndex

def WotsCHash.serialize (a : WotsCHash) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure WotsCPrf where
  height : UInt8
  index : UInt64
  treeShape : UInt8
  treeDepth : UInt8
  chainIndex : UInt32
  deriving DecidableEq, Repr, BEq

@[inline] def WotsCPrf.pushInto (a : WotsCPrf) (out : ByteArray) : ByteArray :=
  let word1 : UInt32 := (a.treeShape.toUInt32 <<< 24) ||| (a.treeDepth.toUInt32 <<< 16)
  pushAddress out a.height a.index SF_WOTS_C_PRF word1 a.chainIndex 0

def WotsCPrf.serialize (a : WotsCPrf) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure WotsCPk where
  height : UInt8
  index : UInt64
  deriving DecidableEq, Repr, BEq

@[inline] def WotsCPk.pushInto (a : WotsCPk) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SF_WOTS_C_PK 0 0 0

def WotsCPk.serialize (a : WotsCPk) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

structure WotsCGrind where
  height : UInt8
  index : UInt64
  deriving DecidableEq, Repr, BEq

@[inline] def WotsCGrind.pushInto (a : WotsCGrind) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SF_WOTS_C_GRIND 0 0 0

def WotsCGrind.serialize (a : WotsCGrind) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

/-- Leading 10 bytes (`height || index || SF_WOTS_C_GRIND`) hashed by `H_grind`. -/
@[inline] def WotsCGrind.pushPrefix10 (a : WotsCGrind) (out : ByteArray) : ByteArray :=
  let out := out.push a.height
  let out := pushU64BE out a.index
  out.push SF_WOTS_C_GRIND

def WotsCGrind.serializePrefix10 (a : WotsCGrind) : ByteArray :=
  a.pushPrefix10 (ByteArray.emptyWithCapacity 10)

structure FxmssTree where
  height : UInt8
  index : UInt64
  deriving DecidableEq, Repr, BEq

@[inline] def FxmssTree.pushInto (a : FxmssTree) (out : ByteArray) : ByteArray :=
  pushAddress out a.height a.index SF_FXMSS_TREE 0 0 0

def FxmssTree.serialize (a : FxmssTree) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

/-! ## Typed unions for `F`, `H`, and `PRF` -/

inductive FAdrs where
  | wotsTw (a : WotsTwHash)
  | wotsC (a : WotsCHash)
  | forsTree (a : ForsTree)
  deriving DecidableEq, Repr, BEq

@[inline] def FAdrs.pushInto : FAdrs → ByteArray → ByteArray
  | .wotsTw a, out => a.pushInto out
  | .wotsC a, out => a.pushInto out
  | .forsTree a, out => a.pushInto out

def FAdrs.serialize (a : FAdrs) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

inductive HAdrs where
  | xmss (a : XmssTree)
  | fxmss (a : FxmssTree)
  | forsTree (a : ForsTree)
  deriving DecidableEq, Repr, BEq

@[inline] def HAdrs.pushInto : HAdrs → ByteArray → ByteArray
  | .xmss a, out => a.pushInto out
  | .fxmss a, out => a.pushInto out
  | .forsTree a, out => a.pushInto out

def HAdrs.serialize (a : HAdrs) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

inductive PrfAdrs where
  | wotsTw (a : WotsTwPrf)
  | wotsC (a : WotsCPrf)
  | fors (a : ForsPrf)
  deriving DecidableEq, Repr, BEq

@[inline] def PrfAdrs.pushInto : PrfAdrs → ByteArray → ByteArray
  | .wotsTw a, out => a.pushInto out
  | .wotsC a, out => a.pushInto out
  | .fors a, out => a.pushInto out

def PrfAdrs.serialize (a : PrfAdrs) : ByteArray :=
  a.pushInto (ByteArray.emptyWithCapacity 22)

end Winnow.Shrincs
