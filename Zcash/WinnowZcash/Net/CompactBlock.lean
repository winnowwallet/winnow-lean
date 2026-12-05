import WinnowZcash.Net.Protobuf

/-! # Zcash `CompactTxStreamer` protobuf messages

Exact proto3 definitions from `compact_formats.proto` and `service.proto` (Ironwood / NU6.3 + ZSA
extensions: `CompactTx.ironwoodActions = 9`, `CompactTx.issuances = 10`, `TreeState.ironwoodTree = 7`,
`ShieldedProtocol.ironwood = 2`). -/

namespace Winnow.Zcash.Net
open Protobuf

/-! ## `compact_formats.proto` -/

structure CompactSaplingSpend where
  nf : ByteArray := .empty
  deriving BEq, Inhabited

namespace CompactSaplingSpend

def encode (m : CompactSaplingSpend) : ByteArray :=
  appendBytesField .empty 1 m.nf

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactSaplingSpend :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (nf, next) ← cur.readLengthDelimited; .ok ({ acc with nf }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactSaplingSpend := do
  decodeCursor (← Cursor.ofBytes b)

end CompactSaplingSpend

structure CompactSaplingOutput where
  cmu : ByteArray := .empty
  epk : ByteArray := .empty
  ciphertext : ByteArray := .empty
  deriving BEq, Inhabited

namespace CompactSaplingOutput

def encode (m : CompactSaplingOutput) : ByteArray :=
  let b := appendBytesField .empty 1 m.cmu
  let b := appendBytesField b 2 m.epk
  appendBytesField b 3 m.ciphertext

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactSaplingOutput :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with cmu := v }, next)
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with epk := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with ciphertext := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactSaplingOutput := do
  decodeCursor (← Cursor.ofBytes b)

end CompactSaplingOutput

structure CompactOrchardAction where
  nullifier : ByteArray := .empty
  cmx : ByteArray := .empty
  ephemeralKey : ByteArray := .empty
  ciphertext : ByteArray := .empty
  deriving BEq, Inhabited

namespace CompactOrchardAction

def encode (m : CompactOrchardAction) : ByteArray :=
  let b := appendBytesField .empty 1 m.nullifier
  let b := appendBytesField b 2 m.cmx
  let b := appendBytesField b 3 m.ephemeralKey
  appendBytesField b 4 m.ciphertext

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactOrchardAction :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with nullifier := v }, next)
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with cmx := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with ephemeralKey := v }, next)
    | 4 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with ciphertext := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactOrchardAction := do
  decodeCursor (← Cursor.ofBytes b)

end CompactOrchardAction

structure CompactIssueNote where
  recipient : ByteArray := .empty
  value : UInt64 := 0
  rho : ByteArray := .empty
  rseed : ByteArray := .empty
  deriving BEq, Inhabited

namespace CompactIssueNote

def encode (m : CompactIssueNote) : ByteArray :=
  let b := appendBytesField .empty 1 m.recipient
  let b := appendUInt64Field b 2 m.value
  let b := appendBytesField b 3 m.rho
  appendBytesField b 4 m.rseed

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactIssueNote :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with recipient := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with value := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with rho := v }, next)
    | 4 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with rseed := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactIssueNote := do
  decodeCursor (← Cursor.ofBytes b)

end CompactIssueNote

structure CompactIssuance where
  assetDescHash : ByteArray := .empty
  finalize : Bool := false
  ik : ByteArray := .empty
  issuedAmount : UInt64 := 0
  notes : Array CompactIssueNote := #[]
  deriving BEq, Inhabited

namespace CompactIssuance

def encode (m : CompactIssuance) : ByteArray := Id.run do
  let mut b := appendBytesField .empty 1 m.assetDescHash
  b := appendBoolField b 2 m.finalize
  b := appendBytesField b 3 m.ik
  b := appendUInt64Field b 4 m.issuedAmount
  for n in m.notes do
    b := appendMessageField b 5 n.encode
  return b

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactIssuance :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with assetDescHash := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readBool; .ok ({ acc with finalize := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with ik := v }, next)
    | 4 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with issuedAmount := v }, next)
    | 5 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let note ← CompactIssueNote.decodeCursor sub (depth + 1)
      .ok ({ acc with notes := acc.notes.push note }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactIssuance := do
  decodeCursor (← Cursor.ofBytes b)

end CompactIssuance

structure CompactTx where
  index : UInt64 := 0
  hash : ByteArray := .empty
  fee : UInt32 := 0
  spends : Array CompactSaplingSpend := #[]
  outputs : Array CompactSaplingOutput := #[]
  actions : Array CompactOrchardAction := #[]
  ironwoodActions : Array CompactOrchardAction := #[]
  issuances : Array CompactIssuance := #[]
  deriving BEq, Inhabited

namespace CompactTx

def encode (m : CompactTx) : ByteArray := Id.run do
  let mut b := appendUInt64Field .empty 1 m.index
  b := appendBytesField b 2 m.hash
  b := appendUInt32Field b 3 m.fee
  for s in m.spends do b := appendMessageField b 4 s.encode
  for o in m.outputs do b := appendMessageField b 5 o.encode
  for a in m.actions do b := appendMessageField b 6 a.encode
  for a in m.ironwoodActions do b := appendMessageField b 9 a.encode
  for iss in m.issuances do b := appendMessageField b 10 iss.encode
  return b

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactTx :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with index := v }, next)
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with hash := v }, next)
    | 3 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with fee := v }, next)
    | 4 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let item ← CompactSaplingSpend.decodeCursor sub (depth + 1)
      .ok ({ acc with spends := acc.spends.push item }, next)
    | 5 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let item ← CompactSaplingOutput.decodeCursor sub (depth + 1)
      .ok ({ acc with outputs := acc.outputs.push item }, next)
    | 6 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let item ← CompactOrchardAction.decodeCursor sub (depth + 1)
      .ok ({ acc with actions := acc.actions.push item }, next)
    | 9 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let item ← CompactOrchardAction.decodeCursor sub (depth + 1)
      .ok ({ acc with ironwoodActions := acc.ironwoodActions.push item }, next)
    | 10 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let item ← CompactIssuance.decodeCursor sub (depth + 1)
      .ok ({ acc with issuances := acc.issuances.push item }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactTx := do
  decodeCursor (← Cursor.ofBytes b)

end CompactTx

structure CompactBlock where
  protoVersion : UInt32 := 0
  height : UInt64 := 0
  hash : ByteArray := .empty
  prevHash : ByteArray := .empty
  time : UInt32 := 0
  header : ByteArray := .empty
  vtx : Array CompactTx := #[]
  deriving BEq, Inhabited

namespace CompactBlock

def encode (m : CompactBlock) : ByteArray := Id.run do
  let mut b := appendUInt32Field .empty 1 m.protoVersion
  b := appendUInt64Field b 2 m.height
  b := appendBytesField b 3 m.hash
  b := appendBytesField b 4 m.prevHash
  b := appendUInt32Field b 5 m.time
  b := appendBytesField b 6 m.header
  for tx in m.vtx do b := appendMessageField b 7 tx.encode
  return b

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError CompactBlock :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with protoVersion := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with height := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with hash := v }, next)
    | 4 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with prevHash := v }, next)
    | 5 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with time := v }, next)
    | 6 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with header := v }, next)
    | 7 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let tx ← CompactTx.decodeCursor sub (depth + 1)
      .ok ({ acc with vtx := acc.vtx.push tx }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError CompactBlock := do
  decodeCursor (← Cursor.ofBytes b)

end CompactBlock

/-! ## `service.proto` -/

structure BlockID where
  height : UInt64 := 0
  hash : ByteArray := .empty
  deriving BEq, Inhabited

namespace BlockID

def encode (m : BlockID) : ByteArray :=
  let b := appendUInt64Field .empty 1 m.height
  appendBytesField b 2 m.hash

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError BlockID :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with height := v }, next)
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with hash := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError BlockID := do
  decodeCursor (← Cursor.ofBytes b)

end BlockID

structure BlockRange where
  start : Option BlockID := none
  stop : Option BlockID := none
  spamFilterThreshold : UInt64 := 0
  deriving BEq, Inhabited

namespace BlockRange

def encode (m : BlockRange) : ByteArray :=
  let b := match m.start with | some s => appendMessageField .empty 1 s.encode | none => .empty
  let b := match m.stop with | some e => appendMessageField b 2 e.encode | none => b
  appendUInt64Field b 3 m.spamFilterThreshold

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError BlockRange :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let s ← BlockID.decodeCursor sub (depth + 1)
      .ok ({ acc with start := some s }, next)
    | 2 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let e ← BlockID.decodeCursor sub (depth + 1)
      .ok ({ acc with stop := some e }, next)
    | 3 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with spamFilterThreshold := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError BlockRange := do
  decodeCursor (← Cursor.ofBytes b)

end BlockRange

structure TxFilter where
  block : Option BlockID := none
  index : UInt64 := 0
  hash : ByteArray := .empty
  deriving BEq, Inhabited

namespace TxFilter

def encode (m : TxFilter) : ByteArray :=
  let b := match m.block with | some blk => appendMessageField .empty 1 blk.encode | none => .empty
  let b := appendUInt64Field b 2 m.index
  appendBytesField b 3 m.hash

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError TxFilter :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let blk ← BlockID.decodeCursor sub (depth + 1)
      .ok ({ acc with block := some blk }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with index := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with hash := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError TxFilter := do
  decodeCursor (← Cursor.ofBytes b)

end TxFilter

structure RawTransaction where
  data : ByteArray := .empty
  height : UInt64 := 0
  deriving BEq, Inhabited

namespace RawTransaction

def encode (m : RawTransaction) : ByteArray :=
  let b := appendBytesField .empty 1 m.data
  appendUInt64Field b 2 m.height

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError RawTransaction :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with data := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with height := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError RawTransaction := do
  decodeCursor (← Cursor.ofBytes b)

end RawTransaction

structure SendResponse where
  errorCode : Int32 := 0
  errorMessage : String := ""
  deriving BEq, Inhabited

namespace SendResponse

def encode (m : SendResponse) : ByteArray :=
  let b := appendInt32Field .empty 1 m.errorCode
  appendStringField b 2 m.errorMessage

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError SendResponse :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readInt32; .ok ({ acc with errorCode := v }, next)
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with errorMessage := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError SendResponse := do
  decodeCursor (← Cursor.ofBytes b)

end SendResponse

structure ChainSpec where
  deriving BEq, Inhabited

namespace ChainSpec

def encode (_ : ChainSpec) : ByteArray := .empty

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError ChainSpec :=
  foldFields c depth {} fun acc _ wt cur => do .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError ChainSpec := do
  decodeCursor (← Cursor.ofBytes b)

end ChainSpec

structure Empty where
  deriving BEq, Inhabited

namespace Empty

def encode (_ : Empty) : ByteArray := .empty

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError Empty :=
  foldFields c depth {} fun acc _ wt cur => do .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError Empty := do
  decodeCursor (← Cursor.ofBytes b)

end Empty

structure LightdInfo where
  version : String := ""
  vendor : String := ""
  taddrSupport : Bool := false
  chainName : String := ""
  saplingActivationHeight : UInt64 := 0
  consensusBranchId : String := ""
  blockHeight : UInt64 := 0
  gitCommit : String := ""
  branch : String := ""
  buildDate : String := ""
  buildUser : String := ""
  estimatedHeight : UInt64 := 0
  zcashdBuild : String := ""
  zcashdSubversion : String := ""
  deriving BEq, Inhabited

namespace LightdInfo

def encode (m : LightdInfo) : ByteArray :=
  let b := appendStringField .empty 1 m.version
  let b := appendStringField b 2 m.vendor
  let b := appendBoolField b 3 m.taddrSupport
  let b := appendStringField b 4 m.chainName
  let b := appendUInt64Field b 5 m.saplingActivationHeight
  let b := appendStringField b 6 m.consensusBranchId
  let b := appendUInt64Field b 7 m.blockHeight
  let b := appendStringField b 8 m.gitCommit
  let b := appendStringField b 9 m.branch
  let b := appendStringField b 10 m.buildDate
  let b := appendStringField b 11 m.buildUser
  let b := appendUInt64Field b 12 m.estimatedHeight
  let b := appendStringField b 13 m.zcashdBuild
  appendStringField b 14 m.zcashdSubversion

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError LightdInfo :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with version := v }, next)
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with vendor := v }, next)
    | 3 => expectWireType .varint wt; let (v, next) ← cur.readBool; .ok ({ acc with taddrSupport := v }, next)
    | 4 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with chainName := v }, next)
    | 5 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with saplingActivationHeight := v }, next)
    | 6 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with consensusBranchId := v }, next)
    | 7 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with blockHeight := v }, next)
    | 8 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with gitCommit := v }, next)
    | 9 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with branch := v }, next)
    | 10 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with buildDate := v }, next)
    | 11 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with buildUser := v }, next)
    | 12 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with estimatedHeight := v }, next)
    | 13 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with zcashdBuild := v }, next)
    | 14 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with zcashdSubversion := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError LightdInfo := do
  decodeCursor (← Cursor.ofBytes b)

end LightdInfo

structure TransparentAddressBlockFilter where
  address : String := ""
  range : Option BlockRange := none
  deriving BEq, Inhabited

namespace TransparentAddressBlockFilter

def encode (m : TransparentAddressBlockFilter) : ByteArray :=
  let b := appendStringField .empty 1 m.address
  match m.range with | some r => appendMessageField b 2 r.encode | none => b

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError TransparentAddressBlockFilter :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with address := v }, next)
    | 2 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let r ← BlockRange.decodeCursor sub (depth + 1)
      .ok ({ acc with range := some r }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError TransparentAddressBlockFilter := do
  decodeCursor (← Cursor.ofBytes b)

end TransparentAddressBlockFilter

structure Duration where
  intervalUs : Int64 := 0
  deriving BEq, Inhabited

namespace Duration

def encode (m : Duration) : ByteArray :=
  appendInt64Field .empty 1 m.intervalUs

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError Duration :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readInt64; .ok ({ acc with intervalUs := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError Duration := do
  decodeCursor (← Cursor.ofBytes b)

end Duration

structure PingResponse where
  entry : Int64 := 0
  exit : Int64 := 0
  deriving BEq, Inhabited

namespace PingResponse

def encode (m : PingResponse) : ByteArray :=
  let b := appendInt64Field .empty 1 m.entry
  appendInt64Field b 2 m.exit

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError PingResponse :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readInt64; .ok ({ acc with entry := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readInt64; .ok ({ acc with exit := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError PingResponse := do
  decodeCursor (← Cursor.ofBytes b)

end PingResponse

structure Address where
  address : String := ""
  deriving BEq, Inhabited

namespace Address

def encode (m : Address) : ByteArray :=
  appendStringField .empty 1 m.address

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError Address :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with address := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError Address := do
  decodeCursor (← Cursor.ofBytes b)

end Address

structure AddressList where
  addresses : Array String := #[]
  deriving BEq, Inhabited

namespace AddressList

def encode (m : AddressList) : ByteArray :=
  m.addresses.foldl (fun b a => appendRepeatedStringField b 1 a) .empty

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError AddressList :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with addresses := acc.addresses.push v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError AddressList := do
  decodeCursor (← Cursor.ofBytes b)

end AddressList

structure Balance where
  valueZat : Int64 := 0
  deriving BEq, Inhabited

namespace Balance

def encode (m : Balance) : ByteArray :=
  appendInt64Field .empty 1 m.valueZat

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError Balance :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readInt64; .ok ({ acc with valueZat := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError Balance := do
  decodeCursor (← Cursor.ofBytes b)

end Balance

structure Exclude where
  txid : Array ByteArray := #[]
  deriving BEq, Inhabited

namespace Exclude

def encode (m : Exclude) : ByteArray :=
  m.txid.foldl (fun b t => appendRepeatedBytesField b 1 t) .empty

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError Exclude :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with txid := acc.txid.push v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError Exclude := do
  decodeCursor (← Cursor.ofBytes b)

end Exclude

structure TreeState where
  network : String := ""
  height : UInt64 := 0
  hash : String := ""
  time : UInt32 := 0
  saplingTree : String := ""
  orchardTree : String := ""
  ironwoodTree : String := ""
  deriving BEq, Inhabited

namespace TreeState

def encode (m : TreeState) : ByteArray :=
  let b := appendStringField .empty 1 m.network
  let b := appendUInt64Field b 2 m.height
  let b := appendStringField b 3 m.hash
  let b := appendUInt32Field b 4 m.time
  let b := appendStringField b 5 m.saplingTree
  let b := appendStringField b 6 m.orchardTree
  appendStringField b 7 m.ironwoodTree

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError TreeState :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with network := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with height := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with hash := v }, next)
    | 4 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with time := v }, next)
    | 5 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with saplingTree := v }, next)
    | 6 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with orchardTree := v }, next)
    | 7 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with ironwoodTree := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError TreeState := do
  decodeCursor (← Cursor.ofBytes b)

end TreeState

inductive ShieldedProtocol where
  | sapling
  | orchard
  | ironwood
  deriving BEq, Inhabited, DecidableEq

namespace ShieldedProtocol

def toUInt64 : ShieldedProtocol → UInt64
  | .sapling => 0
  | .orchard => 1
  | .ironwood => 2

def ofUInt64? : UInt64 → Except ProtoError ShieldedProtocol
  | 0 => .ok .sapling
  | 1 => .ok .orchard
  | 2 => .ok .ironwood
  | v => .error (.invalidEnum "ShieldedProtocol" v)

end ShieldedProtocol

structure GetSubtreeRootsArg where
  startIndex : UInt32 := 0
  shieldedProtocol : ShieldedProtocol := .sapling
  maxEntries : UInt32 := 0
  deriving BEq, Inhabited

namespace GetSubtreeRootsArg

def encode (m : GetSubtreeRootsArg) : ByteArray :=
  let b := appendUInt32Field .empty 1 m.startIndex
  let b := appendUInt64Field b 2 m.shieldedProtocol.toUInt64
  appendUInt32Field b 3 m.maxEntries

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError GetSubtreeRootsArg :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with startIndex := v }, next)
    | 2 =>
      expectWireType .varint wt
      let (v, next) ← cur.readVarint
      let p ← ShieldedProtocol.ofUInt64? v
      .ok ({ acc with shieldedProtocol := p }, next)
    | 3 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with maxEntries := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError GetSubtreeRootsArg := do
  decodeCursor (← Cursor.ofBytes b)

end GetSubtreeRootsArg

structure SubtreeRoot where
  rootHash : ByteArray := .empty
  completingBlockHash : ByteArray := .empty
  completingBlockHeight : UInt64 := 0
  deriving BEq, Inhabited

namespace SubtreeRoot

def encode (m : SubtreeRoot) : ByteArray :=
  let b := appendBytesField .empty 2 m.rootHash
  let b := appendBytesField b 3 m.completingBlockHash
  appendUInt64Field b 4 m.completingBlockHeight

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError SubtreeRoot :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 2 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with rootHash := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with completingBlockHash := v }, next)
    | 4 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with completingBlockHeight := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError SubtreeRoot := do
  decodeCursor (← Cursor.ofBytes b)

end SubtreeRoot

structure GetAddressUtxosArg where
  addresses : Array String := #[]
  startHeight : UInt64 := 0
  maxEntries : UInt32 := 0
  deriving BEq, Inhabited

namespace GetAddressUtxosArg

def encode (m : GetAddressUtxosArg) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for a in m.addresses do b := appendRepeatedStringField b 1 a
  b := appendUInt64Field b 2 m.startHeight
  appendUInt32Field b 3 m.maxEntries

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError GetAddressUtxosArg :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with addresses := acc.addresses.push v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with startHeight := v }, next)
    | 3 => expectWireType .varint wt; let (v, next) ← cur.readUInt32; .ok ({ acc with maxEntries := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError GetAddressUtxosArg := do
  decodeCursor (← Cursor.ofBytes b)

end GetAddressUtxosArg

structure GetAddressUtxosReply where
  address : String := ""
  txid : ByteArray := .empty
  index : Int32 := 0
  script : ByteArray := .empty
  valueZat : Int64 := 0
  height : UInt64 := 0
  deriving BEq, Inhabited

namespace GetAddressUtxosReply

def encode (m : GetAddressUtxosReply) : ByteArray :=
  let b := appendBytesField .empty 1 m.txid
  let b := appendInt32Field b 2 m.index
  let b := appendBytesField b 3 m.script
  let b := appendInt64Field b 4 m.valueZat
  let b := appendUInt64Field b 5 m.height
  appendStringField b 6 m.address

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError GetAddressUtxosReply :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with txid := v }, next)
    | 2 => expectWireType .varint wt; let (v, next) ← cur.readInt32; .ok ({ acc with index := v }, next)
    | 3 => expectWireType .bytes wt; let (v, next) ← cur.readLengthDelimited; .ok ({ acc with script := v }, next)
    | 4 => expectWireType .varint wt; let (v, next) ← cur.readInt64; .ok ({ acc with valueZat := v }, next)
    | 5 => expectWireType .varint wt; let (v, next) ← cur.readVarint; .ok ({ acc with height := v }, next)
    | 6 => expectWireType .bytes wt; let (v, next) ← cur.readString; .ok ({ acc with address := v }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError GetAddressUtxosReply := do
  decodeCursor (← Cursor.ofBytes b)

end GetAddressUtxosReply

structure GetAddressUtxosReplyList where
  addressUtxos : Array GetAddressUtxosReply := #[]
  deriving BEq, Inhabited

namespace GetAddressUtxosReplyList

def encode (m : GetAddressUtxosReplyList) : ByteArray :=
  m.addressUtxos.foldl (fun b u => appendMessageField b 1 u.encode) .empty

def decodeCursor (c : Cursor) (depth : Nat := 0) : Except ProtoError GetAddressUtxosReplyList :=
  foldFields c depth {} fun acc fn wt cur => do
    match fn with
    | 1 =>
      expectWireType .bytes wt
      let (sub, next) ← cur.readSubCursor
      let item ← GetAddressUtxosReply.decodeCursor sub (depth + 1)
      .ok ({ acc with addressUtxos := acc.addressUtxos.push item }, next)
    | _ => .ok (acc, ← cur.skipField wt)

def decode (b : ByteArray) : Except ProtoError GetAddressUtxosReplyList := do
  decodeCursor (← Cursor.ofBytes b)

end GetAddressUtxosReplyList

end Winnow.Zcash.Net
