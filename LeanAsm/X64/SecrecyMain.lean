import Lprog.Text
import SiloAsm.Secrecy

open Lprog Lprog.X86 SiloAsm.Secrecy

def parseArgSpec (s : String) : ArgSpec :=
  match s.trimAscii.toString with
  | "sec" => .secVal
  | "fe" => .objPtr ObjShape.fe
  | "sc" => .objPtr ObjShape.sc
  | "sbytes" => .objPtr ObjShape.secretByteArray
  | "swarray" => .objPtr ObjShape.secretWordArray
  | "point" => .objPtr ObjShape.point
  | "affine" => .objPtr ObjShape.affine
  | _ => .pubVal

def parseSpecStr (s : String) : FnSecretSpec :=
  let parts := (s.splitOn ",").map parseArgSpec
  { rdi := parts[0]?.getD .pubVal,
    rsi := parts[1]?.getD .pubVal,
    rdx := parts[2]?.getD .pubVal,
    rcx := parts[3]?.getD .pubVal,
    r8  := parts[4]?.getD .pubVal,
    r9  := parts[5]?.getD .pubVal }

/-- Default audit suite for Silo's `SecpCt`: `(symbolSuffix, roleTag, specStr)`.
    `roleTag` is `"ct"` for functions required to be secret-independent, or `"control"`
    for functions documented for public inputs only (`Fe.same`, `Point.mulPublic`, `sign` wrapper). -/
def defaultAuditSuite : List (String × String × String) :=
  [ ("SecpCt_Fe_add", "ct", "fe,fe"),
    ("SecpCt_Fe_sub", "ct", "fe,fe"),
    ("SecpCt_Fe_mul", "ct", "fe,fe"),
    ("SecpCt_Fe_neg", "ct", "fe"),
    ("SecpCt_Fe_choose", "ct", "sec,fe,fe"),
    ("SecpCt_Fe_isZero", "ct", "fe"),
    ("SecpCt_Fe_isOdd", "ct", "fe"),
    ("SecpCt_Fe_bytes", "ct", "fe"),
    ("SecpCt_Fe_power", "ct", "fe,pub,pub,pub,pub"),
    ("SecpCt_Sc_add", "ct", "sc,sc"),
    ("SecpCt_Sc_mul", "ct", "sc,sc"),
    ("SecpCt_Sc_neg", "ct", "sc"),
    ("SecpCt_Sc_negIf", "ct", "sec,sc"),
    ("SecpCt_Sc_isZero", "ct", "sc"),
    ("SecpCt_Sc_ofBytes", "ct", "sbytes"),
    ("SecpCt_Sc_bytes", "ct", "sc"),
    ("SecpCt_Sc_isKey", "ct", "sbytes"),
    ("SecpCt_Point_add", "ct", "point,point"),
    ("SecpCt_Point_double", "ct", "point"),
    ("SecpCt_Point_choose", "ct", "sec,point,point"),
    ("SecpCt_Point_neg", "ct", "point"),
    ("SecpCt_Point_affine", "ct", "point"),
    ("SecpCt_Point_mulGenerator", "ct", "sc"),
    ("SecpCt_publicRaw", "ct", "sbytes"),
    ("SecpCt_signRaw", "ct", "sbytes,pub,sbytes"),
    ("SecpCt_addRaw", "ct", "sbytes,sbytes"),
    ("SecpCt_Ecdsa_signRaw", "ct", "sbytes,pub,sbytes"),
    -- Controls: documented as branching on public inputs only
    ("SecpCt_Fe_same", "control", "fe,fe"),
    ("SecpCt_Sc_same", "control", "sc,sc"),
    ("SecpCt_Point_mulPublic", "control", "sc,point") ]

def leakStr : Leak → String
  | .secretBranch pc lbl => s!"secretBranch(pc={pc},lbl={lbl})"
  | .secretTarget pc => s!"secretTarget(pc={pc})"
  | .secretAddr pc => s!"secretAddr(pc={pc})"
  | .secretVarTime pc op => s!"secretVarTime(pc={pc},op={reprStr op})"

def unknownStr : Unknown → String
  | .untrackedSecretStore pc => s!"untrackedSecretStore(pc={pc})"
  | .headerSecretStore pc => s!"headerSecretStore(pc={pc})"
  | .shapeChangingStore pc => s!"shapeChangingStore(pc={pc})"
  | .unresolvedCall pc => s!"unresolvedCall(pc={pc})"

/-- Does the report match what the role demands? `ct` functions must be clean; `control`
    functions must have a leak found in them. -/
def roleSatisfied (role : String) (r : FnReport) : Bool :=
  if role == "control" then !r.leaks.isEmpty else r.isTimingClean

def formatReport (role : String) (r : FnReport) : String :=
  let verdict :=
    if !r.leaks.isEmpty then s!"LEAK({r.leaks.length})"
    else if r.incomplete then "INCOMPLETE(SSE/abort)"
    else if !r.unknowns.isEmpty then s!"UNKNOWN({r.unknowns.length})"
    else "CLEAN"
  let lks0 := if r.leaks.isEmpty then "-" else ", ".intercalate (r.leaks.map leakStr)
  let lks := if r.unknowns.isEmpty then lks0
    else lks0 ++ " | unknowns: " ++ ", ".intercalate (r.unknowns.map unknownStr)
  let callSlots := if r.liveSecretSlotsAtCall.isEmpty then "-"
    else ",".intercalate (r.liveSecretSlotsAtCall.map toString)
  let retSlots := if r.unwipedSecretSlotsAtRet.isEmpty then "-"
    else ",".intercalate (r.unwipedSecretSlotsAtRet.map toString)
  s!"{r.name} [{role}] => {verdict} | leaks: {lks} | spills: {r.secretSpillStores} | callStackSec: {callSlots} | retStackSec: {retSlots}"

def findFnIdx (prog : Lprog (Op Reg) Reg) (query : String) : Option Nat :=
  prog.findIdx? fun fd => fd.name == query || fd.name.endsWith ("_" ++ query) || fd.name.endsWith query

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "usage: secrecy-audit <file.lprog> [--fn <symbol> <arg1,arg2,...>] [--depth <n>] [--trust-unresolved-calls]"
    IO.eprintln "exit status: 0 if every [ct] function is CLEAN and every [control] function has a leak; 1 otherwise; 2 on usage or parse errors"
    return 2
  | path :: rest =>
    let text ← IO.FS.readFile path
    let some prog := (Lprog.ofText text : Option (Lprog (Op Reg) Reg))
      | IO.eprintln s!"secrecy-audit: failed to parse {path}"; return 2
    let rec parseFlags (xs : List String) (custom : List (String × String)) (depth : Nat) :
        List (String × String) × Nat :=
      match xs with
      | "--fn" :: sym :: sp :: tail => parseFlags tail (custom ++ [(sym, sp)]) depth
      | "--depth" :: d :: tail => parseFlags tail custom (d.toNat?.getD depth)
      | _ :: tail => parseFlags tail custom depth
      | [] => (custom, depth)
    let (custom, depth) := parseFlags rest [] 8
    let trust := rest.contains "--trust-unresolved-calls"
    let mkSpec (spStr : String) : FnSecretSpec :=
      { parseSpecStr spStr with trustUnresolvedCalls := trust }
    let mut failed := 0
    if !custom.isEmpty then
      for (sym, spStr) in custom do
        match findFnIdx prog sym with
        | none =>
          IO.println s!"{sym} [custom] => MISSING"
          failed := failed + 1
        | some idx =>
          let rep := checkProgFn prog idx (mkSpec spStr) depth
          IO.println (formatReport "custom" rep)
          if !roleSatisfied "custom" rep then failed := failed + 1
    else
      IO.println s!"# Secrecy & stack-residue audit of {path} ({prog.length} lifted functions, call-depth={depth}, trust-unresolved-calls={trust})"
      for (suf, role, spStr) in defaultAuditSuite do
        match prog.findIdx? (fun fd => fd.name == "lp_winnow_" ++ suf || fd.name == suf) with
        | none =>
          IO.println s!"{suf} [{role}] => MISSING"
          failed := failed + 1
        | some idx =>
          let rep := checkProgFn prog idx (mkSpec spStr) depth
          IO.println (formatReport role rep)
          if !roleSatisfied role rep then failed := failed + 1
    if failed > 0 then
      IO.eprintln s!"secrecy-audit: {failed} function(s) did not meet their role"
      return 1
    return 0
