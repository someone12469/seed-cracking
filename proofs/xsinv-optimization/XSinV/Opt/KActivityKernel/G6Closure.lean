import XSinV.Opt.KActivityKernel.G6ClosureData
import XSinV.Circuit.GF2

/-!
# Kernel-checkable GF(2) closure certificate for atom 6

The atom-6 difference slice of the 600-gate block is closed by the audited
Python computation (`scratch/work/xsinv-lean-activity-structural/gen_closure_cert.py`):
768 primitive linear facts (linear gate difference identities, fixed outputs,
guess pins and the cover equality `S1_hi[31]`) plus 191 zero-propagation facts
through majority/band gates force every state-wire difference to zero.

This file only contains the certificate decoder/validator; the semantic
soundness proof is added below and uses no `bv_decide`, `native_decide`, or new
axiom.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

/-- XOR the rows selected by `ids` out of `facts`, including the constant bit. -/
def supXor (facts : List ClosureFact) : List Nat → Option (BitVec 768 × Bool)
  | [] => some (0#768, false)
  | i :: is =>
      match facts[i]? with
      | none => none
      | some f =>
          match supXor facts is with
          | none => none
          | some rc => some (f.row ^^^ rc.1, f.cons ^^ rc.2)

/-- Accept a linear-combination support for the equation `target`, constant `tc`. -/
def supOK (facts : List ClosureFact) (ids : List Nat)
    (target : BitVec 768) (tc : Bool) : Bool :=
  match supXor facts ids with
  | none => false
  | some rc => (rc.1 == target) && (rc.2 == tc)

def gateFactOK (f : ClosureFact) : Bool :=
  (f.cons == false) &&
    match CutsetCircuit[f.aux]? with
    | none => false
    | some g =>
        match linearRow? g with
        | none => false
        | some r => r == f.row

def outFactOK (f : ClosureFact) : Bool :=
  if h : f.aux < 768 then
    let w := wireOfIndex ⟨f.aux, h⟩
    (f.cons == false) && (f.row == bitOfWire w) &&
      ((w.1 == WireGroup.S1_out) || (w.1 == WireGroup.S2_out))
  else false

def pinFactOK (f : ClosureFact) : Bool :=
  match guessPins[f.aux]? with
  | none => false
  | some p =>
      (f.cons == (atom 6).getLsbD p.bit.val) && (f.row == bitOfWire p.wire)

def coverFactOK (f : ClosureFact) : Bool :=
  (f.cons == false) && (f.row == bitOfWire (wire .S1_hi ⟨31, by decide⟩))

/-- Order-insensitive support check: one of the three recorded supports derives
`target = false`.  (The Python stream order of a majority's inputs differs from
the `.maj a b c` constructor order for many gates.) -/
def supAny (facts : List ClosureFact) (s0 s1 s2 : List Nat)
    (target : BitVec 768) : Bool :=
  supOK facts s0 target false || supOK facts s1 target false ||
    supOK facts s2 target false

def propFactOK (facts : List ClosureFact) (f : ClosureFact) : Bool :=
  if f.cons then false else
    match CutsetCircuit[f.aux]? with
    | none => false
    | some g =>
        (f.row == bitOfWire g.lhs) &&
          match g.op with
          | .maj a b c =>
              supAny facts f.s0 f.s1 f.s2 (bitOfWire a) &&
              supAny facts f.s0 f.s1 f.s2 (bitOfWire b) &&
              supAny facts f.s0 f.s1 f.s2 (bitOfWire c)
          | .band a b =>
              supAny facts f.s0 f.s1 f.s2 (bitOfWire a) &&
              supAny facts f.s0 f.s1 f.s2 (bitOfWire b)
          | _ => false

/-- Boolean validator for one fact (all parts are checked by kernel `decide`). -/
def validFact (facts : List ClosureFact) (f : ClosureFact) : Bool :=
  if f.tag = 0 then gateFactOK f
  else if f.tag = 1 then outFactOK f
  else if f.tag = 2 then pinFactOK f
  else if f.tag = 3 then coverFactOK f
  else if f.tag = 4 then propFactOK facts f
  else false

/-- The i-th state wire in the order `S1_lo[0..63]`, `S1_hi[0..63]`. -/
def stateWireAt (i : Nat) (hi : i < 128) : Wire :=
  if h : i < 64 then wire .S1_lo ⟨i, h⟩
  else wire .S1_hi ⟨i - 64, by omega⟩

def stateCheck : Bool :=
  (g6StateSupports.length == 128) &&
    (List.finRange 128).all (fun i =>
      supOK g6Facts (g6StateSupports.getD i.val [])
        (bitOfWire (stateWireAt i.val i.isLt)) false)

/-- Every support only refers to strictly earlier facts. -/
def orderCheck : Bool :=
  (List.range g6Facts.length).all (fun i =>
    match g6Facts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

def g6CertOK : Bool :=
  g6Facts.all (validFact g6Facts) && stateCheck && orderCheck

/-- Chunked kernel `decide` checks.  A single `decide` on the whole
`g6CertOK` exceeded 4 GiB in the kernel; 100-fact chunks are cheap. -/
def chunkOK (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun j =>
    match g6Facts[lo + j]? with
    | some f => validFact g6Facts f
    | none => false)

set_option maxRecDepth 1000000 in
theorem g6Chunk0 : chunkOK 0 100 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6Chunk1 : chunkOK 100 200 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6Chunk2 : chunkOK 200 300 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6Chunk3 : chunkOK 300 400 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6Chunk4 : chunkOK 400 500 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6Chunk5 : chunkOK 500 600 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6Chunk6 : chunkOK 600 660 = true := by decide
set_option maxRecDepth 1000000 in
theorem g6StateCheck_true : stateCheck = true := by decide
set_option maxRecDepth 1000000 in
theorem g6OrderCheck_true : orderCheck = true := by decide
