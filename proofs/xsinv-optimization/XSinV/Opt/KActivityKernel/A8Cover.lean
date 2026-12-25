import XSinV.Opt.KActivityKernel.G6Closure
import XSinV.Opt.KActivityKernel.A8CoverData

/-!
# Atom-4 cover-conditioned GF(2) closure validator

Same validator design as the atom-6 cover closure, with the two-wire cover
`{S1_hi[31], S1_hi[48]}`.  All facts and supports are re-checked by small
kernel `decide` theorems; the semantic soundness proof is in `A8CoverSem.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

def a8CoverFactOK (f : ClosureFact) : Bool :=
  (f.cons == false) &&
    ((f.row == bitOfWire (wire .S1_lo ⟨33, by decide⟩)) ||
      (f.row == bitOfWire (wire .S1_hi ⟨32, by decide⟩)))

def a8PinFactOK (f : ClosureFact) : Bool :=
  match guessPins[f.aux]? with
  | none => false
  | some p =>
      (f.cons == (atom 8).getLsbD p.bit.val) && (f.row == bitOfWire p.wire)

def a8ValidFact (facts : List ClosureFact) (f : ClosureFact) : Bool :=
  if f.tag = 0 then gateFactOK f
  else if f.tag = 1 then outFactOK f
  else if f.tag = 2 then a8PinFactOK f
  else if f.tag = 3 then a8CoverFactOK f
  else if f.tag = 4 then propFactOK facts f
  else false

def a8ChunkOK (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun j =>
    match a8Facts[lo + j]? with
    | some f => a8ValidFact a8Facts f
    | none => false)

set_option maxRecDepth 1000000 in
theorem a8Chunk0 : a8ChunkOK 0 100 = true := by decide
set_option maxRecDepth 1000000 in
theorem a8Chunk1 : a8ChunkOK 100 200 = true := by decide
set_option maxRecDepth 1000000 in
theorem a8Chunk2 : a8ChunkOK 200 300 = true := by decide
set_option maxRecDepth 1000000 in
theorem a8Chunk3 : a8ChunkOK 300 400 = true := by decide
set_option maxRecDepth 1000000 in
theorem a8Chunk4 : a8ChunkOK 400 500 = true := by decide
set_option maxRecDepth 1000000 in
theorem a8Chunk5 : a8ChunkOK 500 600 = true := by decide
set_option maxRecDepth 1000000 in
theorem a8Chunk6 : a8ChunkOK 600 657 = true := by decide

def a8StateCheck : Bool :=
  (a8StateSupports.length == 128) &&
    (List.finRange 128).all (fun i =>
      supOK a8Facts (a8StateSupports.getD i.val [])
        (bitOfWire (stateWireAt i.val i.isLt)) false)

set_option maxRecDepth 1000000 in
theorem a8StateCheck_true : a8StateCheck = true := by decide

def a8OrderCheck : Bool :=
  (List.range a8Facts.length).all (fun i =>
    match a8Facts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

set_option maxRecDepth 1000000 in
theorem a8OrderCheck_true : a8OrderCheck = true := by decide

end XSinV.Opt.KActivityKernel
