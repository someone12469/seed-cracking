import XSinV.Opt.KActivityKernel.G6Closure
import XSinV.Opt.KActivityKernel.A4CoverData

/-!
# Atom-4 cover-conditioned GF(2) closure validator

Same validator design as the atom-6 cover closure, with the two-wire cover
`{S1_hi[31], S1_hi[48]}`.  All facts and supports are re-checked by small
kernel `decide` theorems; the semantic soundness proof is in `A4CoverSem.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

def a4CoverFactOK (f : ClosureFact) : Bool :=
  (f.cons == false) &&
    ((f.row == bitOfWire (wire .S1_hi ⟨31, by decide⟩)) ||
      (f.row == bitOfWire (wire .S1_hi ⟨48, by decide⟩)))

def a4PinFactOK (f : ClosureFact) : Bool :=
  match guessPins[f.aux]? with
  | none => false
  | some p =>
      (f.cons == (atom 4).getLsbD p.bit.val) && (f.row == bitOfWire p.wire)

def a4ValidFact (facts : List ClosureFact) (f : ClosureFact) : Bool :=
  if f.tag = 0 then gateFactOK f
  else if f.tag = 1 then outFactOK f
  else if f.tag = 2 then a4PinFactOK f
  else if f.tag = 3 then a4CoverFactOK f
  else if f.tag = 4 then propFactOK facts f
  else false

def a4ChunkOK (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun j =>
    match a4Facts[lo + j]? with
    | some f => a4ValidFact a4Facts f
    | none => false)

set_option maxRecDepth 1000000 in
theorem a4Chunk0 : a4ChunkOK 0 100 = true := by decide
set_option maxRecDepth 1000000 in
theorem a4Chunk1 : a4ChunkOK 100 200 = true := by decide
set_option maxRecDepth 1000000 in
theorem a4Chunk2 : a4ChunkOK 200 300 = true := by decide
set_option maxRecDepth 1000000 in
theorem a4Chunk3 : a4ChunkOK 300 400 = true := by decide
set_option maxRecDepth 1000000 in
theorem a4Chunk4 : a4ChunkOK 400 500 = true := by decide
set_option maxRecDepth 1000000 in
theorem a4Chunk5 : a4ChunkOK 500 600 = true := by decide
set_option maxRecDepth 1000000 in
theorem a4Chunk6 : a4ChunkOK 600 660 = true := by decide

def a4StateCheck : Bool :=
  (a4StateSupports.length == 128) &&
    (List.finRange 128).all (fun i =>
      supOK a4Facts (a4StateSupports.getD i.val [])
        (bitOfWire (stateWireAt i.val i.isLt)) false)

set_option maxRecDepth 1000000 in
theorem a4StateCheck_true : a4StateCheck = true := by decide

def a4OrderCheck : Bool :=
  (List.range a4Facts.length).all (fun i =>
    match a4Facts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

set_option maxRecDepth 1000000 in
theorem a4OrderCheck_true : a4OrderCheck = true := by decide

end XSinV.Opt.KActivityKernel
