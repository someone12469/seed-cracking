import XSinV.Spec

/-!
# Cutset circuit schema and deterministic semantics

There are 12 wire groups of 64 bits = 768 wires.  The 600 generated gates
assign only non-input wires; the initial valuation is fixed by the 40 guess pins
and the 128 output bits.  The 40 carry checks are represented separately and
are not part of the reference acceptance predicate (the reference recomputes
`Out`).
-/

namespace XSinV

inductive WireGroup
  | S1_lo | S1_hi | S1_ca | S1_is | S1_cb | S1_out
  | S2_lo | S2_hi | S2_ca | S2_is | S2_cb | S2_out
deriving DecidableEq, Repr, BEq

abbrev Wire := WireGroup × Fin 64
abbrev Valuation := Wire → Bool

/-- Constructor helper used by the generated data. -/
def wire (g : WireGroup) (i : Fin 64) : Wire := (g, i)

/-- Read one 64-bit wire group from a valuation. -/
def wireWord (v : Valuation) (group : WireGroup) : W64 :=
  wordOfBits (fun i => v (group, i))

/-- Canonical arithmetic value of all 768 cutset wires for a state. -/
def canonicalWires (s : State) : Valuation :=
  let t := s.lo ^^^ s.hi
  let lo2 := rotl s.lo 49 ^^^ t ^^^ (t <<< 21)
  let hi2 := rotl t 28
  let sum1 := s.lo + s.hi
  let rot1 := rotl sum1 17
  let out1 := rot1 + s.lo
  let ca1 := carryMask s.lo s.hi sum1
  let cb1 := carryMask rot1 s.lo out1
  let sum2 := lo2 + hi2
  let rot2 := rotl sum2 17
  let out2 := rot2 + lo2
  let ca2 := carryMask lo2 hi2 sum2
  let cb2 := carryMask rot2 lo2 out2
  fun w =>
    match w.1 with
    | .S1_lo => s.lo.getLsbD w.2.val
    | .S1_hi => s.hi.getLsbD w.2.val
    | .S1_ca => ca1.getLsbD w.2.val
    | .S1_is => sum1.getLsbD w.2.val
    | .S1_cb => cb1.getLsbD w.2.val
    | .S1_out => out1.getLsbD w.2.val
    | .S2_lo => lo2.getLsbD w.2.val
    | .S2_hi => hi2.getLsbD w.2.val
    | .S2_ca => ca2.getLsbD w.2.val
    | .S2_is => sum2.getLsbD w.2.val
    | .S2_cb => cb2.getLsbD w.2.val
    | .S2_out => out2.getLsbD w.2.val

/-- Boolean majority used by the 216 generated carry gates and 40 checks. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- The four RHS forms present in the frozen 600-statement circuit. -/
inductive GateOp
  | xor (xs : List Wire)       -- XOR of all occurrences (repeats matter)
  | maj (x y z : Wire)
  | band (x y : Wire)
  | copy (x : Wire)
deriving DecidableEq, Repr

namespace GateOp

def eval (v : Valuation) : GateOp → Bool
  | .xor xs => xs.foldl (fun z w => z != v w) false
  | .maj x y z => maj3 (v x) (v y) (v z)
  | .band x y => v x && v y
  | .copy x => v x

end GateOp

structure Gate where
  lhs : Wire
  op : GateOp
deriving DecidableEq, Repr

/-- Assign one wire, preserving all other wires. -/
def Gate.apply (v : Valuation) (g : Gate) : Valuation :=
  fun w => if w = g.lhs then g.op.eval v else v w

/-- Ordered deterministic fold: each gate reads the current valuation. -/
def runGates : List Gate → Valuation → Valuation
  | [], v => v
  | g :: gs, v => runGates gs (g.apply v)

theorem applyGate_lhs (v : Valuation) (g : Gate) :
    g.apply v g.lhs = g.op.eval v := by
  simp [Gate.apply]

theorem applyGate_other (v : Valuation) (g : Gate) {w : Wire} (h : w ≠ g.lhs) :
    g.apply v w = v w := by
  simp [Gate.apply, h]

theorem runGates_nil (v : Valuation) : runGates [] v = v := rfl

theorem runGates_cons (g : Gate) (gs : List Gate) (v : Valuation) :
    runGates (g :: gs) v = runGates gs (g.apply v) := rfl

/-- One of the 40 guessed cutset inputs; `bit` is the little-endian guess index. -/
structure GuessPin where
  bit : Fin 40
  wire : Wire
deriving DecidableEq, Repr

/-- A carry recurrence check `carry = majority(x,y,z)` from `carryearly4`. -/
structure CarryCheck where
  carry : Wire
  x : Wire
  y : Wire
  z : Wire
deriving DecidableEq, Repr

def CarryCheck.holds (v : Valuation) (c : CarryCheck) : Bool :=
  v c.carry == maj3 (v c.x) (v c.y) (v c.z)

def checksHold (checks : List CarryCheck) (v : Valuation) : Bool :=
  checks.all (fun c => c.holds v)

end XSinV
