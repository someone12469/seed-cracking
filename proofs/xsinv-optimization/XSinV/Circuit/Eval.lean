import XSinV.Circuit.Data

/-!
# Evaluation of the generated cutset circuit

The initial valuation fixes the 128 output bits and then the 40 guessed wires
from the little-endian bits of `g`.  Every other wire starts at `false` and is
subsequently defined by the 600 ordered gates.
-/

namespace XSinV

def setWire (v : Valuation) (w : Wire) (b : Bool) : Valuation :=
  fun x => if x = w then b else v x

/-- Initial values of the 128 fixed output wires; all other wires start false. -/
def outputSeed (o : Output) : Valuation :=
  fun w =>
    match w.1 with
    | .S1_out => o.1.getLsbD w.2.val
    | .S2_out => o.2.getLsbD w.2.val
    | _ => false

/-- Set the 40 guess pins from the bits of `g`, in pin order 0..39. -/
def initialValuation (o : Output) (g : W40) : Valuation :=
  guessPins.foldl
    (fun v p => setWire v p.wire (g.getLsbD p.bit.val))
    (outputSeed o)

/-- Deterministic ordered evaluation of all 600 gates. -/
def evalCircuit (o : Output) (g : W40) : Valuation :=
  runGates CutsetCircuit (initialValuation o g)

/-- State read back from the S1_lo and S1_hi wires after circuit evaluation. -/
def recovered (o : Output) (g : W40) : State :=
  let v := evalCircuit o g
  { lo := wireWord v .S1_lo
    hi := wireWord v .S1_hi }

/-- Ideal semantic true-output acceptance predicate: independently recompute
`Out`.  This predicate does **not** include the 40 generated `carryChecks`
(`checksHold carryChecks (evalCircuit o g)`) nor the literal harness preflight
or control-flow.  The reference set theorems therefore concern the ideal
truth-verifier state image, not literal reference-runner accepted-guess
control-flow. -/
def AcceptCircuit (o : Output) (g : W40) : Prop :=
  Out (recovered o g) = o

/-- S1 state wires of an arbitrary circuit valuation. -/
def S1State (v : Valuation) : State :=
  { lo := wireWord v .S1_lo
    hi := wireWord v .S1_hi }

/-- S2 state wires of an arbitrary circuit valuation. -/
def S2State (v : Valuation) : State :=
  { lo := wireWord v .S2_lo
    hi := wireWord v .S2_hi }

/-- Saved predicate-Z3 obligation: for *arbitrary* guesses and outputs the S2
state wires are the state transition of the S1 state wires.  This is stronger
than correctness on canonical guesses and is the missing premise behind the
real out2-only hot filter. -/
def S2_eq_step : Prop :=
  ∀ (o : Output) (g : W40), S2State (evalCircuit o g) = Step (S1State (evalCircuit o g))

/-- Semantic out2 predicate.  This is a proxy for, not a refinement proof of,
the bit-sliced out2 circuit in the optimized VM kernel. -/
def Out2SemanticOK (o : Output) (g : W40) : Prop :=
  Rnd (S2State (evalCircuit o g)) = o.2

end XSinV
