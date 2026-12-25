import XSinV.Circuit.Eval

/-!
# Circuit-law interface: H1 and the independent S2-step premise

`H1` is an explicit hypothesis in milestone M0.  The saved Z3 UNSAT results
and the 600-gate table are evidence for it, not a Lean proof.  `S2_eq_step` is
a separate obligation: it quantifies over arbitrary guesses and outputs and is
therefore not implied by canonical-guess correctness.
-/

namespace XSinV

theorem guessPins_length : guessPins.length = 40 := by decide

/-- Pack the 40 guessed wires in the fixed `guess_bits[i]` layout. -/
def canonicalGuess (s : State) : W40 :=
  (BitVec.ofBoolListLE (guessPins.map (fun p => canonicalWires s p.wire))).cast
    (by rw [List.length_map, guessPins_length])

/-- H1 (unproved in M0): the generated 600-gate evaluation on a canonical guess
and canonical outputs agrees with the arithmetic wire valuation on all 768 wires. -/
def H1 : Prop :=
  ∀ (s : State) (w : Wire),
    evalCircuit (Out s) (canonicalGuess s) w = canonicalWires s w

/-- H1 in function form. -/
theorem evalCircuit_canonical (hH1 : H1) (s : State) :
    evalCircuit (Out s) (canonicalGuess s) = canonicalWires s := by
  funext w
  exact hH1 s w

/-- Reading back the S1_lo wire group of `canonicalWires` gives `s.lo`. -/
theorem canonicalWire_word_lo (s : State) :
    wireWord (canonicalWires s) .S1_lo = s.lo := by
  rw [wireWord, canonicalWires]
  exact wordOfBits_of_word s.lo

/-- Reading back the S1_hi wire group of `canonicalWires` gives `s.hi`. -/
theorem canonicalWire_word_hi (s : State) :
    wireWord (canonicalWires s) .S1_hi = s.hi := by
  rw [wireWord, canonicalWires]
  exact wordOfBits_of_word s.hi

/-- If circuit evaluation equals the canonical wire valuation, the recovered
S1 state is the original state. -/
theorem recovered_eq_of_eval_canonical {o : Output} {g : W40} {s : State}
    (h : evalCircuit o g = canonicalWires s) : recovered o g = s := by
  unfold recovered
  rw [h]
  dsimp only
  rw [canonicalWire_word_lo, canonicalWire_word_hi]

/-- H1 recovers the source state on its canonical guess. -/
theorem recovered_canonical (hH1 : H1) (s : State) :
    recovered (Out s) (canonicalGuess s) = s := by
  apply recovered_eq_of_eval_canonical
  exact evalCircuit_canonical hH1 s

/-- H1 makes the canonical guess pass the independent true-output verifier. -/
theorem accepts_canonical (hH1 : H1) (s : State) :
    AcceptCircuit (Out s) (canonicalGuess s) := by
  unfold AcceptCircuit
  rw [recovered_canonical hH1 s]

/-- Semantic out2 filter is a necessary condition for acceptance, provided
`S2State = Step (S1State)` holds for arbitrary guesses. -/
theorem out2SemanticOK_of_accept (hS2 : S2_eq_step) {o : Output} {g : W40}
    (hacc : AcceptCircuit o g) : Out2SemanticOK o g := by
  unfold Out2SemanticOK
  rw [hS2 o g]
  have hrec : recovered o g = S1State (evalCircuit o g) := rfl
  rw [← hrec]
  exact congrArg Prod.snd hacc

/-- The canonical guess passes the semantic out2 filter under S2=Step(S1). -/
theorem out2SemanticOK_canonical (hH1 : H1) (hS2 : S2_eq_step) (s : State) :
    Out2SemanticOK (Out s) (canonicalGuess s) :=
  out2SemanticOK_of_accept hS2 (accepts_canonical hH1 s)

end XSinV
