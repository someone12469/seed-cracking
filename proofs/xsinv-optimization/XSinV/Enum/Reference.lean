import XSinV.Circuit.Laws

/-!
# Milestone M0: exact reference-attack set theorem

`ReferenceResults o` is the set of states returned from accepted 40-bit guesses.
It is a symbolic image of all 2^40 guesses, not a kernel-evaluated enumeration.
-/

namespace XSinV

/-- States emitted by the reference attack on output pair `o`. -/
def ReferenceResults (o : Output) : State → Prop :=
  fun s => ∃ g : W40, AcceptCircuit o g ∧ recovered o g = s

/-- Same image with the *semantic* out2-only necessary filter prepended.  This
is not yet the real bit-sliced VM kernel's out2 circuit. -/
def FilteredReferenceResults (o : Output) : State → Prop :=
  fun s => ∃ g : W40, AcceptCircuit o g ∧ Out2SemanticOK o g ∧ recovered o g = s

/-- M0 reference theorem, conditional on the explicit H1 circuit-law premise. -/
theorem referenceResults_exact (hH1 : H1) (o : Output) :
    ReferenceResults o = Preimage o := by
  funext s
  apply propext
  constructor
  · rintro ⟨g, hacc, rfl⟩
    exact hacc
  · intro hs
    refine ⟨canonicalGuess s, ?_, ?_⟩
    · rw [← hs]
      exact accepts_canonical hH1 s
    · rw [← hs]
      exact recovered_canonical hH1 s

/-- Filtered variant: exactness additionally assumes the arbitrary-guess
S2=Step(S1) law.  This only justifies a *semantic* out2 predicate. -/
theorem filteredReferenceResults_exact (hH1 : H1) (hS2 : S2_eq_step) (o : Output) :
    FilteredReferenceResults o = Preimage o := by
  funext s
  apply propext
  constructor
  · rintro ⟨g, hacc, _, rfl⟩
    exact hacc
  · intro hs
    refine ⟨canonicalGuess s, ?_, ?_, ?_⟩
    · rw [← hs]
      exact accepts_canonical hH1 s
    · rw [← hs]
      exact out2SemanticOK_canonical hH1 hS2 s
    · rw [← hs]
      exact recovered_canonical hH1 s

end XSinV
