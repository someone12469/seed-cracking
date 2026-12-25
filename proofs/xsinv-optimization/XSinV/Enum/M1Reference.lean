import XSinV.Enum.Reference
import XSinV.Circuit.S2Law

/-!
# Unconditional reference theorem (milestone M1)

`H1_holds` is proved in `XSinV.Circuit.M1`; the set theorem below no longer
carries the circuit-law hypothesis.  The semantic out2-filter variant still
carries the separate arbitrary-guess `S2_eq_step` premise; it is not a theorem
about the real bit-sliced VM filter.

All set theorems in this file use `AcceptCircuit o g := Out (recovered o g) = o`.
That predicate omits the 40 `carryChecks` and the literal harness preflight, so
these are statements about the ideal truth-verifier state image, not the
literal reference-runner accepted-guess control-flow.  A literal claim needs
the augmented predicate and a canonical-carries proof (see
`reports/xsinv-lean-m1.md` Section 0.1).
-/

namespace XSinV

/-- Unconditional M1 theorem for the ideal truth-verifier acceptance predicate:
guesses passing `AcceptCircuit` recover exactly all preimage states.  Omits
`carryChecks` and harness preflight. -/
theorem referenceResults_exact_unconditional (o : Output) :
    ReferenceResults o = Preimage o :=
  referenceResults_exact H1_holds o

/-- Semantic out2-filter variant; still conditional on the separate `S2_eq_step` law. -/
theorem filteredReferenceResults_exact_unconditional (hS2 : S2_eq_step) (o : Output) :
    FilteredReferenceResults o = Preimage o :=
  filteredReferenceResults_exact H1_holds hS2 o

/-- Semantic out2-filter exactness with both M1 laws discharged.  This is still
only the semantic proxy `Out2SemanticOK`, not the actual bit-sliced VM filter,
and inherits the ideal `AcceptCircuit` scope (no carry checks/preflight). -/
theorem filteredReferenceResults_exact_proved (o : Output) :
    FilteredReferenceResults o = Preimage o :=
  filteredReferenceResults_exact H1_holds S2_eq_step_holds o

/-- H1 alone already makes every canonical guess accepted by the true verifier. -/
theorem accepts_canonical_unconditional (s : State) :
    AcceptCircuit (Out s) (canonicalGuess s) :=
  accepts_canonical H1_holds s

end XSinV
