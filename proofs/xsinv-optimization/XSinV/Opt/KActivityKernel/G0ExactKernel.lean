import XSinV.Opt.KActivityKernel.G0Coverage
import XSinV.Opt.KActivityKernel.G0Frontier

/-!
# Kernel-only proof of the atom-0 activity law

This file assembles the two halves of `G o g 0 = q3Bit g`:

* `g0_q3_one` (in `G0Coverage.lean`): `q3 = true → G0`, by the finite
  carry-ripple case analysis.  The candidate difference vector is zero on all
  state wires and is verified gate by gate with kernel `decide` certificates.
* `g0_S1_hi6_diff` (in `G0Frontier.lean`): `d(S1_hi[6]) = q3 xor true`.
  Hence `q3 = false` forces a state-wire difference, so flipping atom 0 cannot
  preserve the recovered state.

No `bv_decide`, `native_decide`, `sorry` or user axiom is used; the axiom
closure is the standard three.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

/-- Exact kernel-only atom-0 activity identity. -/
theorem G0_exact_kernel (o : Output) (g : W40) :
    G o g (0 : Fin 10) = q3Bit g := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hG
    have hrec := recovered_flip_of_G hG
    have hbit := congrArg (fun s : State => s.hi.getLsbD 6) hrec
    simp only [recovered, flipGuess] at hbit
    have hd0 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom 0))
        (wire .S1_hi ⟨6, by decide⟩) = false := by
      unfold diffVal
      have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 0)) .S1_hi
        ⟨6, by decide⟩
      have h2 := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨6, by decide⟩
      simp only [wire] at h1 h2 hbit ⊢
      rw [← h1, ← h2, hbit]
      simp
    have hdiff := g0_S1_hi6_diff o g
    rw [hd0] at hdiff
    cases hq : q3Bit g <;> simp [hq] at hdiff ⊢
  · intro hq
    exact g0_q3_one o g hq

/-- The `typeOf` form of the same identity (definitionally the same RHS). -/
theorem G0_exact_kernel_typeOf (o : Output) (g : W40) :
    G o g (0 : Fin 10) = (typeOf o g).q3 :=
  G0_exact_kernel o g

end XSinV.Opt.KActivityKernel
