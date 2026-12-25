import XSinV.Opt.KActivityKernel.G2G7Coverage
import XSinV.Opt.KActivityKernel.G2G7Reverse
import XSinV.Opt.KActivityKernel.G2G7Bit36

/-!
# Kernel-only coupled law for atoms 2 and 7

Combines the three kernel-checked pieces:

* `G2_and_G7_not_both`: both cannot be true;
* `G2_or_G7_of_q4`: `q4 = true` gives at least one of them;
* `G2_implies_q4` and `G7_implies_q4`: either one forces `q4 = true`.

Hence `G2 xor G7 = q4` for every output and guess.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

theorem G2_xor_G7_eq_q4 (o : Output) (g : W40) :
    (G o g (2 : Fin 10) ^^ G o g (7 : Fin 10)) = q4Bit g := by
  cases hq : q4Bit g
  · have h2 : G o g (2 : Fin 10) = false := by
      cases h : G o g (2 : Fin 10)
      · rfl
      · exfalso
        have hq' := G2G7.G2_implies_q4 o g h
        rw [hq] at hq'
        simp at hq'
    have h7 : G o g (7 : Fin 10) = false := by
      cases h : G o g (7 : Fin 10)
      · rfl
      · exfalso
        have hq' := G2G7.G7_implies_q4 o g h
        rw [hq] at hq'
        simp at hq'
    simp [h2, h7, hq]
  · have hor := G2G7.G2_or_G7_of_q4 o g hq
    have hnot := G2_and_G7_not_both o g
    rcases hor with h2 | h7
    · have h7f : G o g (7 : Fin 10) = false := by
        cases h7b : G o g (7 : Fin 10)
        · rfl
        · exfalso
          exact hnot ⟨h2, h7b⟩
      simp [h2, h7f, hq]
    · have h2f : G o g (2 : Fin 10) = false := by
        cases h2b : G o g (2 : Fin 10)
        · rfl
        · exfalso
          exact hnot ⟨h2b, h7⟩
      simp [h2f, h7, hq]

/-- The exact `KActivityLaws.g27` field, kernel-only. -/
theorem KActivityLaws_g27_kernel (o : Output) :
    ∀ g : W40,
      (G o g (2 : Fin 10) ^^ G o g (7 : Fin 10)) = (typeOf o g).q4 := by
  intro g
  simpa [typeOf] using G2_xor_G7_eq_q4 o g

theorem KActivityLaws_g27_kernel_all : ∀ o : Output,
    ∀ g : W40,
      (G o g (2 : Fin 10) ^^ G o g (7 : Fin 10)) = (typeOf o g).q4 :=
  KActivityLaws_g27_kernel

end XSinV.Opt.KActivityKernel
