import XSinV.Opt.KActivityKernel.A4ExactKernel
import XSinV.Opt.KActivityKernel.G0ExactKernel
import XSinV.Opt.KActivityKernel.G1ExactKernel
import XSinV.Opt.KActivityKernel.G6ExactKernel
import XSinV.Opt.KActivityKernel.A8ExactFinal
import XSinV.Opt.KActivityKernel.G5G9ExactKernel
import XSinV.Opt.KActivityKernel.G2G7Law

/-!
# KActivityLaws with every field kernel-only

This final assembly replaces each field of `KActivityLaws` by its kernel-only
proof: G0 via `G0_exact_kernel_typeOf`, G1 via `G1_exact_kernel`, G4 via
`G4_exact_kernel_compat`, the coupled 5/9 field via `G59_law_kernel`, the
coupled 2/7 field via `KActivityLaws_g27_kernel`, G6 via
`G6_exact_kernel_compat`, and G8 via `G8_exact_kernel_compat`.  No activity
`bv_decide` native axiom remains in the resulting theorem's closure; it should
be exactly the three standard Lean axioms.
-/

namespace XSinV.Opt

open XSinV

theorem KActivityLaws_holds_kernelZero (o : Output) : KActivityLaws o := by
  refine
    { g0 := ?_
      g6 := ?_
      g4 := ?_
      g59 := ?_
      g27 := ?_
      g8 := ?_
      g1 := ?_ }
  · intro g
    exact KActivityKernel.G0_exact_kernel_typeOf o g
  · intro g
    have h := KActivityKernel.G6_exact_kernel_compat o g
    rw [h]
    simp [typeOf, cLinBit, evalCircuit_out1]
  · intro g
    exact KActivityKernel.G4_exact_kernel_compat o g
  · intro g
    exact KActivityKernel.G59_law_kernel o g
  · intro g
    exact KActivityKernel.KActivityLaws_g27_kernel o g
  · intro g
    exact KActivityKernel.G8_exact_kernel_compat o g
  · intro g
    rw [KActivityKernel.G1_exact_kernel o g]
    have hz6 : GetBit (zOf g) 6 = q2Bit g := by
      unfold GetBit
      exact zOf_get6 g
    have hz8 : GetBit (zOf g) 8 = q1Bit g := by
      unfold GetBit
      exact zOf_get8 g
    rw [← hz6, ← hz8]

theorem KActivityLaws_all_kernelZero : ∀ o : Output, KActivityLaws o :=
  KActivityLaws_holds_kernelZero

end XSinV.Opt
