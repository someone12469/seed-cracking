import XSinV.Opt.KCover
import XSinV.Opt.CanonicalA0
import XSinV.Circuit.H1Kernel

/-!
# K cover with kernel-proved H1 and canonical A0

`XSinV.H1_holds_kernel` and `XSinV.Opt.canonicalA0` remove the two
arithmetic premises `H1` and `CanonicalA0` from the abstract K-cover
theorems of `XSinV.Opt.KCover`.  The remaining premise is exactly the
seven-clause activity interface `KActivityLaws` (quantified over every
output).  No LD, C2E, L1, G3 or T-table fact is introduced here.
-/

namespace XSinV.Opt

open XSinV

theorem K_cover_kernelArithmetic (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Out s = o) :
    ∃ g : W40, KPredAt o g ∧ AcceptCircuit o g :=
  K_cover (hH1 := H1_holds_kernel) (hA0 := canonicalA0) hAct hs

theorem K_cover_recovered_kernelArithmetic (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Out s = o) :
    ∃ g : W40, KPredAt o g ∧ recovered o g = s :=
  K_cover_recovered (hH1 := H1_holds_kernel) (hA0 := canonicalA0) hAct hs

theorem K_cover_preimage_kernelArithmetic (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Preimage o s) :
    ∃ g : W40, KPredAt o g ∧ Preimage o (recovered o g) :=
  K_cover_preimage (hH1 := H1_holds_kernel) (hA0 := canonicalA0) hAct hs

theorem accepts_canonical_kernel (s : State) :
    AcceptCircuit (Out s) (canonicalGuess s) :=
  accepts_canonical H1_holds_kernel s

theorem recovered_canonical_kernel (s : State) :
    recovered (Out s) (canonicalGuess s) = s :=
  recovered_canonical H1_holds_kernel s

end XSinV.Opt
