import XSinV.Opt.KEnum
import XSinV.Opt.K32

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Facts about the literal VP tables

`VP_SIZE` is the previously proved count table; the prefix sums and every
`VP_DELTA` slice are checked by finite kernel reduction against `KPred` and
`deltaOfZ`.  The actual enumeration map is then shown to be the corrected map
with a row/type-dependent atom shift.
-/

namespace XSinV.Opt

def vpSize (t : Nat) : Nat := vpSizeList.getD t 0
def vpOff (t : Nat) : Nat := vpOffList.getD t 0
def vpDeltaAt (i : Nat) : W40 := vpDeltaList.getD i 0#40
def vpBaseAt (i : Nat) : W40 := vpBaseList.getD i 0#40

theorem vpSizeList_eq : vpSizeList = kExpectedSizes := by decide
theorem vpSizeList_sum : vpSizeList.sum = 13824 := by
  rw [vpSizeList_eq]
  exact K_table_sum
theorem vpOff_prefix : ∀ t : Fin 65,
    vpOffList.getD t.val 0 = (vpSizeList.take t.val).sum := by
  decide
theorem vpDeltaList_length : vpDeltaList.length = 13824 := by decide
theorem vpBaseList_length : vpBaseList.length = 64 := by decide
theorem vpBlockBasis_length : vpBlockBasisList.length = 15 := by decide
theorem vpLaneBasis_length : vpLaneBasisList.length = 9 := by decide

def expectedDeltaSlice (t : KType) : List W40 :=
  (List.finRange 1024).filterMap (fun y =>
    if KPred t (BitVec.ofNat 10 y.val) then
      some (deltaOfZ (BitVec.ofNat 10 y.val))
    else none)

theorem vpDelta_slices_0 : ∀ t : Fin 64, t.val < 8 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_1 : ∀ t : Fin 64, 8 * 1 ≤ t.val ∧ t.val < 8 * 2 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_2 : ∀ t : Fin 64, 8 * 2 ≤ t.val ∧ t.val < 8 * 3 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_3 : ∀ t : Fin 64, 8 * 3 ≤ t.val ∧ t.val < 8 * 4 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_4 : ∀ t : Fin 64, 8 * 4 ≤ t.val ∧ t.val < 8 * 5 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_5 : ∀ t : Fin 64, 8 * 5 ≤ t.val ∧ t.val < 8 * 6 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_6 : ∀ t : Fin 64, 8 * 6 ≤ t.val ∧ t.val < 8 * 7 →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_7 : ∀ t : Fin 64, 56 ≤ t.val →
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) = expectedDeltaSlice (KType.ofNat t.val) := by
  decide

theorem vpDelta_slices_all : ∀ t : Fin 64,
    (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val) =
      expectedDeltaSlice (KType.ofNat t.val) := by
  intro t
  by_cases h0 : t.val < 8
  · exact vpDelta_slices_0 t h0
  · by_cases h1 : t.val < 16
    · exact vpDelta_slices_1 t (by omega)
    · by_cases h2 : t.val < 24
      · exact vpDelta_slices_2 t (by omega)
      · by_cases h3 : t.val < 32
        · exact vpDelta_slices_3 t (by omega)
        · by_cases h4 : t.val < 40
          · exact vpDelta_slices_4 t (by omega)
          · by_cases h5 : t.val < 48
            · exact vpDelta_slices_5 t (by omega)
            · by_cases h6 : t.val < 56
              · exact vpDelta_slices_6 t (by omega)
              · exact vpDelta_slices_7 t (by omega)

end XSinV.Opt
