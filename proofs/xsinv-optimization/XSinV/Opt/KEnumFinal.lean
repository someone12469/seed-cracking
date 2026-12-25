import XSinV.Opt.KEnumTable

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# Final K enumeration statements: fibre cardinality and VP image

This module records two consequences of the enumeration work:
* every fixed `(type, normalized coordinate)` fibre in `W40` has exactly
  `2^24` guesses;
* the actual literal VP base/block/lane/delta enumeration image is a
  type-dependent XOR shift of the raw `KPredAt` set (not literally equal to it).
-/

namespace XSinV.Opt

def fiberList (o : Output) (t : KType) (z : Z10) : List W40 :=
  (productList (List.finRange 32768) (List.finRange 512)).map
    (fun q => enumFixed o t q.1.val q.2.val z)

theorem fiberList_nodup (o : Output) (t : KType) (z : Z10) :
    (fiberList o t z).Nodup := by
  unfold fiberList
  apply nodup_map_of_injective_on
  · exact productList_nodup _ _ (List.nodup_finRange _) (List.nodup_finRange _)
  · intro a ha b hb hab
    have hinj := enumFixed_injective o t t a.1.val b.1.val a.2.val b.2.val z z
      (by have := a.1.isLt; simp)
      (by have := b.1.isLt; simp)
      (by have := a.2.isLt; simp)
      (by have := b.2.isLt; simp)
      hab
    rcases hinj with ⟨_, hxb, hlane, _⟩
    exact Prod.ext (Fin.ext hxb) (Fin.ext hlane)

theorem mem_fiberList_iff (o : Output) (t : KType) (z : Z10) (g : W40) :
    g ∈ fiberList o t z ↔ typeOf o g = t ∧ zOf g = z := by
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    exact ⟨typeOf_enumFixed _ _ _ _ _, zOf_enumFixed _ _ _ _ _⟩
  · rintro ⟨ht, hz⟩
    obtain ⟨t', xb, lane, z', hxb, hlane, hg⟩ := enumFixed_surjective o g
    have ht' : t' = t := by
      rw [← hg, typeOf_enumFixed] at ht
      exact ht
    have hz' : z' = z := by
      rw [← hg, zOf_enumFixed] at hz
      exact hz
    subst ht'
    subst hz'
    apply List.mem_map.mpr
    refine ⟨(⟨xb, hxb⟩, ⟨lane, hlane⟩), ?_, by simpa using hg⟩
    rw [mem_productList]
    simp

theorem fiberList_length (o : Output) (t : KType) (z : Z10) :
    (fiberList o t z).length = 2 ^ 24 := by
  unfold fiberList
  rw [List.length_map, length_productList]
  simp

theorem fixedFiber_exact_card (o : Output) (t : KType) (z : Z10) :
    ExactCard (fun g => typeOf o g = t ∧ zOf g = z) (2 ^ 24) := by
  refine ⟨fiberList o t z, fiberList_nodup o t z, ?_, fiberList_length o t z⟩
  intro g
  exact mem_fiberList_iff o t z g

/-- The literal VP base (64), block basis (15), lane basis (9), and K-point
delta words enumerate the following set of candidate guesses. -/
def VPBaseEnum (o : Output) : W40 → Prop :=
  fun g =>
    ∃ (t : Fin 64) (xb : Fin 32768) (k : Fin 512) (z : Z10),
      KPred (KType.ofNat t.val) z = true ∧
      g = baseActual o t ^^^ blockPart xb.val ^^^
        laneOffset KLaneBasis k ^^^ deltaOfZ z

theorem vpBaseEnum_eq_shifted (o : Output) :
    VPBaseEnum o = fun g =>
      ∃ g0 : W40, KPredAt o g0 ∧
        g = g0 ^^^ deltaOfZ (baseZ (typeOf o g0)) := by
  funext g
  apply propext
  constructor
  · rintro ⟨t, xb, k, z, hK, rfl⟩
    let g0 := enumFixed o (KType.ofNat t.val) xb.val k.val z
    have htype : typeOf o g0 = KType.ofNat t.val := typeOf_enumFixed _ _ _ _ _
    refine ⟨g0, ?_, ?_⟩
    · unfold KPredAt
      rw [htype, zOf_enumFixed]
      exact hK
    · rw [htype]
      exact tableCandidate_eq_shift o t xb.val k z
  · rintro ⟨g0, hK0, rfl⟩
    unfold KPredAt at hK0
    obtain ⟨t, xb, lane, z, hxb, hlane, hg0⟩ := enumFixed_surjective o g0
    have hK : KPred t z = true := by
      rw [← hg0, typeOf_enumFixed, zOf_enumFixed] at hK0
      exact hK0
    let tfin : Fin 64 := ktypeFin t
    let k : Fin 512 := ⟨lane, hlane⟩
    refine ⟨tfin, ⟨xb, by simpa using hxb⟩, k, z, ?_, ?_⟩
    · have hfin : KType.ofNat tfin.val = t := by
        simpa [tfin, ktypeFin] using ofNat_ktypeEncode t
      rwa [hfin]
    · have htype : typeOf o g0 = KType.ofNat tfin.val := by
        rw [← hg0, typeOf_enumFixed]
        simpa [tfin, ktypeFin] using (ofNat_ktypeEncode t).symm
      have hfin : KType.ofNat tfin.val = t := by
        simpa [tfin, ktypeFin] using ofNat_ktypeEncode t
      have hcand := tableCandidate_eq_shift o tfin xb k z
      rw [hfin] at hcand
      rw [hg0] at hcand
      rw [htype, hfin]
      exact hcand.symm

/-- A concrete literal VP-table candidate for the zero output pair.
The literal image contains it, but the raw `KPredAt` normal form does not. -/
theorem vp_table_literal_mismatch :
    VPBaseEnum (0#64, 0#64) (0x200000000#40) ∧
      ¬ KPredAt (0#64, 0#64) (0x200000000#40) := by
  constructor
  · refine ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, 0#10, ?_, ?_⟩
    · decide
    · decide
  · unfold KPredAt
    decide

end XSinV.Opt
