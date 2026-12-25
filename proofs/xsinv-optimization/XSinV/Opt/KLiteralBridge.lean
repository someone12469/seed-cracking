import XSinV.Opt.FinalTheorem
import XSinV.Opt.FilterRefinementDischarged
import XSinV.Opt.KActivityKernel.AssemblyKernelZero

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Literal VP-table enumeration and the K32 filter

This module closes the gap between the corrected K32 theorem and the literal
C++ K32 loop.

* `vpDeltaSlice`, `VPBaseLiteral` and `VPBaseLiteralIndex` transcribe the
  lane-less `VP_BASE/VP_HBASIS/VP_DELTA` base enumeration: the actual K loop
  forms the batch base as `VP_BASE[t ^ runtime_mask] ^ blockPart xb ^ VP_DELTA[off+k]`
  and adds the 512 lane offsets only inside the filter/verifier.
* `VPBaseLiteral_iff_shifted_KBaseCorrected` identifies this literal base set
  with the corrected lane-zero bases XOR `deltaOfZ (baseZ t)`.  The shift is
  not pointwise state-preserving; `targetGuess` constructs, from any K guess,
  another guess with the same recovered state whose shifted point is again a
  K guess.  Hence the shifted set still covers every preimage.
* `K32Results_VPBaseLiteral_eq_preimage` proves the literal-default set
  equality under `∀ o, KActivityLaws o`.  The unconditional corollary
  substitutes `KActivityLaws_all_kernelZero`, so it has no activity-native
  axioms and the same standard-only closure as the current corrected final
  theorem.

No new axiom, `sorry`, `native_decide`, or `bv_decide` call is introduced.
-/

namespace XSinV.Opt

open XSinV

/-! ## The lane-less literal VP base enumeration -/

/-- The 15-block-basis contribution used by the C++ K loop (`VP_HBASIS`). -/
-- It is definitionally `blockPart xb` from `KEnumInterface`; the alias keeps
-- the table correspondence explicit.
def vpLiteralBlock (xb : Nat) : W40 := blockPart xb

/-- One literal C++ K32 batch base (before adding a lane offset). -/
def vpLiteralBase (o : Output) (t : Fin 64) (xb : Nat) (z : Z10) : W40 :=
  baseActual o t ^^^ blockPart xb ^^^ deltaOfZ z

/-- The literal, lane-less VP base image:
`VP_BASE[t ^ runtime_mask] ^ blockPart xb ^ VP_DELTA[off[t]+k]`. -/
def VPBaseLiteral (o : Output) (g : W40) : Prop :=
  ∃ (t : Fin 64) (xb : Nat) (z : Z10),
    xb < 32768 ∧ KPred (KType.ofNat t.val) z = true ∧
      g = vpLiteralBase o t xb z

/-- The literal `VP_DELTA` slice belonging to one type index. -/
def vpDeltaSlice (t : Fin 64) : List W40 :=
  (vpDeltaList.drop (vpOff t.val)).take (vpSize t.val)

/-- Membership in the literal slice-index enumeration (before block expansion). -/
def VPBaseLiteralIndex (o : Output) (g : W40) : Prop :=
  ∃ (t : Fin 64) (xb : Nat) (d : W40),
    xb < 32768 ∧ d ∈ vpDeltaSlice t ∧
      g = baseActual o t ^^^ blockPart xb ^^^ d

/-! ## The literal delta slice is the K-filtered delta list -/

theorem vpOff_add_vpSize_le : ∀ t : Fin 64,
    vpOff t.val + vpSize t.val ≤ vpDeltaList.length := by
  decide

theorem vpOff_succ : ∀ t : Fin 64,
    vpOff (t.val + 1) = vpOff t.val + vpSize t.val := by
  decide

theorem vpDeltaAt_eq_getElem {i : Nat} (hi : i < vpDeltaList.length) :
    vpDeltaAt i = vpDeltaList[i] := by
  unfold vpDeltaAt
  exact (List.getElem_eq_getD (l := vpDeltaList) (i := i) (h := hi) (0#40)).symm

theorem vpDeltaSlice_length (t : Fin 64) :
    (vpDeltaSlice t).length = vpSize t.val := by
  unfold vpDeltaSlice
  apply List.length_take_of_le
  rw [List.length_drop]
  have h := vpOff_add_vpSize_le t
  omega

theorem getElem_vpDeltaSlice (t : Fin 64) (j : Nat)
    (hj : j < (vpDeltaSlice t).length) :
    (vpDeltaSlice t)[j] = vpDeltaAt (vpOff t.val + j) := by
  have hjsize : j < vpSize t.val := by
    rw [← vpDeltaSlice_length t]
    exact hj
  have hjlt : vpOff t.val + j < vpDeltaList.length := by
    have h := vpOff_add_vpSize_le t
    omega
  have hget : (vpDeltaSlice t)[j] = vpDeltaList[vpOff t.val + j]'(by omega) := by
    simp [vpDeltaSlice, List.getElem_take, List.getElem_drop]
  rw [hget, vpDeltaAt_eq_getElem hjlt]

theorem mem_vpDeltaSlice_iff_index (t : Fin 64) (d : W40) :
    d ∈ vpDeltaSlice t ↔
      ∃ j : Fin (vpSize t.val), vpDeltaAt (vpOff t.val + j.val) = d := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hget⟩
    have hs : i < vpSize t.val := by
      rw [← vpDeltaSlice_length t]
      exact hi
    refine ⟨⟨i, hs⟩, ?_⟩
    rw [← getElem_vpDeltaSlice t i hi]
    exact hget
  · rintro ⟨j, hval⟩
    have hj : j.val < (vpDeltaSlice t).length := by
      rw [vpDeltaSlice_length]
      exact j.isLt
    refine ⟨j.val, hj, ?_⟩
    rw [getElem_vpDeltaSlice t j.val hj, hval]

theorem mem_vpDeltaSlice_iff_exists_z (t : Fin 64) (d : W40) :
    d ∈ vpDeltaSlice t ↔
      ∃ z : Z10, KPred (KType.ofNat t.val) z = true ∧ d = deltaOfZ z := by
  rw [vpDeltaSlice, vpDelta_slices_all t]
  unfold expectedDeltaSlice
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨n, _hn, h⟩
    by_cases hk : KPred (KType.ofNat t.val) (BitVec.ofNat 10 n.val) = true
    · rw [if_pos hk] at h
      have hd : deltaOfZ (BitVec.ofNat 10 n.val) = d := Option.some.inj h
      exact ⟨BitVec.ofNat 10 n.val, hk, hd.symm⟩
    · rw [if_neg hk] at h
      cases h
  · rintro ⟨z, hk, rfl⟩
    refine ⟨⟨z.toNat, by exact z.isLt⟩, ?_, ?_⟩
    · simp [List.mem_finRange, z.isLt]
    · simp [bv10_ofNat_toNat, hk]

theorem mem_vpDeltaSlice_iff_KPred (t : Fin 64) (z : Z10) :
    deltaOfZ z ∈ vpDeltaSlice t ↔ KPred (KType.ofNat t.val) z = true := by
  rw [mem_vpDeltaSlice_iff_exists_z]
  constructor
  · rintro ⟨z', hk, hd⟩
    have hz : z' = z := deltaOfZ_injective hd.symm
    simpa [hz] using hk
  · intro hk
    exact ⟨z, hk, rfl⟩

theorem VPBaseLiteral_iff_indexed (o : Output) (g : W40) :
    VPBaseLiteral o g ↔ VPBaseLiteralIndex o g := by
  constructor
  · rintro ⟨t, xb, z, hxb, hk, rfl⟩
    exact ⟨t, xb, deltaOfZ z, hxb,
      (mem_vpDeltaSlice_iff_KPred t z).2 hk, rfl⟩
  · rintro ⟨t, xb, d, hxb, hd, rfl⟩
    rcases (mem_vpDeltaSlice_iff_exists_z t d).1 hd with ⟨z, hk, rfl⟩
    exact ⟨t, xb, z, hxb, hk, rfl⟩

/-- The exact indexed form of the C++ inner K loop (for one output pair). -/
theorem VPBaseLiteral_iff_tableIndex (o : Output) (g : W40) :
    VPBaseLiteral o g ↔
      ∃ (t : Fin 64) (xb : Nat) (j : Fin (vpSize t.val)),
        xb < 32768 ∧
          g = baseActual o t ^^^ blockPart xb ^^^
            vpDeltaAt (vpOff t.val + j.val) := by
  rw [VPBaseLiteral_iff_indexed]
  constructor
  · rintro ⟨t, xb, d, hxb, hd, hg⟩
    rcases (mem_vpDeltaSlice_iff_index t d).1 hd with ⟨j, hj⟩
    refine ⟨t, xb, j, hxb, ?_⟩
    rw [hg, hj]
  · rintro ⟨t, xb, j, hxb, hg⟩
    refine ⟨t, xb, vpDeltaAt (vpOff t.val + j.val), hxb, ?_, hg⟩
    exact (mem_vpDeltaSlice_iff_index t _).2 ⟨j, rfl⟩

/-! ## Shift identities -/

/-- The type-dependent shift induced by the literal VP base table. -/
def shiftGuess (o : Output) (g : W40) : W40 :=
  g ^^^ deltaOfZ (baseZ (typeOf o g))

theorem deltaOfZ_baseZ_eq (t : KType) :
    deltaOfZ (baseZ t) =
      (if t.q3 then atom (0 : Fin 10) else 0#40) ^^^
        (if t.q4 then atom (2 : Fin 10) else 0#40) := by
  rcases t with ⟨q0, q3, q4, C, A, D⟩
  cases q3 <;> cases q4 <;> decide +revert

theorem typeOf_shiftGuess (o : Output) (g : W40) :
    typeOf o (shiftGuess o g) = typeOf o g := by
  unfold shiftGuess
  rw [deltaOfZ_baseZ_eq, ← BitVec.xor_assoc]
  by_cases h3 : (typeOf o g).q3 = true <;>
    by_cases h4 : (typeOf o g).q4 = true <;>
    simp [h3, h4, typeOf_xor_atom]

theorem zOf_shiftGuess (o : Output) (g : W40) :
    zOf (shiftGuess o g) = zOf g ^^^ baseZ (typeOf o g) := by
  unfold shiftGuess
  rw [zOf_xor, zOf_deltaOfZ]

theorem shiftGuess_involutive (o : Output) (g : W40) :
    shiftGuess o (shiftGuess o g) = g := by
  rw [show shiftGuess o (shiftGuess o g) =
      shiftGuess o g ^^^ deltaOfZ (baseZ (typeOf o (shiftGuess o g))) from rfl]
  rw [typeOf_shiftGuess]
  unfold shiftGuess
  rw [BitVec.xor_assoc]
  simp

theorem baseZ_eq_xor_units (t : KType) :
    baseZ t =
      (if t.q3 then (1#10 <<< (0 : Nat)) else 0#10) ^^^
        (if t.q4 then (1#10 <<< (2 : Nat)) else 0#10) := by
  rcases t with ⟨q0, q3, q4, C, A, D⟩
  cases q3 <;> cases q4 <;> decide +revert

/-! ## A safe alternate representative for every K point -/

/-- If `q4` holds, pick an active member of the pair `{atom 2, atom 7}`. -/
def pairChoice (o : Output) (g : W40) : Fin 10 :=
  if G o g (2 : Fin 10) then (2 : Fin 10) else (7 : Fin 10)

theorem pairChoice_G (o : Output) (g : W40) (hact : KActivityLaws o)
    (hq4 : (typeOf o g).q4 = true) : G o g (pairChoice o g) = true := by
  unfold pairChoice
  by_cases h2 : G o g (2 : Fin 10) = true
  · simp [h2]
  · have h2f : G o g (2 : Fin 10) = false := by
      cases h : G o g (2 : Fin 10) <;> simp_all
    have hx := hact.g27 g
    rw [hq4, h2f] at hx
    simpa [h2, h2f] using hx

/-- A new guess with the same recovered state.  It first uses the active
member of the `q4` pair, then the `G0=q3` flip. -/
def targetGuess (o : Output) (g : W40) : W40 :=
  let h1 := if (typeOf o g).q4 then g ^^^ atom (pairChoice o g) else g
  if (typeOf o g).q3 then h1 ^^^ atom (0 : Fin 10) else h1

theorem typeOf_targetGuess (o : Output) (g : W40) :
    typeOf o (targetGuess o g) = typeOf o g := by
  unfold targetGuess
  by_cases h4 : (typeOf o g).q4 = true <;>
    by_cases h3 : (typeOf o g).q3 = true <;>
    simp [h4, h3, typeOf_xor_atom]

theorem recovered_targetGuess {o : Output} (hact : KActivityLaws o) (g : W40) :
    recovered o (targetGuess o g) = recovered o g := by
  unfold targetGuess
  dsimp only
  cases h4 : (typeOf o g).q4
  case false =>
    cases h3 : (typeOf o g).q3
    case false =>
      simp only [h3, h4, Bool.false_eq_true, if_true, if_false]
    case true =>
      have hG0 : G o g (0 : Fin 10) = true := by
        rw [hact.g0]
        exact h3
      have hrec0 : recovered o (g ^^^ atom (0 : Fin 10)) = recovered o g :=
        recovered_flip_of_G (by simpa [flipGuess] using hG0)
      simp only [h3, h4, Bool.false_eq_true, if_true, if_false]
      exact hrec0
  case true =>
    have hG := pairChoice_G o g hact h4
    have hrec1 : recovered o (g ^^^ atom (pairChoice o g)) = recovered o g :=
      recovered_flip_of_G (by simpa [flipGuess] using hG)
    cases h3 : (typeOf o g).q3
    case false =>
      simp only [h3, h4, Bool.false_eq_true, if_true, if_false]
      exact hrec1
    case true =>
      have htype1 : typeOf o (g ^^^ atom (pairChoice o g)) = typeOf o g :=
        typeOf_xor_atom o g _
      have hG0 : G o (g ^^^ atom (pairChoice o g)) (0 : Fin 10) = true := by
        rw [hact.g0, htype1]
        exact h3
      have hrec0 : recovered o ((g ^^^ atom (pairChoice o g)) ^^^ atom (0 : Fin 10)) =
          recovered o (g ^^^ atom (pairChoice o g)) :=
        recovered_flip_of_G (by simpa [flipGuess] using hG0)
      simp only [h3, h4, Bool.false_eq_true, if_true, if_false]
      rw [hrec0, hrec1]

theorem zOf_targetGuess (o : Output) (g : W40) :
    zOf (targetGuess o g) =
      zOf g ^^^
        (if (typeOf o g).q4 then
          (if G o g (2 : Fin 10) then (1#10 <<< (2 : Nat))
            else (1#10 <<< (7 : Nat))) else 0#10) ^^^
        (if (typeOf o g).q3 then (1#10 <<< (0 : Nat)) else 0#10) := by
  unfold targetGuess pairChoice
  by_cases h4 : (typeOf o g).q4 = true <;>
    by_cases h2 : G o g (2 : Fin 10) = true <;>
    by_cases h3 : (typeOf o g).q3 = true <;>
    simp [h4, h2, h3, zOf_xor_atom, flipZ]
  all_goals try ac_rfl

/-- If `q4=1` and atom 2 is inactive (so atom 7 is the active member of the
`{2,7}` pair), the VP-table shift changes the recovered state.  This is the
pointwise failure that `targetGuess` repairs. -/
theorem shiftGuess_changes_recovered_of_G2_false
    {o : Output} {g : W40} (hact : KActivityLaws o)
    (hq4 : (typeOf o g).q4 = true)
    (hG2 : G o g (2 : Fin 10) = false) :
    recovered o (shiftGuess o g) ≠ recovered o g := by
  have h2ne : recovered o (g ^^^ atom (2 : Fin 10)) ≠ recovered o g := by
    intro heq
    have htrue : G o g (2 : Fin 10) = true :=
      (recovered_xor_atom_eq_iff_G o g (2 : Fin 10)).1 heq
    rw [hG2] at htrue
    cases htrue
  intro heq
  unfold shiftGuess at heq
  rw [deltaOfZ_baseZ_eq] at heq
  by_cases h3 : (typeOf o g).q3 = true
  · simp only [h3, hq4, if_true] at heq
    have hperm : g ^^^ (atom (0 : Fin 10) ^^^ atom (2 : Fin 10)) =
        (g ^^^ atom (2 : Fin 10)) ^^^ atom (0 : Fin 10) := by ac_rfl
    rw [hperm] at heq
    have htype2 : typeOf o (g ^^^ atom (2 : Fin 10)) = typeOf o g :=
      typeOf_xor_atom o g (2 : Fin 10)
    have hG0 : G o (g ^^^ atom (2 : Fin 10)) (0 : Fin 10) = true := by
      rw [hact.g0, htype2]
      exact h3
    have hrec0 : recovered o ((g ^^^ atom (2 : Fin 10)) ^^^ atom (0 : Fin 10)) =
        recovered o (g ^^^ atom (2 : Fin 10)) :=
      recovered_flip_of_G (by simpa [flipGuess] using hG0)
    rw [hrec0] at heq
    exact h2ne heq
  · simp only [h3, hq4, Bool.false_eq_true, if_false, if_true,
      BitVec.xor_zero] at heq
    exact h2ne heq

private theorem getLsbD_mask27 (i : Fin 10) :
    (((1#10 <<< (2 : Nat)) ^^^ (1#10 <<< (7 : Nat))).getLsbD i.val) =
      decide (i.val = 2 ∨ i.val = 7) := by
  decide +revert

theorem KPred_flip27 (t : KType) (z : Z10) :
    KPred t (z ^^^
      ((1#10 <<< (2 : Nat)) ^^^ (1#10 <<< (7 : Nat)))) = KPred t z := by
  unfold KPred KBase KCuts cut0 cut1 cut2 cut3 GetBit
  simp only [BitVec.getLsbD_xor, getLsbD_mask27]
  cases h2 : z.getLsbD 2 <;> cases h7 : z.getLsbD 7 <;> simp_all

theorem KPred_flip27_true (t : KType) {z : Z10}
    (hK : KPred t z = true) :
    KPred t (z ^^^
      ((1#10 <<< (2 : Nat)) ^^^ (1#10 <<< (7 : Nat)))) = true := by
  rw [KPred_flip27]
  exact hK

theorem xor_cancel_pattern (x a b c : Z10) :
    ((x ^^^ a) ^^^ b) ^^^ (b ^^^ c) = x ^^^ (c ^^^ a) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b b c,
    BitVec.xor_self, BitVec.zero_xor]
  ac_rfl

/-- The shifted target guess lies in the corrected K predicate. -/
theorem KPredAt_shift_targetGuess {o : Output} (hact : KActivityLaws o)
    {g : W40} (hK : KPredAt o g) :
    KPredAt o (shiftGuess o (targetGuess o g)) := by
  unfold KPredAt at hK ⊢
  rw [typeOf_shiftGuess, typeOf_targetGuess]
  have hz := zOf_shiftGuess o (targetGuess o g)
  rw [typeOf_targetGuess] at hz
  rw [zOf_targetGuess] at hz
  rw [hz]
  have hbase := baseZ_eq_xor_units (typeOf o g)
  rw [hbase]
  cases h4 : (typeOf o g).q4
  case false =>
    simp only [h4, Bool.false_eq_true, if_false, if_true, BitVec.xor_zero]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    exact hK
  case true =>
    cases h2 : G o g (2 : Fin 10)
    case true =>
      simp only [h4, h2, Bool.false_eq_true, if_false, if_true]
      rw [xor_cancel_pattern, BitVec.xor_self, BitVec.xor_zero]
      exact hK
    case false =>
      simp only [h4, h2, Bool.false_eq_true, if_false, if_true]
      rw [xor_cancel_pattern]
      exact KPred_flip27_true (typeOf o g) hK

/-! ## The literal base set is the shifted corrected base set -/

theorem laneOffset_zero : laneOffset KLaneBasis (⟨0, by decide⟩ : Fin 512) = 0#40 := by
  have hbit : ∀ (i : Fin 40),
      laneOffsetBit KLaneBasis (⟨0, by decide⟩ : Fin 512) i = false := by
    intro i
    unfold laneOffsetBit
    have aux : ∀ (l : List (Fin 9)) (acc : Bool),
        l.foldl (fun acc j => acc ^^
          (Nat.testBit (⟨0, by decide⟩ : Fin 512).val j.val &&
            (KLaneBasis j).getLsbD i.val)) acc = acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons a as ih =>
          intro acc
          simpa only [List.foldl_cons, Nat.zero_testBit, Bool.false_and,
            Bool.xor_false] using ih acc
    exact aux (List.finRange 9) false
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold laneOffset
  rw [wordOfBits40_getLsbD _ i hi, BitVec.getLsbD_zero]
  exact hbit ⟨i, hi⟩

theorem VPBaseLiteral_iff_shifted_KBaseCorrected (o : Output) (g : W40) :
    VPBaseLiteral o g ↔
      ∃ g0 : W40, KBaseCorrected o g0 ∧ g = shiftGuess o g0 := by
  constructor
  · rintro ⟨t, xb, z, hxb, hk, rfl⟩
    let g0 := enumFixed o (KType.ofNat t.val) xb 0 z
    refine ⟨g0, ?_, ?_⟩
    · exact ⟨KType.ofNat t.val, xb, z, hxb, hk, rfl⟩
    · have htab := tableCandidate_eq_shift o t xb (⟨0, by decide⟩ : Fin 512) z
      simp only [laneOffset_zero, BitVec.xor_zero] at htab
      unfold shiftGuess vpLiteralBase
      rw [typeOf_enumFixed]
      exact htab
  · rintro ⟨g0, ⟨t, xb, z, hxb, hk, rfl⟩, rfl⟩
    let tf : Fin 64 := ktypeFin t
    have hof : KType.ofNat tf.val = t := by
      simpa [tf, ktypeFin] using ofNat_ktypeEncode t
    refine ⟨tf, xb, z, hxb, ?_, ?_⟩
    · rw [hof]
      exact hk
    · have htab := tableCandidate_eq_shift o tf xb (⟨0, by decide⟩ : Fin 512) z
      simp only [laneOffset_zero, BitVec.xor_zero] at htab
      unfold shiftGuess vpLiteralBase
      rw [typeOf_enumFixed]
      simpa [hof] using htab.symm

/-! ## Literal K32 completeness -/

/-- The literal C++ loop covers every preimage state, assuming the same
seven-clause activity laws (and using the kernel-proved H1/A0 arithmetic). -/
theorem preimage_subset_K32Results_VPBaseLiteral
    (hact : ∀ o : Output, KActivityLaws o)
    {o : Output} {s : State} (hs : Preimage o s) :
    K32Results VPBaseLiteral o s := by
  obtain ⟨g, hKg, hrecg⟩ :=
    K_cover_recovered_kernelArithmetic hact hs
  let h := targetGuess o g
  have hrech : recovered o h = s := by
    rw [show h = targetGuess o g from rfl, recovered_targetGuess (hact o) g, hrecg]
  let g1 := shiftGuess o h
  have hKg1 : KPredAt o g1 := KPredAt_shift_targetGuess (hact o) hKg
  obtain ⟨t, xb, lane, z, hxb, hlane, hg1⟩ := enumFixed_surjective o g1
  let k : Fin 512 := ⟨lane, hlane⟩
  let tf : Fin 64 := ktypeFin t
  have hof : KType.ofNat tf.val = t := by
    simpa [tf, ktypeFin] using ofNat_ktypeEncode t
  have hKz : KPred t z = true := by
    unfold KPredAt at hKg1
    rw [← hg1, typeOf_enumFixed, zOf_enumFixed] at hKg1
    exact hKg1
  have hlaneEq : laneGuess (vpLiteralBase o tf xb z) k = h := by
    have htab := tableCandidate_eq_shift o tf xb k z
    have htype_g1 : typeOf o g1 = t := by
      rw [← hg1, typeOf_enumFixed]
    have htype_h : typeOf o h = KType.ofNat tf.val := by
      calc
        typeOf o h = typeOf o g1 := by
          rw [show g1 = shiftGuess o h from rfl, typeOf_shiftGuess]
        _ = t := htype_g1
        _ = KType.ofNat tf.val := hof.symm
    unfold laneGuess vpLiteralBase
    calc
      baseActual o tf ^^^ blockPart xb ^^^ deltaOfZ z ^^^
          laneOffset KLaneBasis k =
        baseActual o tf ^^^ blockPart xb ^^^
          laneOffset KLaneBasis k ^^^ deltaOfZ z := by ac_rfl
      _ = enumFixed o (KType.ofNat tf.val) xb k.val z ^^^
            deltaOfZ (baseZ (KType.ofNat tf.val)) := htab
      _ = g1 ^^^ deltaOfZ (baseZ (typeOf o h)) := by
            have htype_h_eq : typeOf o h = t := htype_h.trans hof
            rw [htype_h_eq, hof, hg1]
      _ = h := by
            have htype_h_eq : typeOf o h = t := htype_h.trans hof
            rw [show g1 = shiftGuess o h from rfl]
            unfold shiftGuess
            rw [htype_h_eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hacc : AcceptCircuit o h := by
    unfold AcceptCircuit
    rw [hrech]
    exact hs
  refine ⟨vpLiteralBase o tf xb z, ?_, ?_, k, ?_, ?_⟩
  · refine ⟨tf, xb, z, hxb, ?_, rfl⟩
    rw [hof]
    exact hKz
  · rw [k32Filter_true_iff_exists]
    refine ⟨k, ?_⟩
    rw [hlaneEq]
    exact out2_no_false_negative_unconditional hacc
  · rw [hlaneEq]
    exact hacc
  · rw [hlaneEq]
    exact hrech

/-! ## Exactness and the concrete literal table -/

theorem K32Results_VPBaseLiteral_eq_preimage
    (hact : ∀ o : Output, KActivityLaws o) (o : Output) :
    K32Results VPBaseLiteral o = Preimage o := by
  funext s
  apply propext
  constructor
  · exact K32Results_sound VPBaseLiteral
  · intro hs
    exact preimage_subset_K32Results_VPBaseLiteral hact hs

/-- **Literal-default K32 theorem.**  The literal `VP_*` table used by the
 C++ K loop has exactly the preimage state set, under the same activity
 axioms as the corrected final theorem (all activity fields are now
 kernel-only). -/
theorem K32Results_VPBaseLiteral_eq_preimage_unconditional (o : Output) :
    K32Results VPBaseLiteral o = Preimage o :=
  K32Results_VPBaseLiteral_eq_preimage KActivityLaws_all_kernelZero o

end XSinV.Opt
