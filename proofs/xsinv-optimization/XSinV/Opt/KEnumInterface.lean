import XSinV.Opt.KTableFacts
import XSinV.Opt.FilterRefinement
import XSinV.Opt.KEnumLane

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-!
# Interface between the corrected K enumeration and the K32 filter

The literal VP table uses the fixed-section atom coordinates.  Its base has
raw z-coordinate `baseZ t` (the q3 and q4 coordinate bits).  The corrected
enumeration below removes that base shift; it satisfies exactly the
`KBaseEnumerationCoversK` interface used in `FilterRefinement.lean`.
-/

namespace XSinV.Opt

theorem coeffOfParams_combine_lane (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool)
    (i : Fin 40) :
    coeffOfParams xb lane z tb i =
      (coeffOfParams xb 0 z tb i ^^
        coeffOfParams 0 lane 0 (fun _ => false) i) := by
  by_cases h15 : i.val < 15
  · have h15ge : ¬ 15 ≤ i.val := by omega
    have h24ge : ¬ 24 ≤ i.val := by omega
    have h34ge : ¬ 34 ≤ i.val := by omega
    simp [coeffOfParams, blockBits, h15, h15ge, h24ge, h34ge, Nat.zero_testBit]
  · by_cases h24 : i.val < 24
    · have h15' : 15 ≤ i.val := by omega
      have h24ge : ¬ 24 ≤ i.val := by omega
      have h34ge : ¬ 34 ≤ i.val := by omega
      simp [coeffOfParams, laneBits, h15, h24, h15', h24ge, h34ge, Nat.zero_testBit]
    · by_cases h34 : i.val < 34
      · have h24' : 24 ≤ i.val := by omega
        have h34ge : ¬ 34 ≤ i.val := by omega
        simp [coeffOfParams, h15, h24, h34, h24', h34ge]
      · have h34' : 34 ≤ i.val := by omega
        simp [coeffOfParams, h15, h24, h34, h34']

theorem coeffOfParams_combine_block (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool)
    (i : Fin 40) :
    coeffOfParams xb lane z tb i =
      (coeffOfParams 0 lane z tb i ^^
        coeffOfParams xb 0 0 (fun _ => false) i) := by
  by_cases h15 : i.val < 15
  · have h15ge : ¬ 15 ≤ i.val := by omega
    have h24ge : ¬ 24 ≤ i.val := by omega
    have h34ge : ¬ 34 ≤ i.val := by omega
    simp [coeffOfParams, blockBits, h15, h15ge, h24ge, h34ge, Nat.zero_testBit]
  · by_cases h24 : i.val < 24
    · have h15' : 15 ≤ i.val := by omega
      have h24ge : ¬ 24 ≤ i.val := by omega
      have h34ge : ¬ 34 ≤ i.val := by omega
      simp [coeffOfParams, laneBits, h15, h24, h15', h24ge, h34ge, Nat.zero_testBit]
    · by_cases h34 : i.val < 34
      · have h24' : 24 ≤ i.val := by omega
        have h34ge : ¬ 34 ≤ i.val := by omega
        simp [coeffOfParams, h15, h24, h34, h24', h34ge]
      · have h34' : 34 ≤ i.val := by omega
        simp [coeffOfParams, h15, h24, h34, h34']

def blockPart (xb : Nat) : W40 :=
  linCombWith B40 (coeffOfParams xb 0 0 (fun _ => false))

theorem coeff40_xor (x y : W40) (i : Fin 40) :
    coeff40 (x ^^^ y) i = (coeff40 x i ^^ coeff40 y i) :=
  dot40_xor_left x y (D40 i)

theorem enumFixed_lane_eq (o : Output) (t : KType) (xb : Nat) (z : Z10)
    (k : Fin 512) :
    enumFixed o t xb k.val z = laneGuess (enumFixed o t xb 0 z) k := by
  let cFull := coeffOfParams xb k.val z (linearTypeOfType o t)
  let cBase := coeffOfParams xb 0 z (linearTypeOfType o t)
  let cLane := coeffOfParams 0 k.val 0 (fun _ => false)
  have hC : cFull = fun i => (cBase i ^^ cLane i) := by
    funext i
    exact coeffOfParams_combine_lane xb k.val z (linearTypeOfType o t) i
  have hleft : coeff40 (enumFixed o t xb k.val z) = cFull := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hbase : coeff40 (enumFixed o t xb 0 z) = cBase := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hlane : coeff40 (laneOffset KLaneBasis k) = cLane := by
    rw [← lanePart_eq_laneOffset k]
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hright : coeff40 (enumFixed o t xb 0 z ^^^ laneOffset KLaneBasis k) =
      fun i => (cBase i ^^ cLane i) := by
    funext i
    rw [coeff40_xor, hbase, hlane]
  have hsame : coeff40 (enumFixed o t xb k.val z) =
      coeff40 (enumFixed o t xb 0 z ^^^ laneOffset KLaneBasis k) := by
    rw [hleft, hright]
    exact hC
  calc
    enumFixed o t xb k.val z =
        linCombWith B40 (coeff40 (enumFixed o t xb k.val z)) :=
      (linCombWith_B40_coeff40 _).symm
    _ = linCombWith B40 (coeff40
          (enumFixed o t xb 0 z ^^^ laneOffset KLaneBasis k)) := by rw [hsame]
    _ = (enumFixed o t xb 0 z ^^^ laneOffset KLaneBasis k) :=
      linCombWith_B40_coeff40 _
    _ = laneGuess (enumFixed o t xb 0 z) k := rfl

theorem enumFixed_block_eq (o : Output) (t : KType) (xb : Nat) (z : Z10) :
    enumFixed o t xb 0 z = enumFixed o t 0 0 z ^^^ blockPart xb := by
  let cFull := coeffOfParams xb 0 z (linearTypeOfType o t)
  let cBase := coeffOfParams 0 0 z (linearTypeOfType o t)
  let cBlock := coeffOfParams xb 0 0 (fun _ => false)
  have hC : cFull = fun i => (cBase i ^^ cBlock i) := by
    funext i
    exact coeffOfParams_combine_block xb 0 z (linearTypeOfType o t) i
  have hleft : coeff40 (enumFixed o t xb 0 z) = cFull := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hbase : coeff40 (enumFixed o t 0 0 z) = cBase := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hblock : coeff40 (blockPart xb) = cBlock := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hright : coeff40 (enumFixed o t 0 0 z ^^^ blockPart xb) =
      fun i => (cBase i ^^ cBlock i) := by
    funext i
    rw [coeff40_xor, hbase, hblock]
  have hsame : coeff40 (enumFixed o t xb 0 z) =
      coeff40 (enumFixed o t 0 0 z ^^^ blockPart xb) := by
    rw [hleft, hright]
    exact hC
  calc
    enumFixed o t xb 0 z =
        linCombWith B40 (coeff40 (enumFixed o t xb 0 z)) :=
      (linCombWith_B40_coeff40 _).symm
    _ = linCombWith B40 (coeff40 (enumFixed o t 0 0 z ^^^ blockPart xb)) := by
      rw [hsame]
    _ = (enumFixed o t 0 0 z ^^^ blockPart xb) := linCombWith_B40_coeff40 _

def KBaseCorrected (o : Output) (gbase : W40) : Prop :=
  ∃ (t : KType) (xb : Nat) (z : Z10),
    xb < 32768 ∧ KPred t z = true ∧ gbase = enumFixed o t xb 0 z

theorem KBaseEnumerationCoversK_corrected :
    KBaseEnumerationCoversK KBaseCorrected := by
  intro o g hk
  obtain ⟨t, xb, lane, z, hxb, hlane, hg⟩ := enumFixed_surjective o g
  have hK : KPred t z = true := by
    unfold KPredAt at hk
    rw [← hg, typeOf_enumFixed, zOf_enumFixed] at hk
    exact hk
  let k : Fin 512 := ⟨lane, hlane⟩
  refine ⟨enumFixed o t xb 0 z, ⟨t, xb, z, hxb, hK, rfl⟩, k, ?_⟩
  have hlane_eq := enumFixed_lane_eq o t xb z k
  exact hlane_eq.symm.trans hg

end XSinV.Opt
