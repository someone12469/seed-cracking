import XSinV.Opt.KEnumDeltaPart

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# Relating the literal VP table base and lane coordinates to the enumeration

`baseActual o t` is the actual `VP_BASE[t ^ runtimeMask o]` word.  Its raw
atom coordinate is `baseZ (KType.ofNat t)`; after removing this shift, the
corrected `enumFixed` is exactly the decomposition of the actual VP bases,
blocks, and lane offsets.  The final theorem is the concrete table-to-shift
identity; the source-level delta slices are checked in `KTableFacts.lean`.
-/

namespace XSinV.Opt

def runtimeMask (o : Output) : Nat :=
  (if o.1.getLsbD 30 then 8 else 0) + (if o.1.getLsbD 47 then 32 else 0)

def baseZ (t : KType) : Z10 :=
  wordOfBits10 (fun i => (i.val = 0 && t.q3) || (i.val = 2 && t.q4))

def baseActual (o : Output) (t : Fin 64) : W40 :=
  vpBaseAt (t.val ^^^ runtimeMask o)

theorem baseActual_eq_enumFixed (o : Output) (t : Fin 64) :
    baseActual o t =
      enumFixed o (KType.ofNat t.val) 0 0 (baseZ (KType.ofNat t.val)) := by
  by_cases hc : o.1.getLsbD 30 = true <;>
    by_cases hd : o.1.getLsbD 47 = true <;>
    (simp only [baseActual, runtimeMask, hc, hd]
     unfold enumFixed linearTypeOfType
     simp only [hc, hd]
     revert t
     decide)

theorem eq_of_coeff40_eq {a b : W40} (h : coeff40 a = coeff40 b) : a = b := by
  calc
    a = linCombWith B40 (coeff40 a) := (linCombWith_B40_coeff40 a).symm
    _ = linCombWith B40 (coeff40 b) := by rw [h]
    _ = b := linCombWith_B40_coeff40 b

theorem coeffOfParams_combine_z (z : Z10) (tb : Fin 6 → Bool) (i : Fin 40) :
    coeffOfParams 0 0 z tb i =
      (coeffOfParams 0 0 0 tb i ^^
        coeffOfParams 0 0 z (fun _ => false) i) := by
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

theorem enumFixed_zero_z (o : Output) (t : KType) (z : Z10) :
    enumFixed o t 0 0 z = enumFixed o t 0 0 0 ^^^ deltaOfZ z := by
  let base := enumFixed o t 0 0 0
  have hleft : coeff40 (enumFixed o t 0 0 z) =
      coeffOfParams 0 0 z (linearTypeOfType o t) := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hbase : coeff40 base = coeffOfParams 0 0 0 (linearTypeOfType o t) := by
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hdelta : coeff40 (deltaOfZ z) = coeffOfParams 0 0 z (fun _ => false) := by
    rw [← deltaPart_eq_deltaOfZ z]
    unfold deltaPart
    funext i
    exact coeff40_linCombWith_B40 _ i
  have hsame : coeff40 (enumFixed o t 0 0 z) =
      coeff40 (base ^^^ deltaOfZ z) := by
    rw [hleft]
    funext i
    rw [coeff40_xor, hbase, hdelta]
    exact coeffOfParams_combine_z z (linearTypeOfType o t) i
  exact eq_of_coeff40_eq hsame

theorem enumFixed_decomp (o : Output) (t : KType) (xb : Nat) (z : Z10)
    (k : Fin 512) :
    enumFixed o t xb k.val z =
      (((enumFixed o t 0 0 0 ^^^ deltaOfZ z) ^^^ blockPart xb) ^^^
        laneOffset KLaneBasis k) := by
  rw [enumFixed_lane_eq, enumFixed_block_eq, enumFixed_zero_z]
  rfl

theorem tableCandidate_eq_shift (o : Output) (t : Fin 64) (xb : Nat)
    (k : Fin 512) (z : Z10) :
    baseActual o t ^^^ blockPart xb ^^^ laneOffset KLaneBasis k ^^^ deltaOfZ z =
      enumFixed o (KType.ofNat t.val) xb k.val z ^^^
        deltaOfZ (baseZ (KType.ofNat t.val)) := by
  rw [baseActual_eq_enumFixed]
  rw [enumFixed_decomp o (KType.ofNat t.val) xb z k]
  rw [enumFixed_zero_z o (KType.ofNat t.val) (baseZ (KType.ofNat t.val))]
  ac_rfl

end XSinV.Opt
