import XSinV.Opt.KLinear

set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Concrete K table enumeration and exact cardinality

This file connects the literal `VP_*` tables in `KTableData.lean` with the
normal-form predicate `KPredAt` of `KCover.lean`.  It proves:
* every `(type,z)` fibre in `W40` has exactly `2^24` guesses (via an explicit
  40-vector basis and dual decomposition);
* the literal table image is a shifted form of `KPredAt` (the table's delta
  coordinates are relative to its fixed section U);
* an explicit type-dependent XOR translates the actual table image onto
  `KPredAt`, giving a bijection and the exact total cardinality.

All finite checks are kernel reductions; there is no `native_decide`,
`bv_decide`, `sorry`, or new axiom.  The map from C syntax to the literal Lean
arrays is a transcription (hash-pinned in the report), not a compiler proof.
-/

namespace XSinV.Opt

/-! ## Normalized atom coordinates and delta words -/

def deltaOfZ (z : Z10) : W40 :=
  (List.finRange 10).foldl
    (fun acc i => if z.getLsbD i.val then acc ^^^ atom i else acc) 0#40

theorem zOf_deltaOfZ : ∀ z : Z10, zOf (deltaOfZ z) = z := by
  decide

theorem deltaOfZ_injective : Function.Injective deltaOfZ := by
  intro a b h
  have := congrArg zOf h
  simpa [zOf_deltaOfZ] using this

theorem zOf_xor (g h : W40) : zOf (g ^^^ h) = (zOf g ^^^ zOf h) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi10 : i < 10 := hi
  rw [zOf_getLsbD (g ^^^ h) ⟨i, hi10⟩, BitVec.getLsbD_xor,
    zOf_getLsbD g ⟨i, hi10⟩, zOf_getLsbD h ⟨i, hi10⟩]
  unfold zBit
  rw [bitParity_xor]

theorem zOf_zero : zOf (0#40) = 0#10 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [zOf_getLsbD (0#40) ⟨i, hi⟩, BitVec.getLsbD_zero]
  unfold zBit
  rw [bitParity_zero]

/-! ## Reading coefficients of the 40-vector basis -/

def zMaskSorted : Nat → List Nat
  | 0 => [33]
  | 1 => [23]
  | 2 => [34, 36]
  | 3 => [25]
  | 4 => [22, 30]
  | 5 => [29]
  | 6 => [24, 31]
  | 7 => [36]
  | 8 => [23, 31]
  | 9 => [29, 30]
  | _ => []

theorem wordMask_D40_atom : ∀ i : Fin 10,
    wordMask (D40 ⟨24 + i.val, by omega⟩) = zMaskSorted i.val := by
  decide

theorem zMaskSorted_eq_of_ne9 : ∀ i : Fin 10,
    i ≠ ⟨9, by decide⟩ → zMaskSorted i.val = zMask i.val := by
  decide

theorem bitParity_zMaskSorted (g : W40) : ∀ i : Fin 10,
    bitParity g (zMaskSorted i.val) = zBit g i := by
  intro i
  by_cases h : i = ⟨9, by decide⟩
  · subst i
    simp [zMaskSorted, zMask, zBit, bitParity, Bool.xor_comm]
  · rw [zMaskSorted_eq_of_ne9 i h]
    rfl

theorem coeff40_atom_eq_zBit (g : W40) (i : Fin 10) :
    coeff40 g ⟨24 + i.val, by omega⟩ = zBit g i := by
  unfold coeff40
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_atom i]
  exact bitParity_zMaskSorted g i

theorem coeff40_atom_eq_zOf (g : W40) (i : Fin 10) :
    coeff40 g ⟨24 + i.val, by omega⟩ = (zOf g).getLsbD i.val := by
  rw [coeff40_atom_eq_zBit, ← zOf_getLsbD g i]

theorem wordMask_D40_type_q0 :
    wordMask (D40 ⟨34, by decide⟩) = [16] := by decide
theorem wordMask_D40_type_q3 :
    wordMask (D40 ⟨35, by decide⟩) = [33, 37] := by decide
theorem wordMask_D40_type_q4 :
    wordMask (D40 ⟨36, by decide⟩) = [34, 38] := by decide
theorem wordMask_D40_type_C :
    wordMask (D40 ⟨37, by decide⟩) = [11, 15] := by decide
theorem wordMask_D40_type_A :
    wordMask (D40 ⟨38, by decide⟩) = [13] := by decide
theorem wordMask_D40_type_D :
    wordMask (D40 ⟨39, by decide⟩) = [2, 21, 28] := by decide

theorem coeff40_type_q0 (g : W40) :
    coeff40 g ⟨34, by decide⟩ = q0Bit g := by
  unfold coeff40 q0Bit
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_type_q0]
theorem coeff40_type_q3 (g : W40) :
    coeff40 g ⟨35, by decide⟩ = q3Bit g := by
  unfold coeff40 q3Bit
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_type_q3]
theorem coeff40_type_q4 (g : W40) :
    coeff40 g ⟨36, by decide⟩ = q4Bit g := by
  unfold coeff40 q4Bit
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_type_q4]
theorem coeff40_type_C (g : W40) :
    coeff40 g ⟨37, by decide⟩ = cLinBit g := by
  unfold coeff40 cLinBit
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_type_C]
theorem coeff40_type_A (g : W40) :
    coeff40 g ⟨38, by decide⟩ = aBit g := by
  unfold coeff40 aBit
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_type_A]
theorem coeff40_type_D (g : W40) :
    coeff40 g ⟨39, by decide⟩ = dLinBit g := by
  unfold coeff40 dLinBit
  rw [dot40_eq_bitParity_wordMask, wordMask_D40_type_D]

/-! ## Parameters to a 40-bit coefficient list -/

def blockBits (xb : Nat) : Fin 15 → Bool :=
  fun i => Nat.testBit xb i.val

def laneBits (lane : Nat) : Fin 9 → Bool :=
  fun i => Nat.testBit lane i.val

def linearTypeOfWord (g : W40) (j : Fin 6) : Bool :=
  if j.val = 0 then q0Bit g
  else if j.val = 1 then q3Bit g
  else if j.val = 2 then q4Bit g
  else if j.val = 3 then cLinBit g
  else if j.val = 4 then aBit g
  else if j.val = 5 then dLinBit g
  else false

def linearTypeOfType (o : Output) (t : KType) (j : Fin 6) : Bool :=
  if j.val = 0 then t.q0
  else if j.val = 1 then t.q3
  else if j.val = 2 then t.q4
  else if j.val = 3 then t.C ^^ o.1.getLsbD 30
  else if j.val = 4 then t.A
  else if j.val = 5 then t.D ^^ o.1.getLsbD 47
  else false

def coeffOfParams (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) : Fin 40 → Bool :=
  fun i =>
    (if h : i.val < 15 then blockBits xb ⟨i.val, h⟩ else false) ||
    (if h : 15 ≤ i.val ∧ i.val < 24 then
      laneBits lane ⟨i.val - 15, by omega⟩ else false) ||
    (if h : 24 ≤ i.val ∧ i.val < 34 then
      z.getLsbD (i.val - 24) else false) ||
    (if h : 34 ≤ i.val then tb ⟨i.val - 34, by omega⟩ else false)

theorem coeff40_linComb_coeffOfParams
    (o : Output) (t : KType) (xb lane : Nat) (z : Z10)
    (hxb : xb < 32768) (hlane : lane < 512) :
    coeff40 (linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t))) =
      coeffOfParams xb lane z (linearTypeOfType o t) := by
  funext i
  exact coeff40_linCombWith_B40 _ i

theorem typeOf_eq_of_coeff (o : Output) (g : W40) (t : KType)
    (h0 : q0Bit g = t.q0) (h1 : q3Bit g = t.q3) (h2 : q4Bit g = t.q4)
    (h3 : (cLinBit g ^^ o.1.getLsbD 30) = t.C)
    (h4 : aBit g = t.A)
    (h5 : (dLinBit g ^^ o.1.getLsbD 47) = t.D) :
    typeOf o g = t := by
  rcases t with ⟨q0, q3, q4, C, A, D⟩
  simp_all [typeOf]

theorem coeffOfParams_atom (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool)
    (i : Fin 10) :
    coeffOfParams xb lane z tb ⟨24 + i.val, by omega⟩ = z.getLsbD i.val := by
  have h1 : ¬ 24 + i.val < 15 := by omega
  have h2 : ¬ (15 ≤ 24 + i.val ∧ 24 + i.val < 24) := by omega
  have h3 : 24 ≤ 24 + i.val ∧ 24 + i.val < 34 := by omega
  have h4 : ¬ 34 ≤ 24 + i.val := by omega
  simp [coeffOfParams, h1, h2, h3, h4]

theorem coeffOfParams_type_q0 (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) :
    coeffOfParams xb lane z tb ⟨34, by decide⟩ = tb ⟨0, by decide⟩ := by
  simp [coeffOfParams]
theorem coeffOfParams_type_q3 (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) :
    coeffOfParams xb lane z tb ⟨35, by decide⟩ = tb ⟨1, by decide⟩ := by
  simp [coeffOfParams]
theorem coeffOfParams_type_q4 (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) :
    coeffOfParams xb lane z tb ⟨36, by decide⟩ = tb ⟨2, by decide⟩ := by
  simp [coeffOfParams]
theorem coeffOfParams_type_C (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) :
    coeffOfParams xb lane z tb ⟨37, by decide⟩ = tb ⟨3, by decide⟩ := by
  simp [coeffOfParams]
theorem coeffOfParams_type_A (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) :
    coeffOfParams xb lane z tb ⟨38, by decide⟩ = tb ⟨4, by decide⟩ := by
  simp [coeffOfParams]
theorem coeffOfParams_type_D (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool) :
    coeffOfParams xb lane z tb ⟨39, by decide⟩ = tb ⟨5, by decide⟩ := by
  simp [coeffOfParams]

theorem zOf_linComb_coeffOfParams
    (o : Output) (t : KType) (xb lane : Nat) (z : Z10) :
    zOf (linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t))) = z := by
  let g := linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi10 : i < 10 := hi
  let ii : Fin 10 := ⟨i, hi10⟩
  rw [← coeff40_atom_eq_zOf g ii]
  change coeff40 g ⟨24 + i, by omega⟩ = z.getLsbD i
  rw [coeff40_linCombWith_B40]
  exact coeffOfParams_atom xb lane z _ ii

theorem typeOf_linComb_coeffOfParams
    (o : Output) (t : KType) (xb lane : Nat) (z : Z10) :
    typeOf o (linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t))) = t := by
  let g := linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t))
  rcases t with ⟨q0, q3, q4, C, A, D⟩
  apply typeOf_eq_of_coeff o g ⟨q0, q3, q4, C, A, D⟩
  · rw [← coeff40_type_q0 g, coeff40_linCombWith_B40]
    change coeffOfParams xb lane z (linearTypeOfType o ⟨q0, q3, q4, C, A, D⟩)
      ⟨34, by decide⟩ = q0
    rw [coeffOfParams_type_q0]
    simp [linearTypeOfType]
  · rw [← coeff40_type_q3 g, coeff40_linCombWith_B40]
    change coeffOfParams xb lane z (linearTypeOfType o ⟨q0, q3, q4, C, A, D⟩)
      ⟨35, by decide⟩ = q3
    rw [coeffOfParams_type_q3]
    simp [linearTypeOfType]
  · rw [← coeff40_type_q4 g, coeff40_linCombWith_B40]
    change coeffOfParams xb lane z (linearTypeOfType o ⟨q0, q3, q4, C, A, D⟩)
      ⟨36, by decide⟩ = q4
    rw [coeffOfParams_type_q4]
    simp [linearTypeOfType]
  · rw [← coeff40_type_C g, coeff40_linCombWith_B40]
    change (coeffOfParams xb lane z (linearTypeOfType o ⟨q0, q3, q4, C, A, D⟩)
      ⟨37, by decide⟩ ^^ o.1.getLsbD 30) = C
    rw [coeffOfParams_type_C]
    simp [linearTypeOfType, Bool.xor_assoc]
  · rw [← coeff40_type_A g, coeff40_linCombWith_B40]
    change coeffOfParams xb lane z (linearTypeOfType o ⟨q0, q3, q4, C, A, D⟩)
      ⟨38, by decide⟩ = A
    rw [coeffOfParams_type_A]
    simp [linearTypeOfType]
  · rw [← coeff40_type_D g, coeff40_linCombWith_B40]
    change (coeffOfParams xb lane z (linearTypeOfType o ⟨q0, q3, q4, C, A, D⟩)
      ⟨39, by decide⟩ ^^ o.1.getLsbD 47) = D
    rw [coeffOfParams_type_D]
    simp [linearTypeOfType, Bool.xor_assoc]

theorem coeffOfParams_block (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool)
    (i : Fin 15) :
    coeffOfParams xb lane z tb ⟨i.val, by omega⟩ = Nat.testBit xb i.val := by
  have h1 : i.val < 15 := i.isLt
  have h2 : ¬ (15 ≤ i.val ∧ i.val < 24) := by omega
  have h3 : ¬ (24 ≤ i.val ∧ i.val < 34) := by omega
  have h4 : ¬ 34 ≤ i.val := by omega
  simp [coeffOfParams, blockBits, h1, h2, h3, h4]

theorem coeffOfParams_lane (xb lane : Nat) (z : Z10) (tb : Fin 6 → Bool)
    (i : Fin 9) :
    coeffOfParams xb lane z tb ⟨15 + i.val, by omega⟩ = Nat.testBit lane i.val := by
  have h1 : ¬ 15 + i.val < 15 := by omega
  have h2 : 15 ≤ 15 + i.val ∧ 15 + i.val < 24 := by omega
  have h3 : ¬ (24 ≤ 15 + i.val ∧ 15 + i.val < 34) := by omega
  have h4 : ¬ 34 ≤ 15 + i.val := by omega
  simp [coeffOfParams, laneBits, h1, h2, h3, h4]

/-! ## Packing bit lists, and the corrected enumeration map -/

def wordOfBoolFn (n : Nat) (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by rw [List.length_ofFn])

theorem wordOfBoolFn_getLsbD (n : Nat) (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (wordOfBoolFn n f).getLsbD i = f ⟨i, hi⟩ := by
  unfold wordOfBoolFn
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

def packBits (n : Nat) (f : Fin n → Bool) : Nat :=
  (wordOfBoolFn n f).toNat

theorem packBits_lt (n : Nat) (f : Fin n → Bool) : packBits n f < 2 ^ n :=
  (wordOfBoolFn n f).isLt

theorem packBits_testBit (n : Nat) (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (packBits n f).testBit i = f ⟨i, hi⟩ := by
  unfold packBits
  rw [BitVec.testBit_toNat, wordOfBoolFn_getLsbD]

theorem coeff40_type_eq_linear (g : W40) (j : Fin 6) :
    coeff40 g ⟨34 + j.val, by omega⟩ = linearTypeOfWord g j := by
  match j with
  | ⟨0, _⟩ => simpa [linearTypeOfWord] using coeff40_type_q0 g
  | ⟨1, _⟩ => simpa [linearTypeOfWord] using coeff40_type_q3 g
  | ⟨2, _⟩ => simpa [linearTypeOfWord] using coeff40_type_q4 g
  | ⟨3, _⟩ => simpa [linearTypeOfWord] using coeff40_type_C g
  | ⟨4, _⟩ => simpa [linearTypeOfWord] using coeff40_type_A g
  | ⟨5, _⟩ => simpa [linearTypeOfWord] using coeff40_type_D g
  | ⟨n + 6, h⟩ => omega

def enumFixed (o : Output) (t : KType) (xb lane : Nat) (z : Z10) : W40 :=
  linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t))

theorem zOf_enumFixed (o : Output) (t : KType) (xb lane : Nat) (z : Z10) :
    zOf (enumFixed o t xb lane z) = z :=
  zOf_linComb_coeffOfParams o t xb lane z

theorem typeOf_enumFixed (o : Output) (t : KType) (xb lane : Nat) (z : Z10) :
    typeOf o (enumFixed o t xb lane z) = t :=
  typeOf_linComb_coeffOfParams o t xb lane z

theorem nat_eq_of_testBit_lt (a b n : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i, i < n → a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · have hi' : n ≤ i := by omega
    have ha' : a < 2 ^ i := Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi')
    have hb' : b < 2 ^ i := Nat.lt_of_lt_of_le hb
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi')
    rw [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb']

theorem enumFixed_injective (o : Output)
    (t t' : KType) (xb xb' lane lane' : Nat) (z z' : Z10)
    (hxb : xb < 32768) (hxb' : xb' < 32768)
    (hlane : lane < 512) (hlane' : lane' < 512)
    (h : enumFixed o t xb lane z = enumFixed o t' xb' lane' z') :
    t = t' ∧ xb = xb' ∧ lane = lane' ∧ z = z' := by
  have hc : coeffOfParams xb lane z (linearTypeOfType o t) =
      coeffOfParams xb' lane' z' (linearTypeOfType o t') := by
    funext j
    have := congrFun (congrArg coeff40 h) j
    simpa [enumFixed, coeff40_linCombWith_B40] using this
  have hxb_eq : xb = xb' := by
    apply nat_eq_of_testBit_lt xb xb' 15 hxb hxb'
    intro i hi
    have hci := congrFun hc ⟨i, by omega⟩
    have hb := coeffOfParams_block xb lane z (linearTypeOfType o t) ⟨i, hi⟩
    have hb' := coeffOfParams_block xb' lane' z' (linearTypeOfType o t') ⟨i, hi⟩
    simpa [hb, hb'] using hci
  have hlane_eq : lane = lane' := by
    apply nat_eq_of_testBit_lt lane lane' 9 hlane hlane'
    intro i hi
    have hci := congrFun hc ⟨15 + i, by omega⟩
    have hb := coeffOfParams_lane xb lane z (linearTypeOfType o t) ⟨i, hi⟩
    have hb' := coeffOfParams_lane xb' lane' z' (linearTypeOfType o t') ⟨i, hi⟩
    simpa [hb, hb'] using hci
  have hz_eq : z = z' := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi10 : i < 10 := hi
    have hci := congrFun hc ⟨24 + i, by omega⟩
    have hb := coeffOfParams_atom xb lane z (linearTypeOfType o t) ⟨i, hi10⟩
    have hb' := coeffOfParams_atom xb' lane' z' (linearTypeOfType o t') ⟨i, hi10⟩
    simpa [hb, hb'] using hci
  have ht_eq : t = t' := by
    have h1 := typeOf_enumFixed o t xb lane z
    have h2 := typeOf_enumFixed o t' xb' lane' z'
    rw [h] at h1
    exact h1.symm.trans h2
  exact ⟨ht_eq, hxb_eq, hlane_eq, hz_eq⟩

theorem linearTypeOfWord_eq_of_typeOf (o : Output) (g : W40) (j : Fin 6) :
    linearTypeOfWord g j = linearTypeOfType o (typeOf o g) j := by
  match j with
  | ⟨0, _⟩ => simp [linearTypeOfWord, linearTypeOfType, typeOf]
  | ⟨1, _⟩ => simp [linearTypeOfWord, linearTypeOfType, typeOf]
  | ⟨2, _⟩ => simp [linearTypeOfWord, linearTypeOfType, typeOf]
  | ⟨3, _⟩ => simp [linearTypeOfWord, linearTypeOfType, typeOf, Bool.xor_assoc]
  | ⟨4, _⟩ => simp [linearTypeOfWord, linearTypeOfType, typeOf]
  | ⟨5, _⟩ => simp [linearTypeOfWord, linearTypeOfType, typeOf, Bool.xor_assoc]
  | ⟨n + 6, h⟩ => omega

theorem coeffOfParams_from_word (o : Output) (g : W40) :
    let t := typeOf o g
    let z := zOf g
    let xb := packBits 15 (fun i : Fin 15 => coeff40 g ⟨i.val, by omega⟩)
    let lane := packBits 9 (fun i : Fin 9 => coeff40 g ⟨15 + i.val, by omega⟩)
    coeffOfParams xb lane z (linearTypeOfType o t) = coeff40 g := by
  intro t z xb lane
  funext j
  by_cases hj : j.val < 15
  · have hx := packBits_testBit 15 (fun i : Fin 15 => coeff40 g ⟨i.val, by omega⟩)
      j.val hj
    have hb := coeffOfParams_block xb lane z (linearTypeOfType o t) ⟨j.val, hj⟩
    have hindex : (⟨j.val, by omega⟩ : Fin 40) = j := Fin.ext rfl
    rw [← hindex]
    rw [hb]
    exact hx
  · have hj15 : 15 ≤ j.val := by omega
    by_cases hj24 : j.val < 24
    · have hl := packBits_testBit 9 (fun i : Fin 9 => coeff40 g ⟨15 + i.val, by omega⟩)
        (j.val - 15) (by omega)
      have hb := coeffOfParams_lane xb lane z (linearTypeOfType o t)
        ⟨j.val - 15, by omega⟩
      have hidx : (⟨15 + (j.val - 15), by omega⟩ : Fin 40) = j := by
        apply Fin.ext
        dsimp
        omega
      rw [← hidx, hb]
      simpa using hl
    · have hj24' : 24 ≤ j.val := by omega
      by_cases hj34 : j.val < 34
      · have ha := coeffOfParams_atom xb lane z (linearTypeOfType o t)
          ⟨j.val - 24, by omega⟩
        have hidx : (⟨24 + (j.val - 24), by omega⟩ : Fin 40) = j := by
          apply Fin.ext
          dsimp
          omega
        rw [← hidx, ha]
        have hzc := (coeff40_atom_eq_zOf g ⟨j.val - 24, by omega⟩).symm
        rw [hzc]
      · have hj34' : 34 ≤ j.val := by omega
        have hlin := coeff40_type_eq_linear g ⟨j.val - 34, by omega⟩
        have hidx : (⟨34 + (j.val - 34), by omega⟩ : Fin 40) = j := by
          apply Fin.ext
          dsimp
          omega
        rw [hidx] at hlin
        rw [hlin]
        have htb := linearTypeOfWord_eq_of_typeOf o g ⟨j.val - 34, by omega⟩
        rw [htb]
        have hcp : coeffOfParams xb lane z (linearTypeOfType o t) j =
            linearTypeOfType o t ⟨j.val - 34, by omega⟩ := by
          simp [coeffOfParams, hj, hj24, hj34, hj15, hj24', hj34']
        rw [hcp]

theorem enumFixed_surjective (o : Output) (g : W40) :
    ∃ (t : KType) (xb lane : Nat) (z : Z10),
      xb < 32768 ∧ lane < 512 ∧ enumFixed o t xb lane z = g := by
  let t := typeOf o g
  let z := zOf g
  let xb := packBits 15 (fun i : Fin 15 => coeff40 g ⟨i.val, by omega⟩)
  let lane := packBits 9 (fun i : Fin 9 => coeff40 g ⟨15 + i.val, by omega⟩)
  refine ⟨t, xb, lane, z, packBits_lt 15 _, packBits_lt 9 _, ?_⟩
  unfold enumFixed
  have hcoeff := coeffOfParams_from_word o g
  change linCombWith B40 (coeffOfParams xb lane z (linearTypeOfType o t)) = g
  rw [hcoeff]
  exact linCombWith_B40_coeff40 g

def productList {α β : Type} (l1 : List α) (l2 : List β) : List (α × β) :=
  l1.flatMap fun a => l2.map fun b => (a, b)

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_productList {α β : Type} (l1 : List α) (l2 : List β) :
    (productList l1 l2).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp [productList]
  | cons a as ih =>
      simp only [productList, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons]
      change l2.length + (productList as l2).length = (as.length + 1) * l2.length
      rw [ih, Nat.add_comm (l2.length), Nat.succ_mul]

theorem nodup_map_of_injective_on {α β : Type} {l : List α} {f : α → β}
    (hN : l.Nodup)
    (h : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  revert hN h
  induction l with
  | nil => intro hN h; simp
  | cons a as ih =>
      intro hN h
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
        have hab : a = b := h a (by simp) b (by simp [hb]) hfb.symm
        have ha := (List.nodup_cons.mp hN).1
        exact ha (hab ▸ hb)
      · exact ih (List.nodup_cons.mp hN).2
          (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))

theorem productList_nodup {α β : Type} [DecidableEq α] :
    ∀ (l1 : List α) (l2 : List β), l1.Nodup → l2.Nodup →
      (productList l1 l2).Nodup := by
  intro l1
  induction l1 with
  | nil => intro l2 h1 h2; simp [productList]
  | cons a as ih =>
      intro l2 h1 h2
      have ha : a ∉ as := (List.nodup_cons.mp h1).1
      have has : as.Nodup := (List.nodup_cons.mp h1).2
      simp only [productList, List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · apply nodup_map_of_injective_on
        · exact h2
        intro x hx y hy hxy
        exact congrArg Prod.snd hxy
      · exact ih l2 has h2
      · intro x hx y hy hxy
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨a', ha', hmem'⟩
        rcases List.mem_map.mp hmem' with ⟨b', hb', hpair⟩
        have hfirst : a = a' := by
          cases hpair
          exact congrArg Prod.fst hxy
        exact ha (by rw [hfirst]; exact ha')

theorem countP_productList {α β : Type} (l1 : List α) (l2 : List β)
    (p : α → β → Bool) :
    (productList l1 l2).countP (fun q => p q.1 q.2) =
      (l1.map (fun a => l2.countP (fun b => p a b))).sum := by
  induction l1 with
  | nil => simp [productList]
  | cons a as ih =>
      rw [productList, List.flatMap_cons, List.countP_append]
      have h1 : (List.map (fun b : β => (a, b)) l2).countP
          (fun q : α × β => p q.1 q.2) = l2.countP (fun b => p a b) := by
        rw [List.countP_map]
        rfl
      rw [h1]
      change l2.countP (fun b => p a b) +
        (productList as l2).countP (fun q => p q.1 q.2) =
        l2.countP (fun b => p a b) +
          (as.map (fun a => l2.countP (fun b => p a b))).sum
      rw [ih]

theorem sum_map_countP_const {α : Type} (l1 : List α) (l2 : List β)
    (p : α → Bool) :
    (l1.map (fun a => l2.countP (fun _ => p a))).sum =
      l1.countP p * l2.length := by
  induction l1 with
  | nil => simp
  | cons a as ih =>
      have hc : l2.countP (fun _ => p a) = if p a then l2.length else 0 := by
        cases p a <;> simp
      simp [hc, ih, List.countP_cons, Nat.add_mul]
      split <;> omega

def allParamsList : List (Fin 64 × (Fin 32768 × (Fin 512 × Fin 1024))) :=
  productList (List.finRange 64)
    (productList (List.finRange 32768)
      (productList (List.finRange 512) (List.finRange 1024)))

theorem allParamsList_length : allParamsList.length = 2 ^ 40 := by
  simp [allParamsList, length_productList]

theorem allParamsList_nodup : allParamsList.Nodup := by
  apply productList_nodup
  apply List.nodup_finRange
  apply productList_nodup
  apply List.nodup_finRange
  apply productList_nodup
  apply List.nodup_finRange
  apply List.nodup_finRange

def kPredParam (p : Fin 64 × (Fin 32768 × (Fin 512 × Fin 1024))) : Bool :=
  KPred (KType.ofNat p.1.val) (BitVec.ofNat 10 p.2.2.2.val)

def kParamList : List (Fin 64 × (Fin 32768 × (Fin 512 × Fin 1024))) :=
  allParamsList.filter kPredParam

theorem kParamList_nodup : kParamList.Nodup :=
  List.filter_sublist.nodup allParamsList_nodup

theorem sum_map_eq_of_forall {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a, a ∈ l → f a = c) : (l.map f).sum = l.length * c := by
  have hm : l.map f = l.map (fun _ => c) := by
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons]
        rw [h a (by simp)]
        congr 1
        exact ih (fun x hx => h x (by simp [hx]))
  rw [hm, sum_map_const]

theorem sum_map_mul_const {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem countP_productList_pair {α β : Type} (l1 : List α) (l2 : List β)
    (p : α × β → Bool) :
    (productList l1 l2).countP p =
      (l1.map (fun a => l2.countP (fun b => p (a, b)))).sum := by
  simpa using countP_productList l1 l2 (fun a b => p (a, b))

theorem kParamList_length : kParamList.length = 13824 * 32768 * 512 := by
  rw [kParamList, ← List.countP_eq_length_filter]
  unfold allParamsList
  rw [countP_productList_pair]
  have hc1_eq : ∀ t : Fin 64,
      (productList (List.finRange 32768)
        (productList (List.finRange 512) (List.finRange 1024))).countP
        (fun q => kPredParam (t, q)) =
      32768 * (512 * kcount (KType.ofNat t.val)) := by
    intro t
    rw [countP_productList_pair]
    have hxb_eq : ∀ xb : Fin 32768,
        (productList (List.finRange 512) (List.finRange 1024)).countP
          (fun q => kPredParam (t, (xb, q))) =
        512 * kcount (KType.ofNat t.val) := by
      intro xb
      rw [countP_productList_pair]
      have hln : ∀ lane : Fin 512,
          (List.finRange 1024).countP (fun z => kPredParam (t, (xb, (lane, z)))) =
            kcount (KType.ofNat t.val) := by
        intro lane
        rfl
      rw [sum_map_eq_of_forall (List.finRange 512)
        (fun lane : Fin 512 => (List.finRange 1024).countP
          (fun z => kPredParam (t, (xb, (lane, z)))))
        (kcount (KType.ofNat t.val)) (fun lane _ => hln lane)]
      simp
    rw [sum_map_eq_of_forall (List.finRange 32768) _ _ (fun xb _ => hxb_eq xb)]
    simp
  have hf : (fun t : Fin 64 =>
      (productList (List.finRange 32768)
        (productList (List.finRange 512) (List.finRange 1024))).countP
        (fun q => kPredParam (t, q))) =
      (fun t : Fin 64 => 32768 * (512 * kcount (KType.ofNat t.val))) := by
    funext t
    exact hc1_eq t
  rw [hf]
  rw [show (List.finRange 64).map (fun t : Fin 64 =>
      32768 * (512 * kcount (KType.ofNat t.val))) =
      (List.finRange 64).map (fun t : Fin 64 =>
        (32768 * 512) * kcount (KType.ofNat t.val)) by
    congr 1
    funext t
    rw [Nat.mul_assoc]]
  rw [sum_map_mul_const]
  have hk : (List.finRange 64).map (fun t : Fin 64 => kcount (KType.ofNat t.val)) =
      kExpectedSizes := K_table_counts
  rw [hk, K_table_sum]



def ktypeEncode (t : KType) : Nat :=
  (if t.q0 then 1 else 0) + (if t.q3 then 2 else 0) +
  (if t.q4 then 4 else 0) + (if t.C then 8 else 0) +
  (if t.A then 16 else 0) + (if t.D then 32 else 0)

theorem ktypeEncode_lt (t : KType) : ktypeEncode t < 64 := by
  rcases t with ⟨q0, q3, q4, C, A, D⟩
  cases q0 <;> cases q3 <;> cases q4 <;> cases C <;> cases A <;> cases D <;> decide

theorem ofNat_ktypeEncode (t : KType) : KType.ofNat (ktypeEncode t) = t := by
  rcases t with ⟨q0, q3, q4, C, A, D⟩
  cases q0 <;> cases q3 <;> cases q4 <;> cases C <;> cases A <;> cases D <;> decide

def ktypeFin (t : KType) : Fin 64 := ⟨ktypeEncode t, ktypeEncode_lt t⟩

theorem KType_ofNat_fin_injective :
    ∀ a b : Fin 64, KType.ofNat a.val = KType.ofNat b.val → a = b := by
  decide

theorem Z10_ofNat_fin_injective :
    ∀ a b : Fin 1024, BitVec.ofNat 10 a.val = BitVec.ofNat 10 b.val → a = b := by
  intro a b h
  have hnat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hnat
  have ha : a.val < 2 ^ 10 := by
    have hpow : 2 ^ 10 = 1024 := by decide
    rw [hpow]
    exact a.isLt
  have hb : b.val < 2 ^ 10 := by
    have hpow : 2 ^ 10 = 1024 := by decide
    rw [hpow]
    exact b.isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact Fin.ext hnat

theorem bv10_ofNat_toNat (z : Z10) : BitVec.ofNat 10 z.toNat = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  simp [hi]

def enumParam (o : Output) (p : Fin 64 × (Fin 32768 × (Fin 512 × Fin 1024))) : W40 :=
  enumFixed o (KType.ofNat p.1.val) p.2.1.val p.2.2.1.val (BitVec.ofNat 10 p.2.2.2.val)

def kImageList (o : Output) : List W40 := kParamList.map (enumParam o)

theorem mem_productList {α β : Type} (l1 : List α) (l2 : List β) (a : α) (b : β) :
    (a, b) ∈ productList l1 l2 ↔ a ∈ l1 ∧ b ∈ l2 := by
  unfold productList
  rw [List.mem_flatMap]
  constructor
  · intro hm
    rcases hm with ⟨a', ha', hm'⟩
    rcases List.mem_map.mp hm' with ⟨b', hb', heq⟩
    cases heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem enumParam_injective_on_kParamList (o : Output) :
    ∀ a, a ∈ kParamList → ∀ b, b ∈ kParamList → enumParam o a = enumParam o b → a = b := by
  intro a ha b hb hab
  have hinj := enumFixed_injective o (KType.ofNat a.1.val) (KType.ofNat b.1.val)
    a.2.1.val b.2.1.val a.2.2.1.val b.2.2.1.val
    (BitVec.ofNat 10 a.2.2.2.val) (BitVec.ofNat 10 b.2.2.2.val)
    (by have := a.2.1.isLt; simpa using this)
    (by have := b.2.1.isLt; simpa using this)
    (by have := a.2.2.1.isLt; simpa using this)
    (by have := b.2.2.1.isLt; simpa using this)
    hab
  rcases hinj with ⟨ht, hxb, hlane, hz⟩
  have ht' : a.1 = b.1 := KType_ofNat_fin_injective a.1 b.1 ht
  have hxb' : a.2.1 = b.2.1 := Fin.ext hxb
  have hlane' : a.2.2.1 = b.2.2.1 := Fin.ext hlane
  have hz' : a.2.2.2 = b.2.2.2 := Z10_ofNat_fin_injective a.2.2.2 b.2.2.2 hz
  rcases a with ⟨a1, ax, al, az⟩
  rcases b with ⟨b1, bx, bl, bz⟩
  simp_all

theorem kImageList_nodup (o : Output) : (kImageList o).Nodup := by
  unfold kImageList
  apply nodup_map_of_injective_on kParamList_nodup
  exact enumParam_injective_on_kParamList o

theorem enumParam_KPredAt (o : Output) (p : Fin 64 × (Fin 32768 × (Fin 512 × Fin 1024)))
    (hp : kPredParam p = true) : KPredAt o (enumParam o p) := by
  unfold enumParam
  unfold KPredAt
  rw [typeOf_enumFixed, zOf_enumFixed]
  exact hp

theorem mem_kImageList_iff_KPredAt (o : Output) (g : W40) :
    g ∈ kImageList o ↔ KPredAt o g := by
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have hk : kPredParam p = true := (List.mem_filter.mp hp).2
    exact enumParam_KPredAt o p hk
  · intro hk
    obtain ⟨t, xb, lane, z, hxb, hlane, hg⟩ := enumFixed_surjective o g
    have hK : KPred t z = true := by
      unfold KPredAt at hk
      rw [← hg, typeOf_enumFixed, zOf_enumFixed] at hk
      exact hk
    let p : Fin 64 × (Fin 32768 × (Fin 512 × Fin 1024)) :=
      (ktypeFin t, (⟨xb, by simpa using hxb⟩, (⟨lane, by simpa using hlane⟩,
        ⟨z.toNat, z.isLt⟩)))
    have hz : BitVec.ofNat 10 z.toNat = z := bv10_ofNat_toNat z
    have ht : KType.ofNat (ktypeFin t).val = t := ofNat_ktypeEncode t
    have hpred : kPredParam p = true := by
      unfold kPredParam
      simpa [kPredParam, p, hz, ht] using hK
    have hpmem : p ∈ kParamList := by
      rw [kParamList, List.mem_filter]
      refine ⟨?_, hpred⟩
      simp only [allParamsList, mem_productList, List.mem_finRange, and_true, p]
    apply List.mem_map.mpr
    refine ⟨p, hpmem, ?_⟩
    simpa [enumParam, p, hz, ht] using hg

def ExactCard (p : W40 → Prop) (n : Nat) : Prop :=
  ∃ l : List W40, l.Nodup ∧ (∀ g, g ∈ l ↔ p g) ∧ l.length = n

theorem KPredAt_exact_card (o : Output) :
    ExactCard (KPredAt o) 231928233984 := by
  refine ⟨kImageList o, kImageList_nodup o, ?_, ?_⟩
  · intro g
    exact mem_kImageList_iff_KPredAt o g
  · rw [kImageList, List.length_map, kParamList_length]

end XSinV.Opt
