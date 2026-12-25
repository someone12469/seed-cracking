import XSinV.Opt.KTableData
import XSinV.Opt.KCoverCount

set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Linear algebra for the concrete K enumeration table

This module packages the 40 actual table vectors

`VP_HBASIS (15) ++ VP_LBASIS (9) ++ FT_ATOMS (10) ++ six type representatives`

and proves, by finite kernel checks on constants and generic list lemmas, that
they are a basis of `W40`.  The inverse is a fixed list of 40 dual masks.  No
external linear-algebra library is available in this core-only project, so the
small proof is written explicitly.
-/

namespace XSinV.Opt

/-! ## Boolean XOR helpers -/

def xorBools : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorBools bs

theorem xorBools_append (a b : List Bool) :
    xorBools (a ++ b) = (xorBools a ^^ xorBools b) := by
  induction a with
  | nil => simp [xorBools]
  | cons x xs ih => simp [xorBools, ih, Bool.xor_assoc]

theorem xorBools_eq_false_of_forall {l : List Bool}
    (h : ∀ b, b ∈ l → b = false) : xorBools l = false := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have ha : a = false := h a (by simp)
      have has : ∀ b, b ∈ as → b = false :=
        fun b hb => h b (by simp [hb])
      simp [xorBools, ha, ih has]

theorem xor_rearrange (a b c : Bool) :
    (((a ^^ b) ^^ c) = (a ^^ (c ^^ b))) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Linear combinations of a fixed family of 40 vectors -/

def linCombWith (W : Fin 40 → W40) (c : Fin 40 → Bool) : W40 :=
  (List.finRange 40).foldl
    (fun acc i => acc ^^^ (if c i then W i else 0#40)) 0#40

theorem bitParity_zero (is : List Nat) : bitParity (0#40) is = false := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [bitParity, ih]

theorem bitParity_if_then_else_word (b : Bool) (w : W40) (is : List Nat) :
    bitParity (if b then w else 0#40) is = (b && bitParity w is) := by
  cases b <;> simp [bitParity_zero]

theorem foldl_xor_shift (l : List (Fin 40)) (f : Fin 40 → Bool)
    (acc x : Bool) :
    l.foldl (fun a i => a ^^ f i) (acc ^^ x) =
      (l.foldl (fun a i => a ^^ f i) acc ^^ x) := by
  induction l generalizing acc with
  | nil => rfl
  | cons i is ih =>
      simp only [List.foldl_cons]
      have hre : ((acc ^^ x) ^^ f i) = ((acc ^^ f i) ^^ x) := by
        cases acc <;> cases x <;> cases f i <;> rfl
      rw [hre]
      rw [ih (acc ^^ f i)]

theorem bitParity_foldl_linComb (l : List (Fin 40)) (acc0 : W40)
    (W : Fin 40 → W40) (c : Fin 40 → Bool) (is : List Nat) :
    bitParity (l.foldl (fun acc i => acc ^^^ (if c i then W i else 0#40)) acc0) is =
      (bitParity acc0 is ^^
        l.foldl (fun a i => a ^^ (c i && bitParity (W i) is)) false) := by
  induction l generalizing acc0 with
  | nil => simp
  | cons idx rest ih =>
      simp only [List.foldl_cons]
      rw [ih (acc0 ^^^ (if c idx then W idx else 0#40))]
      rw [bitParity_xor, bitParity_if_then_else_word]
      rw [foldl_xor_shift rest (fun j => c j && bitParity (W j) is) false
        (c idx && bitParity (W idx) is)]
      exact xor_rearrange (bitParity acc0 is) (c idx && bitParity (W idx) is)
        (rest.foldl (fun a j => a ^^ (c j && bitParity (W j) is)) false)

theorem bitParity_linCombWith (W : Fin 40 → W40) (c : Fin 40 → Bool)
    (is : List Nat) :
    bitParity (linCombWith W c) is =
      (List.finRange 40).foldl
        (fun a i => a ^^ (c i && bitParity (W i) is)) false := by
  unfold linCombWith
  rw [bitParity_foldl_linComb]
  simp [bitParity_zero]

/-! ## The actual 40 table vectors and their dual masks -/

def atomList : List W40 := List.ofFn atom

/-- Six type representatives with zero normalized atom-coordinate z. -/
def typeRepList : List W40 :=
  [1#40 <<< 16, 1#40 <<< 37, 1#40 <<< 38, 1#40 <<< 11, 1#40 <<< 13, 1#40 <<< 2]

def basis40List : List W40 :=
  vpBlockBasisList ++ vpLaneBasisList ++ atomList ++ typeRepList

/-- Dual functionals: 15 H pivots, 9 L pivots, 10 dual atom masks, 6 linear type forms. -/
def dual40List : List W40 := [
  0x0000000200#40, 0x0000000400#40, 0x0000008000#40, 0x0000001000#40,
  0x0000004000#40, 0x0000020000#40, 0x0000040000#40, 0x0000080000#40,
  0x0000100000#40, 0x0000200000#40, 0x0004000000#40, 0x0008000000#40,
  0x0100000000#40, 0x0800000000#40, 0x8000000000#40, 0x0000000001#40,
  0x0000000002#40, 0x0010200000#40, 0x0000000008#40, 0x0000000010#40,
  0x0000000020#40, 0x0000000040#40, 0x0000000080#40, 0x0000000100#40,
  0x0200000000#40, 0x0000800000#40, 0x1400000000#40, 0x0002000000#40,
  0x0040400000#40, 0x0020000000#40, 0x0081000000#40, 0x1000000000#40,
  0x0080800000#40, 0x0060000000#40, 0x0000010000#40, 0x2200000000#40,
  0x4400000000#40, 0x0000008800#40, 0x0000002000#40, 0x0010200004#40
]

def B40 (i : Fin 40) : W40 := basis40List.getD i.val 0#40
def D40 (j : Fin 40) : W40 := dual40List.getD j.val 0#40

/-- Pairing of two 40-bit words, as the parity of the common set bits. -/
def dot40 (x y : W40) : Bool :=
  (List.finRange 40).foldl
    (fun a i => a ^^ (x.getLsbD i.val && y.getLsbD i.val)) false

theorem dot40_symm (x y : W40) : dot40 x y = dot40 y x := by
  unfold dot40
  have aux : ∀ (l : List (Fin 40)) (acc : Bool),
      l.foldl (fun a i => a ^^ (x.getLsbD i.val && y.getLsbD i.val)) acc =
      l.foldl (fun a i => a ^^ (y.getLsbD i.val && x.getLsbD i.val)) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i is ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [Bool.and_comm (x.getLsbD i.val) (y.getLsbD i.val)]
        exact ih (acc ^^ (y.getLsbD i.val && x.getLsbD i.val))
  exact aux (List.finRange 40) false

/-! ## Relating the fold pairing to `bitParity` and the dual masks -/

def wordMask (m : W40) : List Nat :=
  (List.finRange 40).filterMap
    (fun i => if m.getLsbD i.val then some i.val else none)

theorem bitParity_filterMap_mask (l : List (Fin 40)) (x y : W40) :
    bitParity x (l.filterMap
      (fun i => if y.getLsbD i.val then some i.val else none)) =
      l.foldl (fun a i => a ^^
        (x.getLsbD i.val && y.getLsbD i.val)) false := by
  induction l with
  | nil => rfl
  | cons i is ih =>
      simp only [List.filterMap_cons, List.foldl_cons]
      cases h : y.getLsbD i.val with
      | false => simpa [h] using ih
      | true =>
          simp only [h, ↓reduceIte, Bool.and_true]
          rw [bitParity, ih]
          rw [foldl_xor_shift is (fun j : Fin 40 =>
            x.getLsbD j.val && y.getLsbD j.val) false (x.getLsbD i.val)]
          rw [Bool.xor_comm (x.getLsbD i.val)]

theorem dot40_eq_bitParity_wordMask (x y : W40) :
    dot40 x y = bitParity x (wordMask y) := by
  unfold dot40 wordMask
  exact (bitParity_filterMap_mask (List.finRange 40) x y).symm

theorem dot40_B40_D40_pair : ∀ i j : Fin 40,
    dot40 (B40 i) (D40 j) = decide (i = j) := by
  decide

/-! ## A left inverse of `linCombWith B40` -/

theorem foldl_xor_false_of_forall (l : List (Fin 40)) (f : Fin 40 → Bool)
    (h : ∀ i, i ∈ l → f i = false) :
    l.foldl (fun a i => a ^^ f i) false = false := by
  induction l with
  | nil => rfl
  | cons i is ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [h i (by simp)]
      exact ih (fun j hj => h j (by simp [hj]))

theorem foldl_xor_indicator (l : List (Fin 40)) (hN : l.Nodup)
    (f : Fin 40 → Bool) {j : Fin 40} (hj : j ∈ l) :
    l.foldl (fun a i => a ^^ (f i && decide (i = j))) false = f j := by
  induction l with
  | nil => cases hj
  | cons a as ih =>
      have han : a ∉ as := (List.nodup_cons.mp hN).1
      have hNs : as.Nodup := (List.nodup_cons.mp hN).2
      by_cases hmem : a = j
      · -- `a = j`
        have htail : as.foldl
            (fun a i => a ^^ (f i && decide (i = j))) false = false := by
          apply foldl_xor_false_of_forall
          intro i hi
          have hne : i ≠ j := by
            intro hij
            apply han
            have hai : a = i := hmem.trans hij.symm
            rw [hai]
            exact hi
          simp [hne]
        rw [List.foldl_cons]
        rw [foldl_xor_shift as (fun i => f i && decide (i = j)) false
          (f a && decide (a = j))]
        have hhead : (f a && decide (a = j)) = f j := by simp [hmem]
        rw [htail, Bool.false_xor, hhead]
      · have hja : j ∈ as := by
          rcases List.mem_cons.mp hj with h | h
          · exact False.elim (hmem h.symm)
          · exact h
        simp only [List.foldl_cons, Bool.false_xor]
        have head : (f a && decide (a = j)) = false := by simp [hmem]
        simpa [head] using ih hNs hja

theorem mem_finRange_self (j : Fin 40) : j ∈ List.finRange 40 := by
  simp

theorem dot40_linCombWith (W : Fin 40 → W40) (c : Fin 40 → Bool) (y : W40) :
    dot40 (linCombWith W c) y =
      (List.finRange 40).foldl
        (fun a i => a ^^ (c i && dot40 (W i) y)) false := by
  rw [dot40_eq_bitParity_wordMask, bitParity_linCombWith]
  simp only [← dot40_eq_bitParity_wordMask]

/-- `dot40 (linCombWith B40 c) (D40 j) = c j`. -/
theorem dot40_linCombWith_B40 (c : Fin 40 → Bool) (j : Fin 40) :
    dot40 (linCombWith B40 c) (D40 j) = c j := by
  rw [dot40_linCombWith]
  have hfold := foldl_xor_indicator (List.finRange 40) (List.nodup_finRange 40)
    (fun i => c i && decide (i = j)) (mem_finRange_self j)
  simpa [dot40_B40_D40_pair] using hfold

def coeff40 (g : W40) : Fin 40 → Bool := fun j => dot40 g (D40 j)

theorem coeff40_linCombWith_B40 (c : Fin 40 → Bool) (j : Fin 40) :
    coeff40 (linCombWith B40 c) j = c j :=
  dot40_linCombWith_B40 c j

theorem linCombWith_B40_injective : Function.Injective (linCombWith B40) := by
  intro c d h
  funext j
  have hc := coeff40_linCombWith_B40 c j
  have hd := coeff40_linCombWith_B40 d j
  rw [h] at hc
  exact hc.symm.trans hd

/-! ## The dual family also spans: explicit inverse rows -/

/-- Each row expresses the unit bit e_k as an XOR of the 40 dual masks D40. -/
def dualInverseRows : List W40 := [
  0x0000008000#40, 0x0000010000#40, 0x8000020000#40, 0x0000040000#40,
  0x0000080000#40, 0x0000100000#40, 0x0000200000#40, 0x0000400000#40,
  0x0000800000#40, 0x0000000001#40, 0x0000000002#40, 0x2000000004#40,
  0x0000000008#40, 0x4000000000#40, 0x0000000010#40, 0x0000000004#40,
  0x0400000000#40, 0x0000000020#40, 0x0000000040#40, 0x0000000080#40,
  0x0000000100#40, 0x0000000200#40, 0x0230000000#40, 0x0002000000#40,
  0x0142000000#40, 0x0008000000#40, 0x0000000400#40, 0x0000000800#40,
  0x0000020200#40, 0x0020000000#40, 0x0220000000#40, 0x0102000000#40,
  0x0000001000#40, 0x0001000000#40, 0x0084000000#40, 0x0000002000#40,
  0x0080000000#40, 0x0801000000#40, 0x1084000000#40, 0x0000004000#40
]

def dualInvBits (k : Fin 40) : Fin 40 → Bool :=
  fun i => (dualInverseRows.getD k.val 0#40).getLsbD i.val

def standardBit (k : Fin 40) : W40 := 1#40 <<< k.val

theorem dualInverseRows_spec :
    ∀ k : Fin 40, linCombWith D40 (dualInvBits k) = standardBit k := by
  decide

theorem wordMask_standardBit :
    ∀ k : Fin 40, wordMask (standardBit k) = [k.val] := by
  decide

theorem dot40_standardBit (x : W40) (k : Fin 40) :
    dot40 x (standardBit k) = x.getLsbD k.val := by
  rw [dot40_eq_bitParity_wordMask, wordMask_standardBit k]
  simp [bitParity]

theorem dot40_eq_zero_of_dual_zero (h : W40)
    (hh : ∀ j : Fin 40, dot40 h (D40 j) = false) : h = 0#40 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let kk : Fin 40 := ⟨k, hk⟩
  have hdot := dot40_standardBit h kk
  rw [← dualInverseRows_spec kk] at hdot
  rw [← hdot]
  rw [← dot40_symm]
  rw [dot40_linCombWith]
  have hfold : (List.finRange 40).foldl
      (fun a i => a ^^ (dualInvBits kk i && dot40 (D40 i) h)) false = false := by
    apply foldl_xor_false_of_forall
    intro i hi
    rw [dot40_symm]
    rw [hh i]
    simp
  rw [hfold]
  simp

theorem dot40_xor_left (x y z : W40) :
    dot40 (x ^^^ y) z = (dot40 x z ^^ dot40 y z) := by
  rw [dot40_eq_bitParity_wordMask, dot40_eq_bitParity_wordMask,
    dot40_eq_bitParity_wordMask, bitParity_xor]

/-- The explicit right inverse: combining the actual basis with dual
coefficients recovers every 40-bit word. -/
theorem linCombWith_B40_coeff40 (g : W40) :
    linCombWith B40 (coeff40 g) = g := by
  let x := linCombWith B40 (coeff40 g)
  have hxw : x ^^^ g = 0#40 := by
    apply dot40_eq_zero_of_dual_zero
    intro j
    rw [dot40_xor_left]
    have hx : dot40 x (D40 j) = coeff40 g j :=
      dot40_linCombWith_B40 (coeff40 g) j
    rw [hx, coeff40]
    exact Bool.xor_self _
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hbit := congrArg (fun w : W40 => w.getLsbD k) hxw
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hbit
  cases hxk : x.getLsbD k <;> cases hgk : g.getLsbD k <;> simp_all

end XSinV.Opt
