import XSinV.Circuit.M1
import XSinV.Opt.CanonicalA0

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Kernel-only structural proof of H1

This module reduces H1 to 384-dimensional GF(2) linear algebra over six
64-bit atom families and 216 carry-recurrence equations.

Every canonical wire bit of `canonicalWires s` is an affine (in fact
linear) combination over GF(2) of:

* the 128 input bits `lo[i]`, `hi[i]`;
* the 256 carry bits `ca1[i]`, `cb1[i]`, `ca2[i]`, `cb2[i]`.

This follows from the binary addition bit theorem `BitVec.getLsbD_add` and
the carry recurrence `BitVec.carry_succ`.  In those 384 coordinates:

* all 384 XOR/copy gates of the generated 600-gate cutset are linear
  identities (checked by kernel `decide` on 384-bit coefficient vectors);
* all 212 majority gates and all 4 AND gates are instances of the standard
  ripple-carry recurrence (checked by kernel `decide` on gate shapes).

No `bv_decide`, `native_decide`, or new axiom is used.
-/

namespace XSinV

namespace H1Kernel

/-! ## XOR folds over `List.range` -/

def xorFold {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldl (fun a x => a ^^ f x) false

theorem xorFold_nil {α : Type} (f : α → Bool) : xorFold [] f = false := rfl

theorem xorFold_init {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun a x => a ^^ f x) init = (init ^^ xorFold l f) := by
  induction l generalizing init with
  | nil => simp [xorFold]
  | cons a as ih =>
      rw [List.foldl_cons, ih]
      have hcons : xorFold (a :: as) f = (f a ^^ xorFold as f) := by
        unfold xorFold
        rw [List.foldl_cons, ih (init := false)]
        simp only [Bool.false_xor]
        exact ih (init := f a)
      rw [hcons]
      simp only [Bool.xor_assoc]

theorem xorFold_cons {α : Type} (a : α) (as : List α) (f : α → Bool) :
    xorFold (a :: as) f = (f a ^^ xorFold as f) := by
  unfold xorFold
  rw [List.foldl_cons, xorFold_init]
  simp only [Bool.false_xor]
  rfl

theorem xorFold_append {α : Type} (l₁ l₂ : List α) (f : α → Bool) :
    xorFold (l₁ ++ l₂) f = (xorFold l₁ f ^^ xorFold l₂ f) := by
  unfold xorFold
  rw [List.foldl_append, xorFold_init]
  rfl

theorem xorFold_congr {α : Type} (l : List α) {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : xorFold l f = xorFold l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [xorFold_cons, xorFold_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem xorFold_false {α : Type} (l : List α) :
    xorFold l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [xorFold_cons, ih]; simp

theorem xorFold_eq_false_of {α : Type} (l : List α) (f : α → Bool)
    (h : ∀ x ∈ l, f x = false) : xorFold l f = false := by
  rw [xorFold_congr l (g := fun _ => false) (fun x hx => h x hx)]
  exact xorFold_false l

theorem xorFold_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorFold l (fun x => f x ^^ g x) = (xorFold l f ^^ xorFold l g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [xorFold_cons, xorFold_cons, xorFold_cons, ih]
      simp only [Bool.xor_assoc, Bool.xor_left_comm]

/-- A range fold of a predicate that is true only at `t` evaluates to `v t`. -/
theorem xorFold_range_eq_single (n t : Nat) (ht : t < n) (v : Nat → Bool) :
    xorFold (List.range n) (fun j => decide (j = t) && v j) = v t := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, xorFold_append]
      by_cases h : t < n
      · rw [ih h]
        have hnt : ¬ n = t := by omega
        rw [xorFold_cons, xorFold_nil]
        simp [hnt]
      · have htn : t = n := by omega
        subst htn
        have hleft : xorFold (List.range t) (fun j => decide (j = t) && v j) = false := by
          apply xorFold_eq_false_of
          intro j hj
          have hjlt : j < t := List.mem_range.mp hj
          simp [show j ≠ t by omega]
        rw [hleft]
        rw [xorFold_cons]
        simp [xorFold_nil]

/-! ## Atom words and their bit semantics -/

def tW (s : State) : W64 := s.lo ^^^ s.hi
def lo2W (s : State) : W64 := rotl s.lo 49 ^^^ tW s ^^^ (tW s <<< 21)
def hi2W (s : State) : W64 := rotl (tW s) 28
def sum1W (s : State) : W64 := s.lo + s.hi
def rot1W (s : State) : W64 := rotl (sum1W s) 17
def out1W (s : State) : W64 := rot1W s + s.lo
def ca1W (s : State) : W64 := carryMask s.lo s.hi (sum1W s)
def cb1W (s : State) : W64 := carryMask (rot1W s) s.lo (out1W s)
def sum2W (s : State) : W64 := lo2W s + hi2W s
def rot2W (s : State) : W64 := rotl (sum2W s) 17
def out2W (s : State) : W64 := rot2W s + lo2W s
def ca2W (s : State) : W64 := carryMask (lo2W s) (hi2W s) (sum2W s)
def cb2W (s : State) : W64 := carryMask (rot2W s) (lo2W s) (out2W s)

/-- Value of atom `(k,i)`: 0=lo, 1=hi, 2=ca1, 3=cb1, 4=ca2, 5=cb2. -/
def atomVal (s : State) (k i : Nat) : Bool :=
  match k with
  | 0 => s.lo.getLsbD i
  | 1 => s.hi.getLsbD i
  | 2 => (ca1W s).getLsbD i
  | 3 => (cb1W s).getLsbD i
  | 4 => (ca2W s).getLsbD i
  | 5 => (cb2W s).getLsbD i
  | _ => false

/-- The 384-dimensional GF(2) coefficient bit at atom `(k,i)`. -/
def atom384 (k i : Nat) : BitVec 384 := BitVec.twoPow 384 (k * 64 + i)

theorem atom384_getLsbD {k i j : Nat} (hk : k < 6) (hi : i < 64) (hj : j < 384) :
    (atom384 k i).getLsbD j = decide (k * 64 + i = j) := by
  unfold atom384
  rw [BitVec.getLsbD_twoPow]
  have hlt : k * 64 + i < 384 := by omega
  simp [hlt]

/-- GF(2) evaluation of a 384-bit coefficient vector against a state. -/
def linEval (c : BitVec 384) (s : State) : Bool :=
  xorFold (List.range 6) fun k =>
    xorFold (List.range 64) fun i =>
      c.getLsbD (k * 64 + i) && atomVal s k i

theorem linEval_xor (a b : BitVec 384) (s : State) :
    linEval (a ^^^ b) s = (linEval a s ^^ linEval b s) := by
  unfold linEval
  have h1 : (fun k => xorFold (List.range 64) fun i =>
      (a ^^^ b).getLsbD (k * 64 + i) && atomVal s k i) =
      (fun k => xorFold (List.range 64) fun i =>
        (a.getLsbD (k * 64 + i) && atomVal s k i) ^^
          (b.getLsbD (k * 64 + i) && atomVal s k i)) := by
    funext k
    apply xorFold_congr
    intro i _
    rw [BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
  rw [h1]
  simp only [xorFold_xor]

theorem linEval_zero (s : State) : linEval (0#384) s = false := by
  unfold linEval
  apply xorFold_eq_false_of
  intro k _
  apply xorFold_eq_false_of
  intro i _
  simp

theorem linEval_atom {k i : Nat} (hk : k < 6) (hi : i < 64) (s : State) :
    linEval (atom384 k i) s = atomVal s k i := by
  unfold linEval
  have hinner : ∀ k', k' < 6 →
      xorFold (List.range 64) (fun i' =>
        (atom384 k i).getLsbD (k' * 64 + i') && atomVal s k' i') =
        (if k' = k then atomVal s k i else false) := by
    intro k' hk'
    by_cases hkk : k' = k
    · rw [hkk, if_pos rfl]
      calc
        xorFold (List.range 64) (fun i' =>
            (atom384 k i).getLsbD (k * 64 + i') && atomVal s k i') =
            xorFold (List.range 64) (fun i' => decide (i' = i) && atomVal s k i') := by
          apply xorFold_congr
          intro i' hi'
          have hi'lt : i' < 64 := List.mem_range.mp hi'
          rw [atom384_getLsbD (k := k) (i := i) (j := k * 64 + i') hk hi (by omega)]
          by_cases hii : i' = i
          · subst hii; simp
          · have hne : i ≠ i' := by omega
            simp [hii, hne]
        _ = atomVal s k i := xorFold_range_eq_single 64 i hi (fun i' => atomVal s k i')
    · rw [if_neg hkk]
      apply xorFold_eq_false_of
      intro i' hi'
      have hi'lt : i' < 64 := List.mem_range.mp hi'
      have hne : ¬ (k * 64 + i = k' * 64 + i') := by omega
      rw [atom384_getLsbD (k := k) (i := i) (j := k' * 64 + i') hk hi (by omega)]
      simp [hne]
  have houter : (fun k' => xorFold (List.range 64) fun i' =>
      (atom384 k i).getLsbD (k' * 64 + i') && atomVal s k' i') =
      (fun k' => if k' = k then atomVal s k i else false) := by
    funext k'
    by_cases hk' : k' < 6
    · exact hinner k' hk'
    · have hk6 : ¬ k' < 6 := hk'
      have hfalse : xorFold (List.range 64) (fun i' =>
          (atom384 k i).getLsbD (k' * 64 + i') && atomVal s k' i') = false := by
        apply xorFold_eq_false_of
        intro i' hi'
        have hi'lt : i' < 64 := List.mem_range.mp hi'
        have hbit : (atom384 k i).getLsbD (k' * 64 + i') = false := by
          unfold atom384
          rw [BitVec.getLsbD_twoPow]
          have hne : ¬ (k * 64 + i = k' * 64 + i') := by omega
          simp [hne]
        simp [hbit]
      rw [hfalse]
      have hne : k' ≠ k := by omega
      simp [hne]
  rw [houter]
  have hpred : (fun k' => if k' = k then atomVal s k i else false) =
      (fun k' => decide (k' = k) && atomVal s k i) := by
    funext k'; by_cases h : k' = k <;> simp [h]
  rw [hpred]
  exact xorFold_range_eq_single 6 k hk (fun _ => atomVal s k i)

/-! ## Linear coefficient of every canonical wire -/

def coefLo (i : Nat) : BitVec 384 := atom384 0 i
def coefHi (i : Nat) : BitVec 384 := atom384 1 i
def coefCa1 (i : Nat) : BitVec 384 := atom384 2 i
def coefCb1 (i : Nat) : BitVec 384 := atom384 3 i
def coefCa2 (i : Nat) : BitVec 384 := atom384 4 i
def coefCb2 (i : Nat) : BitVec 384 := atom384 5 i

def coefT (i : Nat) : BitVec 384 := coefLo i ^^^ coefHi i

def coefSum1 (i : Nat) : BitVec 384 :=
  coefLo i ^^^ coefHi i ^^^ (if i = 0 then 0#384 else coefCa1 (i - 1))

def coefRot1 (i : Nat) : BitVec 384 := coefSum1 ((i + 47) % 64)

def coefOut1 (i : Nat) : BitVec 384 :=
  coefRot1 i ^^^ coefLo i ^^^ (if i = 0 then 0#384 else coefCb1 (i - 1))

def coefLo2 (i : Nat) : BitVec 384 :=
  coefLo ((i + 15) % 64) ^^^ coefT i ^^^
    (if i < 21 then 0#384 else coefT (i - 21))

def coefHi2 (i : Nat) : BitVec 384 := coefT ((i + 36) % 64)

def coefSum2 (i : Nat) : BitVec 384 :=
  coefLo2 i ^^^ coefHi2 i ^^^ (if i = 0 then 0#384 else coefCa2 (i - 1))

def coefRot2 (i : Nat) : BitVec 384 := coefSum2 ((i + 47) % 64)

def coefOut2 (i : Nat) : BitVec 384 :=
  coefRot2 i ^^^ coefLo2 i ^^^ (if i = 0 then 0#384 else coefCb2 (i - 1))

def coeff (w : Wire) : BitVec 384 :=
  match w.1 with
  | .S1_lo => coefLo w.2.val
  | .S1_hi => coefHi w.2.val
  | .S1_ca => coefCa1 w.2.val
  | .S1_is => coefSum1 w.2.val
  | .S1_cb => coefCb1 w.2.val
  | .S1_out => coefOut1 w.2.val
  | .S2_lo => coefLo2 w.2.val
  | .S2_hi => coefHi2 w.2.val
  | .S2_ca => coefCa2 w.2.val
  | .S2_is => coefSum2 w.2.val
  | .S2_cb => coefCb2 w.2.val
  | .S2_out => coefOut2 w.2.val

/-! ## Bit-index arithmetic of rotations -/

theorem rotl_getLsbD (x : W64) (k i : Nat) (hk : k < 64) (hi : i < 64) :
    (rotl x k).getLsbD i = x.getLsbD ((i + (64 - k)) % 64) := by
  unfold rotl
  rw [BitVec.getLsbD_rotateLeft]
  rw [Nat.mod_eq_of_lt hk]
  by_cases h : i < k
  · rw [if_pos h]
    have hlt : i + (64 - k) < 64 := by omega
    congr 1
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [if_neg h]
    rw [show decide (i < 64) = true from decide_eq_true hi, Bool.true_and]
    congr 1
    have hEq : i + (64 - k) = (i - k) + 64 := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem rotl17_getLsbD (x : W64) (i : Nat) (hi : i < 64) :
    (rotl x 17).getLsbD i = x.getLsbD ((i + 47) % 64) := by
  simpa using rotl_getLsbD x 17 i (by decide) hi

theorem rotl28_getLsbD (x : W64) (i : Nat) (hi : i < 64) :
    (rotl x 28).getLsbD i = x.getLsbD ((i + 36) % 64) := by
  simpa using rotl_getLsbD x 28 i (by decide) hi

theorem rotl49_getLsbD (x : W64) (i : Nat) (hi : i < 64) :
    (rotl x 49).getLsbD i = x.getLsbD ((i + 15) % 64) := by
  simpa using rotl_getLsbD x 49 i (by decide) hi

/-! ## Evaluating the linear coefficient maps -/

theorem linEval_coefLo (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefLo i) s = s.lo.getLsbD i := by
  unfold coefLo
  rw [linEval_atom (by decide) hi]
  simp [atomVal]

theorem linEval_coefHi (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefHi i) s = s.hi.getLsbD i := by
  unfold coefHi
  rw [linEval_atom (by decide) hi]
  simp [atomVal]

theorem linEval_coefCa1 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefCa1 i) s = (ca1W s).getLsbD i := by
  unfold coefCa1
  rw [linEval_atom (by decide) hi]
  simp [atomVal]

theorem linEval_coefCb1 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefCb1 i) s = (cb1W s).getLsbD i := by
  unfold coefCb1
  rw [linEval_atom (by decide) hi]
  simp [atomVal]

theorem linEval_coefCa2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefCa2 i) s = (ca2W s).getLsbD i := by
  unfold coefCa2
  rw [linEval_atom (by decide) hi]
  simp [atomVal]

theorem linEval_coefCb2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefCb2 i) s = (cb2W s).getLsbD i := by
  unfold coefCb2
  rw [linEval_atom (by decide) hi]
  simp [atomVal]

theorem linEval_coefT (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefT i) s = (s.lo.getLsbD i ^^ s.hi.getLsbD i) := by
  unfold coefT
  rw [linEval_xor, linEval_coefLo s i hi, linEval_coefHi s i hi]

theorem linEval_coefSum1 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefSum1 i) s =
      (s.lo.getLsbD i ^^ (s.hi.getLsbD i ^^
        (if i = 0 then false else (ca1W s).getLsbD (i - 1)))) := by
  unfold coefSum1
  rw [linEval_xor, linEval_xor, linEval_coefLo s i hi, linEval_coefHi s i hi]
  by_cases h : i = 0
  · rw [if_pos h, if_pos h, linEval_zero]
    simp
  · rw [if_neg h, if_neg h, linEval_coefCa1 s (i - 1) (by omega)]
    simp only [Bool.xor_assoc]

theorem linEval_coefRot1 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefRot1 i) s =
      linEval (coefSum1 ((i + 47) % 64)) s := rfl

theorem linEval_coefOut1 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefOut1 i) s =
      (linEval (coefRot1 i) s ^^ (s.lo.getLsbD i ^^
        (if i = 0 then false else (cb1W s).getLsbD (i - 1)))) := by
  unfold coefOut1
  rw [linEval_xor, linEval_xor, linEval_coefLo s i hi]
  by_cases h : i = 0
  · rw [if_pos h, if_pos h, linEval_zero]
    simp
  · rw [if_neg h, if_neg h, linEval_coefCb1 s (i - 1) (by omega)]
    simp only [Bool.xor_assoc]

theorem linEval_coefLo2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefLo2 i) s =
      (s.lo.getLsbD ((i + 15) % 64) ^^
        (s.lo.getLsbD i ^^ s.hi.getLsbD i) ^^
        (if i < 21 then false else
          (s.lo.getLsbD (i - 21) ^^ s.hi.getLsbD (i - 21)))) := by
  unfold coefLo2
  rw [linEval_xor, linEval_xor, linEval_coefLo s ((i + 15) % 64) (by omega),
    linEval_coefT s i hi]
  by_cases h : i < 21
  · rw [if_pos h, if_pos h, linEval_zero]
  · rw [if_neg h, if_neg h, linEval_coefT s (i - 21) (by omega)]

theorem linEval_coefHi2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefHi2 i) s =
      (s.lo.getLsbD ((i + 36) % 64) ^^ s.hi.getLsbD ((i + 36) % 64)) := by
  unfold coefHi2
  rw [linEval_coefT s ((i + 36) % 64) (by omega)]

theorem linEval_coefSum2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefSum2 i) s =
      (linEval (coefLo2 i) s ^^ (linEval (coefHi2 i) s ^^
        (if i = 0 then false else (ca2W s).getLsbD (i - 1)))) := by
  unfold coefSum2
  rw [linEval_xor, linEval_xor]
  by_cases h : i = 0
  · rw [if_pos h, if_pos h, linEval_zero]
    simp
  · rw [if_neg h, if_neg h, linEval_coefCa2 s (i - 1) (by omega)]
    simp only [Bool.xor_assoc]

theorem linEval_coefRot2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefRot2 i) s =
      linEval (coefSum2 ((i + 47) % 64)) s := rfl

theorem linEval_coefOut2 (s : State) (i : Nat) (hi : i < 64) :
    linEval (coefOut2 i) s =
      (linEval (coefRot2 i) s ^^ (linEval (coefLo2 i) s ^^
        (if i = 0 then false else (cb2W s).getLsbD (i - 1)))) := by
  unfold coefOut2
  rw [linEval_xor, linEval_xor]
  by_cases h : i = 0
  · rw [if_pos h, if_pos h, linEval_zero]
    simp
  · rw [if_neg h, if_neg h, linEval_coefCb2 s (i - 1) (by omega)]
    simp only [Bool.xor_assoc]

/-! ## Bit semantics of the canonical wire families -/

theorem sum1W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (sum1W s).getLsbD i = linEval (coefSum1 i) s := by
  unfold sum1W
  rw [BitVec.getLsbD_add hi, linEval_coefSum1 s i hi]
  by_cases h0 : i = 0
  · rw [h0]
    simp [BitVec.carry_zero]
  · rw [if_neg h0]
    have hc : BitVec.carry i s.lo s.hi false = (ca1W s).getLsbD (i - 1) := by
      unfold ca1W
      change BitVec.carry i s.lo s.hi false =
        (carryMask s.lo s.hi (s.lo + s.hi)).getLsbD (i - 1)
      rw [XSinV.Opt.carryMask_getLsbD s.lo s.hi (i - 1) (by omega)]
      congr 1
      omega
    rw [hc]

theorem rot1W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (rot1W s).getLsbD i = linEval (coefRot1 i) s := by
  unfold rot1W
  rw [rotl17_getLsbD (sum1W s) i hi, linEval_coefRot1 s i hi]
  exact sum1W_getLsbD s ((i + 47) % 64) (by omega)

theorem out1W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (out1W s).getLsbD i = linEval (coefOut1 i) s := by
  unfold out1W
  rw [BitVec.getLsbD_add hi, linEval_coefOut1 s i hi, rot1W_getLsbD s i hi]
  by_cases h0 : i = 0
  · rw [h0]
    simp [BitVec.carry_zero]
  · rw [if_neg h0]
    have hc : BitVec.carry i (rot1W s) s.lo false = (cb1W s).getLsbD (i - 1) := by
      unfold cb1W
      change BitVec.carry i (rot1W s) s.lo false =
        (carryMask (rot1W s) s.lo (rot1W s + s.lo)).getLsbD (i - 1)
      rw [XSinV.Opt.carryMask_getLsbD (rot1W s) s.lo (i - 1) (by omega)]
      congr 1
      omega
    rw [hc]

theorem lo2W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (lo2W s).getLsbD i = linEval (coefLo2 i) s := by
  unfold lo2W
  rw [linEval_coefLo2 s i hi]
  simp only [BitVec.getLsbD_xor]
  rw [rotl49_getLsbD s.lo i hi]
  have hT : (tW s).getLsbD i = (s.lo.getLsbD i ^^ s.hi.getLsbD i) := by
    unfold tW
    rw [BitVec.getLsbD_xor]
  rw [hT]
  have hShift : (tW s <<< 21).getLsbD i =
      (if i < 21 then false else
        (s.lo.getLsbD (i - 21) ^^ s.hi.getLsbD (i - 21))) := by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h : i < 21
    · simp [h]
    · simp [h, hi, tW, BitVec.getLsbD_xor]
  rw [hShift]

theorem hi2W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (hi2W s).getLsbD i = linEval (coefHi2 i) s := by
  unfold hi2W
  rw [linEval_coefHi2 s i hi, rotl28_getLsbD _ _ hi]
  unfold tW
  rw [BitVec.getLsbD_xor]

theorem sum2W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (sum2W s).getLsbD i = linEval (coefSum2 i) s := by
  unfold sum2W
  rw [BitVec.getLsbD_add hi, linEval_coefSum2 s i hi,
    lo2W_getLsbD s i hi, hi2W_getLsbD s i hi]
  by_cases h0 : i = 0
  · rw [h0]
    simp [BitVec.carry_zero]
  · rw [if_neg h0]
    have hc : BitVec.carry i (lo2W s) (hi2W s) false = (ca2W s).getLsbD (i - 1) := by
      unfold ca2W
      change BitVec.carry i (lo2W s) (hi2W s) false =
        (carryMask (lo2W s) (hi2W s) (lo2W s + hi2W s)).getLsbD (i - 1)
      rw [XSinV.Opt.carryMask_getLsbD (lo2W s) (hi2W s) (i - 1) (by omega)]
      congr 1
      omega
    rw [hc]

theorem rot2W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (rot2W s).getLsbD i = linEval (coefRot2 i) s := by
  unfold rot2W
  rw [rotl17_getLsbD (sum2W s) i hi, linEval_coefRot2 s i hi]
  exact sum2W_getLsbD s ((i + 47) % 64) (by omega)

theorem out2W_getLsbD (s : State) (i : Nat) (hi : i < 64) :
    (out2W s).getLsbD i = linEval (coefOut2 i) s := by
  unfold out2W
  rw [BitVec.getLsbD_add hi, linEval_coefOut2 s i hi, rot2W_getLsbD s i hi]
  rw [linEval_coefLo2 s i hi, lo2W_getLsbD s i hi, linEval_coefLo2 s i hi]
  by_cases h0 : i = 0
  · rw [h0]
    simp [BitVec.carry_zero]
  · rw [if_neg h0]
    have hc : BitVec.carry i (rot2W s) (lo2W s) false = (cb2W s).getLsbD (i - 1) := by
      unfold cb2W
      change BitVec.carry i (rot2W s) (lo2W s) false =
        (carryMask (rot2W s) (lo2W s) (rot2W s + lo2W s)).getLsbD (i - 1)
      rw [XSinV.Opt.carryMask_getLsbD (rot2W s) (lo2W s) (i - 1) (by omega)]
      congr 1
      omega
    rw [hc]

theorem canonicalWires_expand (s : State) (w : Wire) :
    canonicalWires s w = linEval (coeff w) s := by
  rcases w with ⟨g, i⟩
  cases g
  · change s.lo.getLsbD i.val = linEval (coefLo i.val) s
    exact (linEval_coefLo s i.val i.isLt).symm
  · change s.hi.getLsbD i.val = linEval (coefHi i.val) s
    exact (linEval_coefHi s i.val i.isLt).symm
  · change (ca1W s).getLsbD i.val = linEval (coefCa1 i.val) s
    exact (linEval_coefCa1 s i.val i.isLt).symm
  · change (sum1W s).getLsbD i.val = linEval (coefSum1 i.val) s
    exact sum1W_getLsbD s i.val i.isLt
  · change (cb1W s).getLsbD i.val = linEval (coefCb1 i.val) s
    exact (linEval_coefCb1 s i.val i.isLt).symm
  · change (out1W s).getLsbD i.val = linEval (coefOut1 i.val) s
    exact out1W_getLsbD s i.val i.isLt
  · change (lo2W s).getLsbD i.val = linEval (coefLo2 i.val) s
    exact lo2W_getLsbD s i.val i.isLt
  · change (hi2W s).getLsbD i.val = linEval (coefHi2 i.val) s
    exact hi2W_getLsbD s i.val i.isLt
  · change (ca2W s).getLsbD i.val = linEval (coefCa2 i.val) s
    exact (linEval_coefCa2 s i.val i.isLt).symm
  · change (sum2W s).getLsbD i.val = linEval (coefSum2 i.val) s
    exact sum2W_getLsbD s i.val i.isLt
  · change (cb2W s).getLsbD i.val = linEval (coefCb2 i.val) s
    exact (linEval_coefCb2 s i.val i.isLt).symm
  · change (out2W s).getLsbD i.val = linEval (coefOut2 i.val) s
    exact out2W_getLsbD s i.val i.isLt

/-! ## The 384 linear gates: a 384-bit coefficient check -/

def xorCoefs (xs : List Wire) : BitVec 384 :=
  xs.foldl (fun acc w => acc ^^^ coeff w) (0#384)

def linOK (g : Gate) : Bool :=
  match g.op with
  | .xor xs => coeff g.lhs == xorCoefs xs
  | .copy x => coeff g.lhs == coeff x
  | _ => true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem linOK_all : CutsetCircuit.all linOK = true := by decide

theorem linOK_of_mem {g : Gate} (hg : g ∈ CutsetCircuit) : linOK g = true :=
  List.all_eq_true.mp linOK_all g hg

theorem linEval_foldl_coeff (s : State) (xs : List Wire) (init : BitVec 384) :
    linEval (xs.foldl (fun acc w => acc ^^^ coeff w) init) s =
      (linEval init s ^^
        xs.foldl (fun acc w => acc ^^ canonicalWires s w) false) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
      rw [List.foldl_cons, ih (init := init ^^^ coeff a), linEval_xor,
        ← canonicalWires_expand s a, List.foldl_cons, Bool.false_xor]
      rw [xorFold_init as (fun w => canonicalWires s w) (canonicalWires s a)]
      simp only [Bool.xor_assoc]
      rfl

theorem linEval_xorCoefs (s : State) (xs : List Wire) :
    linEval (xorCoefs xs) s =
      xs.foldl (fun acc w => acc ^^ canonicalWires s w) false := by
  unfold xorCoefs
  rw [linEval_foldl_coeff s xs (0#384), linEval_zero]
  simp

theorem xorGate_sound (s : State) (g : Gate) (xs : List Wire)
    (hOp : g.op = .xor xs) (hc : coeff g.lhs = xorCoefs xs) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rw [hOp, canonicalWires_expand s g.lhs, hc, linEval_xorCoefs]
  rfl

theorem copyGate_sound (s : State) (g : Gate) (x : Wire)
    (hOp : g.op = .copy x) (hc : coeff g.lhs = coeff x) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rw [hOp, canonicalWires_expand s g.lhs]
  change linEval (coeff g.lhs) s = canonicalWires s x
  rw [canonicalWires_expand s x, hc]

/-! ## The 216 nonlinear gates: ripple-carry templates -/

def pred64 (i : Fin 64) : Fin 64 :=
  ⟨(i.val + 63) % 64, Nat.mod_lt _ (by decide)⟩

def s1caOK (g : Gate) : Bool :=
  match g.lhs, g.op with
  | (.S1_ca, i), .maj a b c =>
      decide (0 < i.val) && decide (a = wire .S1_ca (pred64 i)) &&
        decide (b = wire .S1_hi i) && decide (c = wire .S1_lo i)
  | (.S1_ca, i), .band a b =>
      decide (i.val = 0) && decide (a = wire .S1_lo i) &&
        decide (b = wire .S1_hi i)
  | _, _ => false

def s1cbOK (g : Gate) : Bool :=
  match g.lhs, g.op with
  | (.S1_cb, i), .maj a b c =>
      decide (0 < i.val) && decide (a = wire .S1_cb (pred64 i)) &&
        decide (b = wire .S1_is ⟨(i.val + 47) % 64, by omega⟩) &&
        decide (c = wire .S1_lo i)
  | (.S1_cb, i), .band a b =>
      decide (i.val = 0) &&
        decide (a = wire .S1_is ⟨(i.val + 47) % 64, by omega⟩) &&
        decide (b = wire .S1_lo i)
  | _, _ => false

def s2caOK (g : Gate) : Bool :=
  match g.lhs, g.op with
  | (.S2_ca, i), .maj a b c =>
      decide (0 < i.val) && decide (a = wire .S2_ca (pred64 i)) &&
        decide (b = wire .S2_hi i) && decide (c = wire .S2_lo i)
  | (.S2_ca, i), .band a b =>
      decide (i.val = 0) && decide (a = wire .S2_lo i) &&
        decide (b = wire .S2_hi i)
  | _, _ => false

def s2cbOK (g : Gate) : Bool :=
  match g.lhs, g.op with
  | (.S2_cb, i), .maj a b c =>
      decide (0 < i.val) && decide (a = wire .S2_cb (pred64 i)) &&
        decide (b = wire .S2_is ⟨(i.val + 47) % 64, by omega⟩) &&
        decide (c = wire .S2_lo i)
  | (.S2_cb, i), .band a b =>
      decide (i.val = 0) &&
        decide (a = wire .S2_is ⟨(i.val + 47) % 64, by omega⟩) &&
        decide (b = wire .S2_lo i)
  | _, _ => false

def nlOK (g : Gate) : Bool :=
  match g.op with
  | .xor _ => true
  | .copy _ => true
  | _ => s1caOK g || s1cbOK g || s2caOK g || s2cbOK g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem nlOK_all : CutsetCircuit.all nlOK = true := by decide

theorem pred64_val {i : Fin 64} (h : 0 < i.val) : (pred64 i).val = i.val - 1 := by
  change (i.val + 63) % 64 = i.val - 1
  have h1 : i.val + 63 = (i.val - 1) + 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem atLeastTwo_eq_maj3_cba (a b c : Bool) :
    Bool.atLeastTwo a b c = maj3 c b a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem atLeastTwo_eq_maj3_cab (a b c : Bool) :
    Bool.atLeastTwo a b c = maj3 c a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ca1W_step (s : State) (i : Nat) (h0 : 0 < i) (hi : i < 64) :
    (ca1W s).getLsbD i =
      maj3 ((ca1W s).getLsbD (i - 1)) (s.hi.getLsbD i) (s.lo.getLsbD i) := by
  unfold ca1W
  rw [show sum1W s = s.lo + s.hi from rfl]
  rw [XSinV.Opt.carryMask_getLsbD s.lo s.hi i hi, BitVec.carry_succ]
  have hc : BitVec.carry i s.lo s.hi false =
      (carryMask s.lo s.hi (s.lo + s.hi)).getLsbD (i - 1) := by
    rw [XSinV.Opt.carryMask_getLsbD s.lo s.hi (i - 1) (by omega)]
    congr 1
    omega
  rw [hc]
  exact atLeastTwo_eq_maj3_cba _ _ _

theorem cb1W_step (s : State) (i : Nat) (h0 : 0 < i) (hi : i < 64) :
    (cb1W s).getLsbD i =
      maj3 ((cb1W s).getLsbD (i - 1)) ((sum1W s).getLsbD ((i + 47) % 64))
        (s.lo.getLsbD i) := by
  unfold cb1W
  rw [show out1W s = rot1W s + s.lo from rfl]
  rw [XSinV.Opt.carryMask_getLsbD (rot1W s) s.lo i hi, BitVec.carry_succ]
  have hc : BitVec.carry i (rot1W s) s.lo false =
      (carryMask (rot1W s) s.lo (rot1W s + s.lo)).getLsbD (i - 1) := by
    rw [XSinV.Opt.carryMask_getLsbD (rot1W s) s.lo (i - 1) (by omega)]
    congr 1
    omega
  rw [hc]
  unfold rot1W
  rw [rotl17_getLsbD (sum1W s) i hi]
  exact atLeastTwo_eq_maj3_cab _ _ _

theorem ca2W_step (s : State) (i : Nat) (h0 : 0 < i) (hi : i < 64) :
    (ca2W s).getLsbD i =
      maj3 ((ca2W s).getLsbD (i - 1)) ((hi2W s).getLsbD i) ((lo2W s).getLsbD i) := by
  unfold ca2W
  rw [show sum2W s = lo2W s + hi2W s from rfl]
  rw [XSinV.Opt.carryMask_getLsbD (lo2W s) (hi2W s) i hi, BitVec.carry_succ]
  have hc : BitVec.carry i (lo2W s) (hi2W s) false =
      (carryMask (lo2W s) (hi2W s) (lo2W s + hi2W s)).getLsbD (i - 1) := by
    rw [XSinV.Opt.carryMask_getLsbD (lo2W s) (hi2W s) (i - 1) (by omega)]
    congr 1
    omega
  rw [hc]
  exact atLeastTwo_eq_maj3_cba _ _ _

theorem cb2W_step (s : State) (i : Nat) (h0 : 0 < i) (hi : i < 64) :
    (cb2W s).getLsbD i =
      maj3 ((cb2W s).getLsbD (i - 1)) ((sum2W s).getLsbD ((i + 47) % 64))
        ((lo2W s).getLsbD i) := by
  unfold cb2W
  rw [show out2W s = rot2W s + lo2W s from rfl]
  rw [XSinV.Opt.carryMask_getLsbD (rot2W s) (lo2W s) i hi, BitVec.carry_succ]
  have hc : BitVec.carry i (rot2W s) (lo2W s) false =
      (carryMask (rot2W s) (lo2W s) (rot2W s + lo2W s)).getLsbD (i - 1) := by
    rw [XSinV.Opt.carryMask_getLsbD (rot2W s) (lo2W s) (i - 1) (by omega)]
    congr 1
    omega
  rw [hc]
  unfold rot2W
  rw [rotl17_getLsbD (sum2W s) i hi]
  exact atLeastTwo_eq_maj3_cab _ _ _

theorem ca1W_zero (s : State) :
    (ca1W s).getLsbD 0 = (s.lo.getLsbD 0 && s.hi.getLsbD 0) := by
  unfold ca1W
  rw [show sum1W s = s.lo + s.hi from rfl,
    XSinV.Opt.carryMask_getLsbD s.lo s.hi 0 (by decide)]
  rw [BitVec.carry_succ, BitVec.carry_zero]
  simp [Bool.atLeastTwo]

theorem cb1W_zero (s : State) :
    (cb1W s).getLsbD 0 = ((sum1W s).getLsbD 47 && s.lo.getLsbD 0) := by
  unfold cb1W
  rw [show out1W s = rot1W s + s.lo from rfl,
    XSinV.Opt.carryMask_getLsbD (rot1W s) s.lo 0 (by decide)]
  rw [BitVec.carry_succ, BitVec.carry_zero]
  unfold rot1W
  rw [rotl17_getLsbD (sum1W s) 0 (by decide)]
  have h47 : (0 + 47) % 64 = 47 := by decide
  rw [h47]
  simp [Bool.atLeastTwo]

theorem ca2W_zero (s : State) :
    (ca2W s).getLsbD 0 = ((lo2W s).getLsbD 0 && (hi2W s).getLsbD 0) := by
  unfold ca2W
  rw [show sum2W s = lo2W s + hi2W s from rfl,
    XSinV.Opt.carryMask_getLsbD (lo2W s) (hi2W s) 0 (by decide)]
  rw [BitVec.carry_succ, BitVec.carry_zero]
  simp [Bool.atLeastTwo]

theorem cb2W_zero (s : State) :
    (cb2W s).getLsbD 0 = ((sum2W s).getLsbD 47 && (lo2W s).getLsbD 0) := by
  unfold cb2W
  rw [show out2W s = rot2W s + lo2W s from rfl,
    XSinV.Opt.carryMask_getLsbD (rot2W s) (lo2W s) 0 (by decide)]
  rw [BitVec.carry_succ, BitVec.carry_zero]
  unfold rot2W
  rw [rotl17_getLsbD (sum2W s) 0 (by decide)]
  have h47 : (0 + 47) % 64 = 47 := by decide
  rw [h47]
  simp [Bool.atLeastTwo]

theorem s1caOK_sound (s : State) {g : Gate} (h : s1caOK g = true) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rcases g with ⟨⟨grp, i⟩, op⟩
  cases grp with
  | S1_ca =>
      cases op with
      | xor xs => simp [s1caOK] at h
      | maj a b c =>
        simp only [s1caOK] at h
        simp at h
        rcases h with ⟨⟨⟨hpos, ha⟩, hb⟩, hc⟩
        subst ha
        subst hb
        subst hc
        simp only [GateOp.eval]
        change (ca1W s).getLsbD i.val =
          maj3 ((ca1W s).getLsbD (pred64 i).val) (s.hi.getLsbD i.val)
            (s.lo.getLsbD i.val)
        rw [pred64_val hpos]
        exact ca1W_step s i.val hpos i.isLt
      | band a b =>
        simp only [s1caOK] at h
        simp at h
        rcases h with ⟨⟨hi0, ha⟩, hb⟩
        subst ha
        subst hb
        subst hi0
        simp only [GateOp.eval]
        change (ca1W s).getLsbD 0 = (s.lo.getLsbD 0 && s.hi.getLsbD 0)
        exact ca1W_zero s
      | copy x => simp [s1caOK] at h
  | S1_hi => simp [s1caOK] at h
  | S1_is => simp [s1caOK] at h
  | S1_cb => simp [s1caOK] at h
  | S1_out => simp [s1caOK] at h
  | S1_lo => simp [s1caOK] at h
  | S2_lo => simp [s1caOK] at h
  | S2_hi => simp [s1caOK] at h
  | S2_ca => simp [s1caOK] at h
  | S2_is => simp [s1caOK] at h
  | S2_cb => simp [s1caOK] at h
  | S2_out => simp [s1caOK] at h

theorem s1cbOK_sound (s : State) {g : Gate} (h : s1cbOK g = true) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rcases g with ⟨⟨grp, i⟩, op⟩
  cases grp with
  | S1_cb =>
      cases op with
      | xor xs => simp [s1cbOK] at h
      | maj a b c =>
        simp only [s1cbOK] at h
        simp at h
        rcases h with ⟨⟨⟨hpos, ha⟩, hb⟩, hc⟩
        subst ha
        subst hb
        subst hc
        simp only [GateOp.eval]
        change (cb1W s).getLsbD i.val =
          maj3 ((cb1W s).getLsbD (pred64 i).val)
            ((sum1W s).getLsbD ((i.val + 47) % 64)) (s.lo.getLsbD i.val)
        rw [pred64_val hpos]
        exact cb1W_step s i.val hpos i.isLt
      | band a b =>
        simp only [s1cbOK] at h
        simp at h
        rcases h with ⟨⟨hi0, ha⟩, hb⟩
        subst ha
        subst hb
        subst hi0
        simp only [GateOp.eval]
        change (cb1W s).getLsbD 0 = ((sum1W s).getLsbD 47 && s.lo.getLsbD 0)
        exact cb1W_zero s
      | copy x => simp [s1cbOK] at h
  | S1_lo => simp [s1cbOK] at h
  | S1_hi => simp [s1cbOK] at h
  | S1_ca => simp [s1cbOK] at h
  | S1_is => simp [s1cbOK] at h
  | S1_out => simp [s1cbOK] at h
  | S2_lo => simp [s1cbOK] at h
  | S2_hi => simp [s1cbOK] at h
  | S2_ca => simp [s1cbOK] at h
  | S2_is => simp [s1cbOK] at h
  | S2_cb => simp [s1cbOK] at h
  | S2_out => simp [s1cbOK] at h

theorem s2caOK_sound (s : State) {g : Gate} (h : s2caOK g = true) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rcases g with ⟨⟨grp, i⟩, op⟩
  cases grp with
  | S2_ca =>
      cases op with
      | xor xs => simp [s2caOK] at h
      | maj a b c =>
        simp only [s2caOK] at h
        simp at h
        rcases h with ⟨⟨⟨hpos, ha⟩, hb⟩, hc⟩
        subst ha
        subst hb
        subst hc
        simp only [GateOp.eval]
        change (ca2W s).getLsbD i.val =
          maj3 ((ca2W s).getLsbD (pred64 i).val) ((hi2W s).getLsbD i.val)
            ((lo2W s).getLsbD i.val)
        rw [pred64_val hpos]
        exact ca2W_step s i.val hpos i.isLt
      | band a b =>
        simp only [s2caOK] at h
        simp at h
        rcases h with ⟨⟨hi0, ha⟩, hb⟩
        subst ha
        subst hb
        subst hi0
        simp only [GateOp.eval]
        change (ca2W s).getLsbD 0 = ((lo2W s).getLsbD 0 && (hi2W s).getLsbD 0)
        exact ca2W_zero s
      | copy x => simp [s2caOK] at h
  | S1_lo => simp [s2caOK] at h
  | S1_hi => simp [s2caOK] at h
  | S1_ca => simp [s2caOK] at h
  | S1_is => simp [s2caOK] at h
  | S1_cb => simp [s2caOK] at h
  | S1_out => simp [s2caOK] at h
  | S2_lo => simp [s2caOK] at h
  | S2_hi => simp [s2caOK] at h
  | S2_is => simp [s2caOK] at h
  | S2_cb => simp [s2caOK] at h
  | S2_out => simp [s2caOK] at h

theorem s2cbOK_sound (s : State) {g : Gate} (h : s2cbOK g = true) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rcases g with ⟨⟨grp, i⟩, op⟩
  cases grp with
  | S2_cb =>
      cases op with
      | xor xs => simp [s2cbOK] at h
      | maj a b c =>
        simp only [s2cbOK] at h
        simp at h
        rcases h with ⟨⟨⟨hpos, ha⟩, hb⟩, hc⟩
        subst ha
        subst hb
        subst hc
        simp only [GateOp.eval]
        change (cb2W s).getLsbD i.val =
          maj3 ((cb2W s).getLsbD (pred64 i).val)
            ((sum2W s).getLsbD ((i.val + 47) % 64)) ((lo2W s).getLsbD i.val)
        rw [pred64_val hpos]
        exact cb2W_step s i.val hpos i.isLt
      | band a b =>
        simp only [s2cbOK] at h
        simp at h
        rcases h with ⟨⟨hi0, ha⟩, hb⟩
        subst ha
        subst hb
        subst hi0
        simp only [GateOp.eval]
        change (cb2W s).getLsbD 0 = ((sum2W s).getLsbD 47 && (lo2W s).getLsbD 0)
        exact cb2W_zero s
      | copy x => simp [s2cbOK] at h
  | S1_lo => simp [s2cbOK] at h
  | S1_hi => simp [s2cbOK] at h
  | S1_ca => simp [s2cbOK] at h
  | S1_is => simp [s2cbOK] at h
  | S1_cb => simp [s2cbOK] at h
  | S1_out => simp [s2cbOK] at h
  | S2_lo => simp [s2cbOK] at h
  | S2_hi => simp [s2cbOK] at h
  | S2_ca => simp [s2cbOK] at h
  | S2_is => simp [s2cbOK] at h
  | S2_out => simp [s2cbOK] at h

theorem gateEq_canonical (s : State) {g : Gate} (hg : g ∈ CutsetCircuit) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  have hlin := linOK_of_mem hg
  have hnl : nlOK g = true := List.all_eq_true.mp nlOK_all g hg
  cases hop : g.op with
  | xor xs =>
      have hc : coeff g.lhs = xorCoefs xs := by
        unfold linOK at hlin
        rw [hop] at hlin
        exact beq_iff_eq.mp hlin
      simpa [hop] using xorGate_sound s g xs hop hc
  | copy x =>
      have hc : coeff g.lhs = coeff x := by
        unfold linOK at hlin
        rw [hop] at hlin
        exact beq_iff_eq.mp hlin
      simpa [hop] using copyGate_sound s g x hop hc
  | maj a b c =>
      simp only [nlOK, hop] at hnl
      simp only [Bool.or_eq_true, or_assoc] at hnl
      rcases hnl with h1 | h2 | h3 | h4
      · simpa [hop] using s1caOK_sound s h1
      · simpa [hop] using s1cbOK_sound s h2
      · simpa [hop] using s2caOK_sound s h3
      · simpa [hop] using s2cbOK_sound s h4
  | band a b =>
      simp only [nlOK, hop] at hnl
      simp only [Bool.or_eq_true, or_assoc] at hnl
      rcases hnl with h1 | h2 | h3 | h4
      · simpa [hop] using s1caOK_sound s h1
      · simpa [hop] using s1cbOK_sound s h2
      · simpa [hop] using s2caOK_sound s h3
      · simpa [hop] using s2cbOK_sound s h4

theorem allGatesSat_kernel (s : State) :
    ∀ g ∈ CutsetCircuit, canonicalWires s g.lhs = g.op.eval (canonicalWires s) :=
  fun g hg => gateEq_canonical s hg

end H1Kernel

theorem H1_holds_kernel : H1 := by
  intro s w
  unfold evalCircuit
  have hInit : ∀ x, externalInputB x = true →
      initialValuation (Out s) (canonicalGuess s) x = canonicalWires s x :=
    fun x hx => initialValuation_external s hx
  have hrun := runGates_agree CutsetCircuit [] (initialValuation (Out s) (canonicalGuess s))
    (canonicalWires s) hInit (by simp) topoFrom_nil_CutsetCircuit
    (fun g hg => H1Kernel.gateEq_canonical s hg)
  rcases wire_covered w with he | hm
  · exact hrun w (Or.inl he)
  · exact hrun w (Or.inr (Or.inr hm))

end XSinV
