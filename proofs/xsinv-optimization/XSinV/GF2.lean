import XSinV.Spec

/-!
# Kernel-checked GF(2) linear-combination certificates

This file is independent of the xoroshiro circuit.  A *row* over `n` Boolean
variables is a `BitVec n`; bit `i` is the coefficient of variable `i` in an
`F₂`-linear form.  `parity v m` evaluates the linear form at the assignment
`v : Nat → Bool` (indices outside `[0,n)` are never read).

`xorSelected rows idxs` XORs the rows selected by `idxs` out of `rows` and
returns `none` when an index is out of bounds.  `check rows target idxs` accepts
exactly when the selected rows sum to `target`.  `check_sound` proves that if
every selected row evaluates to `false`, then so does the target: a linear
combination of valid equations is valid.

All definitions are structurally recursive or folds, and all theorems below are
proved in the kernel from the three standard axioms only.  The checker is meant
to be reused for other gate-equation facts: build the equation rows, store
their mask list as data, and let `decide` validate the certificate with
`check_sound`.
-/

namespace XSinV.GF2

universe u

/-- XOR of `f a` over a list. -/
def xorFold {α : Type u} (f : α → Bool) (l : List α) : Bool :=
  l.foldl (fun acc a => acc ^^ f a) false

@[simp] theorem xorFold_nil {α : Type u} (f : α → Bool) : xorFold f [] = false := rfl

/-- Fold with an arbitrary initial accumulator. -/
theorem foldl_xor {α : Type u} (f : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc a => acc ^^ f a) b = (b ^^ xorFold f l) := by
  induction l generalizing b with
  | nil => simp [xorFold]
  | cons a as ih =>
      rw [List.foldl_cons, ih (b ^^ f a)]
      simp only [xorFold, List.foldl_cons, Bool.false_xor]
      rw [ih (f a)]
      rw [Bool.xor_assoc]
      rfl

@[simp] theorem xorFold_cons {α : Type u} (f : α → Bool) (a : α) (l : List α) :
    xorFold f (a :: l) = (f a ^^ xorFold f l) := by
  unfold xorFold
  rw [List.foldl_cons]
  simp only [Bool.false_xor]
  rw [foldl_xor f l (f a)]
  rfl

theorem xorFold_append {α : Type u} (f : α → Bool) (l₁ l₂ : List α) :
    xorFold f (l₁ ++ l₂) = (xorFold f l₁ ^^ xorFold f l₂) := by
  rw [xorFold, xorFold, xorFold, List.foldl_append]
  rw [foldl_xor]
  rfl

theorem xorFold_false {α : Type u} {f : α → Bool} {l : List α}
    (h : ∀ a ∈ l, f a = false) : xorFold f l = false := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [xorFold_cons, h a (by simp)]
      simp only [Bool.false_xor]
      exact ih (fun x hx => h x (by simp [hx]))

/-- `xorFold` of a pointwise XOR is the XOR of the two folds. -/
theorem xorFold_xor {α : Type u} (f g : α → Bool) (l : List α) :
    xorFold (fun a => f a ^^ g a) l = (xorFold f l ^^ xorFold g l) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [xorFold_cons, xorFold_cons, xorFold_cons, ih]
      cases f a <;> cases g a <;> cases xorFold f as <;> cases xorFold g as <;> rfl

/-- Evaluation of a row: parity of the variables whose coefficient bit is set. -/
def parity {n : Nat} (v : Nat → Bool) (m : BitVec n) : Bool :=
  xorFold (fun i => m.getLsbD i && v i) (List.range n)

@[simp] theorem parity_zero {n : Nat} (v : Nat → Bool) :
    parity v (0#n) = false := by
  unfold parity
  apply xorFold_false
  intro i hi
  simp

/-- `parity` is a linear map from row masks to `Bool` (with XOR). -/
theorem parity_xor {n : Nat} (v : Nat → Bool) (m₁ m₂ : BitVec n) :
    parity v (m₁ ^^^ m₂) = (parity v m₁ ^^ parity v m₂) := by
  unfold parity
  have hpoint : (fun i => (m₁ ^^^ m₂).getLsbD i && v i) =
      (fun i => (m₁.getLsbD i && v i) ^^ (m₂.getLsbD i && v i)) := by
    funext i
    rw [BitVec.getLsbD_xor]
    cases m₁.getLsbD i <;> cases m₂.getLsbD i <;> cases v i <;> rfl
  rw [hpoint, xorFold_xor]

/-- Folding `decide (j = i) && a j` over `range n` picks out `a i`. -/
theorem xorFold_range_single {n : Nat} (i : Nat) (hi : i < n) (a : Nat → Bool) :
    xorFold (fun j => decide (j = i) && a j) (List.range n) = a i := by
  induction n with
  | zero => omega
  | succ m ih =>
      rw [List.range_succ, xorFold_append]
      by_cases h : i < m
      · rw [ih h]
        have hfi : xorFold (fun j => decide (j = i) && a j) [m] = false := by
          simp [xorFold, show ¬ m = i by omega]
        rw [hfi, Bool.xor_false]
      · have him : i = m := by omega
        subst him
        have hfalse : xorFold (fun j => decide (j = i) && a j) (List.range i) = false := by
          apply xorFold_false
          intro j hj
          have hji : j ≠ i := by
            have := List.mem_range.mp hj
            omega
          simp [hji]
        rw [hfalse, Bool.false_xor]
        simp [xorFold]

/-- Bit `j` of the single-variable row `1 <<< i` is `j = i`. -/
theorem getLsbD_one_shiftLeft {n : Nat} (i : Fin n) (j : Nat) :
    (1#n <<< i.val).getLsbD j = decide (j = i.val) := by
  have hn : 0 < n := by have := i.isLt; omega
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases hj : j < n
  · have h1 : decide (j < n) = true := decide_eq_true hj
    have hn' : decide (0 < n) = true := decide_eq_true hn
    rw [h1, Bool.true_and, hn', Bool.true_and]
    by_cases hlt : j < i.val
    · have hne : j ≠ i.val := by omega
      have hsub : j - i.val = 0 := by omega
      simp [hlt, hne, hsub]
    · by_cases heq : j = i.val
      · subst heq
        simp
      · have hsub : j - i.val ≠ 0 := by omega
        simp [hlt, heq, hsub]
  · have h1 : decide (j < n) = false := decide_eq_false hj
    have hne : j ≠ i.val := by omega
    simp [h1, hne]

/-- A row with a single set coefficient is the value of that variable. -/
theorem parity_bit {n : Nat} (v : Nat → Bool) (i : Fin n) :
    parity v (1#n <<< i.val) = v i.val := by
  unfold parity
  have hpoint : (fun j => (1#n <<< i.val).getLsbD j && v j) =
      (fun j => decide (j = i.val) && v j) := by
    funext j
    rw [getLsbD_one_shiftLeft i j]
  rw [hpoint]
  exact xorFold_range_single i.val i.isLt v

/-- XOR the rows selected by `idxs` from `rows`; `none` if an index is invalid. -/
def xorSelected {n : Nat} (rows : List (BitVec n)) : List Nat → Option (BitVec n)
  | [] => some 0#n
  | i :: is =>
      match rows[i]? with
      | none => none
      | some r =>
          match xorSelected rows is with
          | none => none
          | some rest => some (r ^^^ rest)

/-- Accept a linear-combination certificate: selected rows XOR to `target`. -/
def check {n : Nat} (rows : List (BitVec n)) (target : BitVec n) (idxs : List Nat) : Bool :=
  match xorSelected rows idxs with
  | none => false
  | some r => r == target

theorem check_eq_true_iff {n : Nat} (rows : List (BitVec n)) (target : BitVec n)
    (idxs : List Nat) :
    check rows target idxs = true ↔ xorSelected rows idxs = some target := by
  unfold check
  cases xorSelected rows idxs <;> simp

/-- Soundness of `xorSelected` for rows that all evaluate to false. -/
theorem parity_xorSelected {n : Nat} {v : Nat → Bool} {rows : List (BitVec n)}
    {idxs : List Nat} {acc : BitVec n}
    (h : xorSelected rows idxs = some acc)
    (hrows : ∀ i r, rows[i]? = some r → i ∈ idxs → parity v r = false) :
    parity v acc = false := by
  induction idxs generalizing acc with
  | nil =>
      simp only [xorSelected, Option.some.injEq] at h
      rw [← h, parity_zero]
  | cons i is ih =>
      unfold xorSelected at h
      cases hr : rows[i]? with
      | none => simp [hr] at h
      | some r =>
          cases hs : xorSelected rows is with
          | none => simp [hr, hs] at h
          | some rest =>
              simp only [hr, hs, Option.some.injEq] at h
              subst h
              rw [parity_xor, hrows i r hr (by simp), Bool.false_xor]
              exact ih hs (fun j s hj hmem => hrows j s hj (by simp [hmem]))

/-- Soundness of the certificate checker. -/
theorem check_sound {n : Nat} {v : Nat → Bool} {rows : List (BitVec n)}
    {target : BitVec n} {idxs : List Nat}
    (hc : check rows target idxs = true)
    (hrows : ∀ i r, rows[i]? = some r → i ∈ idxs → parity v r = false) :
    parity v target = false := by
  rw [check_eq_true_iff] at hc
  exact parity_xorSelected hc hrows

/-- Convenient form of soundness: every index used names a row of parity zero. -/
theorem check_sound' {n : Nat} {v : Nat → Bool} {rows : List (BitVec n)}
    {target : BitVec n} {idxs : List Nat}
    (hc : check rows target idxs = true)
    (hrows : ∀ i ∈ idxs, ∃ r, rows[i]? = some r ∧ parity v r = false) :
    parity v target = false := by
  apply check_sound hc
  intro i r hi hmem
  rcases hrows i hmem with ⟨r', hr', hpar⟩
  rw [hi] at hr'
  simpa using (Option.some.inj hr' ▸ hpar)

end XSinV.GF2
