import XSinV.Circuit.Laws

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Abstract K cover: deterministic normalizer and conditional completeness

This module formalizes the cheap-`G` normal form `K` from
`reports/xsinv-wildcards-2.md` and its audited addenda.  The activity laws are
explicit: `KActivityLaws o` contains only the seven Boolean laws used by the
normalizer (the other exact `G_i` identities are not needed).  `CanonicalA0`
is the arithmetic exclusion at arithmetic canonical guesses.  No `bv_decide`,
`native_decide`, `sorry`, or new axiom is used in this file.

All finite (64 types x 1024 coordinates) checks are kernel `decide` checks on
small Boolean/BitVec values.  They define the K table rather than sampling it.
-/

namespace XSinV.Opt

abbrev Z10 := BitVec 10

/-! ## Guess coordinates, atoms, and the six type invariants -/

/-- Parity of the selected guess bits (little-endian bit positions). -/
def bitParity (g : W40) : List Nat → Bool
  | [] => false
  | i :: is => (g.getLsbD i ^^ bitParity g is)

theorem bitParity_xor (g h : W40) (is : List Nat) :
    bitParity (g ^^^ h) is = (bitParity g is ^^ bitParity h is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      change ((g ^^^ h).getLsbD i ^^ bitParity (g ^^^ h) is) =
        ((g.getLsbD i ^^ bitParity g is) ^^
          (h.getLsbD i ^^ bitParity h is))
      rw [BitVec.getLsbD_xor, ih]
      simp only [Bool.xor_assoc, Bool.xor_left_comm]

/-- The ten atom masks `a_0,...,a_9` (same bit order as the audited report). -/
def atom : Fin 10 → W40
  | 0 => 0x2200000000#40
  | 1 => 0x081800000#40
  | 2 => 0x4400000000#40
  | 3 => 0x02000000#40
  | 4 => 0x00400000#40
  | 5 => 0x60400000#40
  | 6 => 0x01000000#40
  | 7 => 0x5400000000#40
  | 8 => 0x081000000#40
  | 9 => 0x040400000#40

/-- Dual coordinate masks for the atom basis.  For `i = 0..9`, the listed
parities satisfy `z_i(a_j) = [i=j]`; `z_6 = q_2(g)` and `z_8 = q_1(g)`. -/
def zMask : Nat → List Nat
  | 0 => [33]
  | 1 => [23]
  | 2 => [34, 36]
  | 3 => [25]
  | 4 => [22, 30]
  | 5 => [29]
  | 6 => [24, 31]
  | 7 => [36]
  | 8 => [23, 31]
  | 9 => [30, 29]
  | _ => []

def zBit (g : W40) (i : Fin 10) : Bool := bitParity g (zMask i.val)

theorem zBit_atom :
    ∀ i j : Fin 10, zBit (atom j) i = decide (i = j) := by
  decide

theorem zBit_xor_atom (g : W40) (j i : Fin 10) :
    zBit (g ^^^ atom j) i = (zBit g i ^^ decide (i = j)) := by
  unfold zBit
  rw [bitParity_xor]
  rw [show bitParity (atom j) (zMask i.val) = zBit (atom j) i from rfl,
    zBit_atom i j]

/-- Little-endian packing of ten coordinates into `BitVec 10`. -/
def wordOfBits10 (f : Fin 10 → Bool) : BitVec 10 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by rw [List.length_ofFn])

theorem wordOfBits10_getLsbD (f : Fin 10 → Bool) (i : Fin 10) :
    (wordOfBits10 f).getLsbD i.val = f i := by
  unfold wordOfBits10
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

def GetBit (z : BitVec 10) (i : Nat) : Bool := z.getLsbD i

/-- The normalized coset coordinate of a guess. -/
def zOf (g : W40) : BitVec 10 :=
  wordOfBits10 (fun i => zBit g i)

theorem zOf_getLsbD (g : W40) (i : Fin 10) :
    (zOf g).getLsbD i.val = zBit g i :=
  wordOfBits10_getLsbD (fun i => zBit g i) i

/-- Flip one normalized atom coordinate. -/
def flipZ (z : BitVec 10) (i : Fin 10) : BitVec 10 :=
  z ^^^ (1#10 <<< i.val)

theorem oneShift_getLsbD :
    ∀ i j : Fin 10,
      ((1#10 <<< j.val).getLsbD i.val) = decide (i = j) := by
  decide

theorem flipZ_getLsbD (z : BitVec 10) (i j : Fin 10) :
    (flipZ z j).getLsbD i.val = (z.getLsbD i.val ^^ decide (i = j)) := by
  unfold flipZ
  rw [BitVec.getLsbD_xor, oneShift_getLsbD i j]

theorem GetBit_flipZ (z : Z10) (j : Fin 10) (i : Fin 10) :
    GetBit (flipZ z j) i.val = (GetBit z i.val ^^ decide (i = j)) := by
  simpa [GetBit] using flipZ_getLsbD z i j

theorem GetBit_flipZ_nat (z : Z10) (j : Fin 10) (n : Nat) (hn : n < 10) :
    GetBit (flipZ z j) n =
      (GetBit z n ^^ decide ((⟨n, hn⟩ : Fin 10) = j)) := by
  simpa [GetBit] using flipZ_getLsbD z (⟨n, hn⟩ : Fin 10) j

theorem zOf_xor_atom (g : W40) (j : Fin 10) :
    zOf (g ^^^ atom j) = flipZ (zOf g) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 10 := hi
  rw [zOf_getLsbD (g ^^^ atom j) ⟨i, hi'⟩]
  rw [flipZ_getLsbD (zOf g) ⟨i, hi'⟩ j]
  rw [zOf_getLsbD g ⟨i, hi'⟩, zBit_xor_atom]

/-! ### Linear forms and type -/

def q0Bit (g : W40) : Bool := bitParity g [16]
def q1Bit (g : W40) : Bool := bitParity g [23, 31]
def q2Bit (g : W40) : Bool := bitParity g [24, 31]
def q3Bit (g : W40) : Bool := bitParity g [33, 37]
def q4Bit (g : W40) : Bool := bitParity g [34, 38]
def cLinBit (g : W40) : Bool := bitParity g [11, 15]
def aBit (g : W40) : Bool := bitParity g [13]
def dLinBit (g : W40) : Bool := bitParity g [2, 21, 28]

theorem q0AtomFree : ∀ j : Fin 10, bitParity (atom j) [16] = false := by decide
theorem q3AtomFree : ∀ j : Fin 10, bitParity (atom j) [33, 37] = false := by decide
theorem q4AtomFree : ∀ j : Fin 10, bitParity (atom j) [34, 38] = false := by decide
theorem cLinAtomFree : ∀ j : Fin 10, bitParity (atom j) [11, 15] = false := by decide
theorem aAtomFree : ∀ j : Fin 10, bitParity (atom j) [13] = false := by decide
theorem dLinAtomFree : ∀ j : Fin 10, bitParity (atom j) [2, 21, 28] = false := by decide

theorem q0_xor_atom (g : W40) (j : Fin 10) :
    q0Bit (g ^^^ atom j) = q0Bit g := by
  unfold q0Bit; rw [bitParity_xor, q0AtomFree j, Bool.xor_false]
theorem q3_xor_atom (g : W40) (j : Fin 10) :
    q3Bit (g ^^^ atom j) = q3Bit g := by
  unfold q3Bit; rw [bitParity_xor, q3AtomFree j, Bool.xor_false]
theorem q4_xor_atom (g : W40) (j : Fin 10) :
    q4Bit (g ^^^ atom j) = q4Bit g := by
  unfold q4Bit; rw [bitParity_xor, q4AtomFree j, Bool.xor_false]
theorem cLin_xor_atom (g : W40) (j : Fin 10) :
    cLinBit (g ^^^ atom j) = cLinBit g := by
  unfold cLinBit; rw [bitParity_xor, cLinAtomFree j, Bool.xor_false]
theorem a_xor_atom (g : W40) (j : Fin 10) :
    aBit (g ^^^ atom j) = aBit g := by
  unfold aBit; rw [bitParity_xor, aAtomFree j, Bool.xor_false]
theorem dLin_xor_atom (g : W40) (j : Fin 10) :
    dLinBit (g ^^^ atom j) = dLinBit g := by
  unfold dLinBit; rw [bitParity_xor, dLinAtomFree j, Bool.xor_false]

/-- The six invariant bits `(q0,q3,q4,C,A,D)` of a guess for fixed outputs.
`C = g11 xor g15 xor o1[30]` and `D = g2 xor g21 xor g28 xor o1[47]`. -/
structure KType where
  q0 : Bool
  q3 : Bool
  q4 : Bool
  C : Bool
  A : Bool
  D : Bool
deriving DecidableEq, Repr

def typeOf (o : Output) (g : W40) : KType :=
  { q0 := q0Bit g
    q3 := q3Bit g
    q4 := q4Bit g
    C := (cLinBit g ^^ o.1.getLsbD 30)
    A := aBit g
    D := (dLinBit g ^^ o.1.getLsbD 47) }

theorem typeOf_xor_atom (o : Output) (g : W40) (j : Fin 10) :
    typeOf o (g ^^^ atom j) = typeOf o g := by
  simp only [typeOf, q0_xor_atom, q3_xor_atom, q4_xor_atom,
    cLin_xor_atom, a_xor_atom, dLin_xor_atom]

/-- Action of the ten atoms on the two varying linear forms: `a8` toggles
`q1`, `a6` toggles `q2`, and no atom changes either other form. -/
theorem q1_xor_atom_eq (g : W40) (j : Fin 10) :
    q1Bit (g ^^^ atom j) = (q1Bit g ^^ decide (j = 8)) := by
  unfold q1Bit
  rw [bitParity_xor]
  have h : ∀ j : Fin 10, q1Bit (atom j) = decide (j = 8) := by
    decide
  rw [show bitParity (atom j) [23, 31] = q1Bit (atom j) from rfl, h]
theorem q2_xor_atom_eq (g : W40) (j : Fin 10) :
    q2Bit (g ^^^ atom j) = (q2Bit g ^^ decide (j = 6)) := by
  unfold q2Bit
  rw [bitParity_xor]
  have h : ∀ j : Fin 10, q2Bit (atom j) = decide (j = 6) := by
    decide
  rw [show bitParity (atom j) [24, 31] = q2Bit (atom j) from rfl, h]

/-! ## K predicate and the eligible / A0-excluded slab -/

/-- The report's 64-type base predicate (on normalized `z`). -/
def KBase (t : KType) (z : Z10) : Bool :=
  if t.C then
    !(GetBit z 6)
  else if !t.q0 then
    ((GetBit z 6 && !(GetBit z 8)) ||
      (!(GetBit z 6) && (!(GetBit z 8) || !(GetBit z 1))))
  else
    ((!(GetBit z 6) && !(GetBit z 8)) ||
      (GetBit z 6 && GetBit z 8 && !(GetBit z 1)))

def cut0 (t : KType) (z : Z10) : Bool :=
  (!t.q3 || !(GetBit z 0))
def cut1 (t : KType) (z : Z10) : Bool :=
  (!t.q4 || (GetBit z 2 == GetBit z 7))
def cut2 (t : KType) (z : Z10) : Bool :=
  (!((!t.A) && t.D) || !(GetBit z 4))
def cut3 (t : KType) (z : Z10) : Bool :=
  (!(t.A && (!t.D)) || (GetBit z 5 == GetBit z 9))

/-- The four cheap cuts after the base normal form. -/
def KCuts (t : KType) (z : Z10) : Bool :=
  (cut0 t z && cut1 t z && cut2 t z && cut3 t z)

/-- The report's full K predicate: base normal form plus the four cheap cuts. -/
def KPred (t : KType) (z : Z10) : Bool :=
  (KBase t z && KCuts t z)

/-- `Eligible` is the A0-eligible region: not the C-independent slab
`q0=1,z6=1,z8=0` (equivalently qmask not in `{5,13,21,29}`). -/
def Eligible (t : KType) (z : Z10) : Prop :=
  ¬(t.q0 = true ∧ GetBit z 6 = true ∧ GetBit z 8 = false)

theorem KBase_of_KPred (t : KType) (z : Z10) :
    KPred t z = true → KBase t z = true := by
  unfold KPred
  intro h
  exact (Bool.and_eq_true_iff.mp h).1

theorem KPred_implies_eligible (t : KType) (z : Z10) :
    KPred t z = true → Eligible t z := by
  intro hk he
  have hb : KBase t z = true := KBase_of_KPred t z hk
  rcases he with ⟨hq0, h6, h8⟩
  cases hC : t.C <;> simp [KBase, hC, hq0, h6, h8] at hb

/-- K membership depends only on the type and the normalized coordinate. -/
def KPredAt (o : Output) (g : W40) : Prop :=
  KPred (typeOf o g) (zOf g) = true

/-- The normalization coordinate at `g` is the dual coordinate, so in
particular `z6=q2(g)` and `z8=q1(g)`. -/
theorem zOf_get6 (g : W40) : (zOf g).getLsbD 6 = q2Bit g := by
  rw [zOf_getLsbD g ⟨6, by decide⟩]
  rfl
theorem zOf_get8 (g : W40) : (zOf g).getLsbD 8 = q1Bit g := by
  rw [zOf_getLsbD g ⟨8, by decide⟩]
  rfl

/-- A0 at any guess: `q0=q2=1 -> q1=1`. -/
def A0At (o : Output) (g : W40) : Prop :=
  (q0Bit g = true ∧ q2Bit g = true) → q1Bit g = true

def CanonicalA0 : Prop :=
  ∀ s : State, A0At (Out s) (canonicalGuess s)

theorem eligible_of_A0 (o : Output) (g : W40) (h : A0At o g) :
    Eligible (typeOf o g) (zOf g) := by
  intro hne
  rcases hne with ⟨hq0, hz6, hz8⟩
  have hq2 : q2Bit g = true := by
    unfold GetBit at hz6
    rw [zOf_get6] at hz6
    exact hz6
  have hq1 : q1Bit g = false := by
    unfold GetBit at hz8
    rw [zOf_get8] at hz8
    exact hz8
  have hq1t : q1Bit g = true := h ⟨hq0, hq2⟩
  rw [hq1t] at hq1
  cases hq1

/-! ## The deterministic coordinate normalizer -/

/-- One base-coordinate step: this is the report's first cut group. -/
def normBase (t : KType) (z : Z10) : Z10 :=
  if t.C then
    if GetBit z 6 then flipZ z (6 : Fin 10) else z
  else if (((GetBit z 6) ^^ t.q0) && (GetBit z 8)) then
    flipZ z (8 : Fin 10)
  else if (((GetBit z 6) == t.q0) && (GetBit z 8) && (GetBit z 1)) then
    flipZ z (1 : Fin 10)
  else z

def normCut0 (t : KType) (z : Z10) : Z10 :=
  if (t.q3 && GetBit z 0) then flipZ z (0 : Fin 10) else z

def normCut47 (t : KType) (z : Z10) (c2 : Bool) : Z10 :=
  if (t.q4 && ((GetBit z 2) ^^ (GetBit z 7))) then
    flipZ z (if c2 then (2 : Fin 10) else (7 : Fin 10))
  else z

def normCut4 (t : KType) (z : Z10) : Z10 :=
  if ((!t.A) && t.D && GetBit z 4) then flipZ z (4 : Fin 10) else z

def normCut59 (t : KType) (z : Z10) (c5 : Bool) : Z10 :=
  if (t.A && (!t.D) && ((GetBit z 5) ^^ (GetBit z 9))) then
    flipZ z (if c5 then (5 : Fin 10) else (9 : Fin 10))
  else z

def normCuts (t : KType) (z : Z10) (c2 c5 : Bool) : Z10 :=
  normCut59 t (normCut4 t (normCut47 t (normCut0 t z) c2)) c5

def normZ (t : KType) (z : Z10) (c2 c5 : Bool) : Z10 :=
  normCuts t (normBase t z) c2 c5

theorem KBase_normBase_of_eligible (t : KType) (z : Z10)
    (h : Eligible t z) : KBase t (normBase t z) = true := by
  unfold Eligible at h
  cases hC : t.C <;> cases hq0 : t.q0 <;>
    cases h6 : GetBit z 6 <;> cases h8 : GetBit z 8 <;>
    cases h1 : GetBit z 1 <;>
    simp_all [KBase, normBase, GetBit_flipZ_nat]

theorem normCut0_cut0 (t : KType) (z : Z10) :
    (!t.q3 || !(GetBit (normCut0 t z) 0)) = true := by
  unfold normCut0
  cases hq3 : t.q3 <;> cases hz0 : GetBit z 0 <;>
    simp_all [GetBit_flipZ_nat]

theorem normCut0_KBase (t : KType) (z : Z10) (h : KBase t z = true) :
    KBase t (normCut0 t z) = true := by
  unfold normCut0
  by_cases hg : (t.q3 && GetBit z 0) = true
  · rw [if_pos hg]
    simpa [KBase, GetBit_flipZ_nat] using h
  · rw [if_neg hg]
    exact h

theorem normCut47_spec (t : KType) (z : Z10) (c2 : Bool)
    (hB : KBase t z = true) (h0 : cut0 t z = true) :
    KBase t (normCut47 t z c2) = true ∧
      cut0 t (normCut47 t z c2) = true ∧
      cut1 t (normCut47 t z c2) = true := by
  unfold normCut47
  cases hq4 : t.q4 <;> cases h2 : GetBit z 2 <;> cases h7 : GetBit z 7 <;>
    cases c2 <;> simp_all [KBase, cut0, cut1, GetBit_flipZ_nat]

theorem normCut4_spec (t : KType) (z : Z10)
    (hB : KBase t z = true) (h0 : cut0 t z = true) (h1 : cut1 t z = true) :
    KBase t (normCut4 t z) = true ∧
      cut0 t (normCut4 t z) = true ∧
      cut1 t (normCut4 t z) = true ∧
      cut2 t (normCut4 t z) = true := by
  unfold normCut4
  cases hA : t.A <;> cases hD : t.D <;> cases h4 : GetBit z 4 <;>
    simp_all [KBase, cut0, cut1, cut2, GetBit_flipZ_nat]

theorem normCut59_spec (t : KType) (z : Z10) (c5 : Bool)
    (hB : KBase t z = true) (h0 : cut0 t z = true)
    (h1 : cut1 t z = true) (h2 : cut2 t z = true) :
    KBase t (normCut59 t z c5) = true ∧
      cut0 t (normCut59 t z c5) = true ∧
      cut1 t (normCut59 t z c5) = true ∧
      cut2 t (normCut59 t z c5) = true ∧
      cut3 t (normCut59 t z c5) = true := by
  unfold normCut59
  cases hA : t.A <;> cases hD : t.D <;>
    cases h5 : GetBit z 5 <;> cases h9 : GetBit z 9 <;> cases c5 <;>
    simp_all [KBase, cut0, cut1, cut2, cut3, GetBit_flipZ_nat]

theorem KPred_normZ (t : KType) (z : Z10) (c2 c5 : Bool)
    (hE : Eligible t z) : KPred t (normZ t z c2 c5) = true := by
  unfold normZ normCuts
  have hB : KBase t (normBase t z) = true :=
    KBase_normBase_of_eligible t z hE
  have hB0 : KBase t (normCut0 t (normBase t z)) = true :=
    normCut0_KBase t (normBase t z) hB
  have h00 : cut0 t (normCut0 t (normBase t z)) = true :=
    normCut0_cut0 t (normBase t z)
  have s1 := normCut47_spec t (normCut0 t (normBase t z)) c2 hB0 h00
  have s2 := normCut4_spec t (normCut47 t (normCut0 t (normBase t z)) c2)
    s1.1 s1.2.1 s1.2.2
  have s3 := normCut59_spec t
    (normCut4 t (normCut47 t (normCut0 t (normBase t z)) c2)) c5
    s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
  unfold KPred KCuts
  simp [s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.1, s3.2.2.2.2]

/-! ## Activity interface and the deterministic normalizer on guesses -/

def flipGuess (g : W40) (i : Fin 10) : W40 := g ^^^ atom i

/-- `G_i(o,g)` is true exactly when flipping atom `a_i` at `g` preserves the
recovered state.  This is the exact semantic active-direction predicate. -/
def G (o : Output) (g : W40) (i : Fin 10) : Bool :=
  decide (recovered o (flipGuess g i) = recovered o g)

theorem recovered_flip_of_G {o : Output} {g : W40} {i : Fin 10}
    (h : G o g i = true) :
    recovered o (flipGuess g i) = recovered o g := by
  unfold G at h
  exact of_decide_eq_true h

theorem recovered_flip_eq_iff_G (o : Output) (g : W40) (i : Fin 10) :
    (recovered o (flipGuess g i) = recovered o g) ↔ G o g i = true := by
  unfold G
  simp

theorem recovered_xor_atom_eq_iff_G (o : Output) (g : W40) (i : Fin 10) :
    (recovered o (g ^^^ atom i) = recovered o g) ↔ G o g i = true := by
  simpa [flipGuess] using recovered_flip_eq_iff_G o g i

/-- The seven exact cheap-`G` laws used by the K normalizer.  They are stated
in normalized coset coordinates: `z6=q2`, `z8=q1` (proved by
`zOf_get6`/`zOf_get8`).  In particular they imply `G0=q3`, `G6=C`,
`G4=(not A) and D`, `G2 xor G7=q4`, and `G5 xor G9=A and not D`; no G3 law is
needed. -/
structure KActivityLaws (o : Output) : Prop where
  g0 : ∀ g : W40, G o g (0 : Fin 10) = (typeOf o g).q3
  g6 : ∀ g : W40, G o g (6 : Fin 10) = (typeOf o g).C
  g4 : ∀ g : W40,
    G o g (4 : Fin 10) = ((!(typeOf o g).A) && (typeOf o g).D)
  g59 : ∀ g : W40,
    (G o g (5 : Fin 10) ^^ G o g (9 : Fin 10)) =
      ((typeOf o g).A && (!(typeOf o g).D))
  g27 : ∀ g : W40,
    (G o g (2 : Fin 10) ^^ G o g (7 : Fin 10)) = (typeOf o g).q4
  g8 : ∀ g : W40,
    G o g (8 : Fin 10) =
      ((!(typeOf o g).C) &&
        ((GetBit (zOf g) 6) ^^ (typeOf o g).q0))
  g1 : ∀ g : W40,
    G o g (1 : Fin 10) =
      ((!(typeOf o g).C) && GetBit (zOf g) 8 &&
        (!((GetBit (zOf g) 6) ^^ (typeOf o g).q0)))

def normBaseGuess (o : Output) (g : W40) : W40 :=
  let t := typeOf o g
  let z := zOf g
  if t.C then
    if GetBit z 6 then flipGuess g (6 : Fin 10) else g
  else if (((GetBit z 6) ^^ t.q0) && (GetBit z 8)) then
    flipGuess g (8 : Fin 10)
  else if (((GetBit z 6) == t.q0) && (GetBit z 8) && (GetBit z 1)) then
    flipGuess g (1 : Fin 10)
  else g

def normCut0Guess (o : Output) (g : W40) : W40 :=
  let t := typeOf o g
  let z := zOf g
  if (t.q3 && GetBit z 0) then flipGuess g (0 : Fin 10) else g

def normCut47Guess (o : Output) (g : W40) : W40 :=
  let t := typeOf o g
  let z := zOf g
  if (t.q4 && ((GetBit z 2) ^^ (GetBit z 7))) then
    if G o g (2 : Fin 10) then flipGuess g (2 : Fin 10)
    else flipGuess g (7 : Fin 10)
  else g

def normCut4Guess (o : Output) (g : W40) : W40 :=
  let t := typeOf o g
  let z := zOf g
  if ((!t.A) && t.D && GetBit z 4) then flipGuess g (4 : Fin 10) else g

def normCut59Guess (o : Output) (g : W40) : W40 :=
  let t := typeOf o g
  let z := zOf g
  if (t.A && (!t.D) && ((GetBit z 5) ^^ (GetBit z 9))) then
    if G o g (5 : Fin 10) then flipGuess g (5 : Fin 10)
    else flipGuess g (9 : Fin 10)
  else g

/-- The deterministic five-phase K normalizer.  Pair steps select the active
member by the actual semantic bit `G_2` (resp. `G_5`); the activity laws prove
that the selected member is indeed active. -/
def normalizeAt (o : Output) (g : W40) : W40 :=
  normCut59Guess o
    (normCut4Guess o
      (normCut47Guess o
        (normCut0Guess o (normBaseGuess o g))))

theorem zOf_normBaseGuess (o : Output) (g : W40) :
    zOf (normBaseGuess o g) = normBase (typeOf o g) (zOf g) := by
  unfold normBaseGuess normBase
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, zOf_xor_atom]

theorem zOf_normCut0Guess (o : Output) (g : W40) :
    zOf (normCut0Guess o g) = normCut0 (typeOf o g) (zOf g) := by
  unfold normCut0Guess normCut0
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, zOf_xor_atom]

theorem zOf_normCut47Guess (o : Output) (g : W40) :
    zOf (normCut47Guess o g) =
      normCut47 (typeOf o g) (zOf g) (G o g (2 : Fin 10)) := by
  unfold normCut47Guess normCut47
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, zOf_xor_atom]

theorem zOf_normCut4Guess (o : Output) (g : W40) :
    zOf (normCut4Guess o g) = normCut4 (typeOf o g) (zOf g) := by
  unfold normCut4Guess normCut4
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, zOf_xor_atom]

theorem zOf_normCut59Guess (o : Output) (g : W40) :
    zOf (normCut59Guess o g) =
      normCut59 (typeOf o g) (zOf g) (G o g (5 : Fin 10)) := by
  unfold normCut59Guess normCut59
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, zOf_xor_atom]

theorem typeOf_normBaseGuess (o : Output) (g : W40) :
    typeOf o (normBaseGuess o g) = typeOf o g := by
  unfold normBaseGuess
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, typeOf_xor_atom]

theorem typeOf_normCut0Guess (o : Output) (g : W40) :
    typeOf o (normCut0Guess o g) = typeOf o g := by
  unfold normCut0Guess
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, typeOf_xor_atom]

theorem typeOf_normCut47Guess (o : Output) (g : W40) :
    typeOf o (normCut47Guess o g) = typeOf o g := by
  unfold normCut47Guess
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, typeOf_xor_atom]

theorem typeOf_normCut4Guess (o : Output) (g : W40) :
    typeOf o (normCut4Guess o g) = typeOf o g := by
  unfold normCut4Guess
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, typeOf_xor_atom]

theorem typeOf_normCut59Guess (o : Output) (g : W40) :
    typeOf o (normCut59Guess o g) = typeOf o g := by
  unfold normCut59Guess
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, typeOf_xor_atom]

theorem recovered_normBaseGuess {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    recovered o (normBaseGuess o g) = recovered o g := by
  unfold normBaseGuess
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [flipGuess, recovered_xor_atom_eq_iff_G,
    hact.g0 g, hact.g1 g, hact.g4 g, hact.g6 g, hact.g8 g,
    hact.g27 g, hact.g59 g]

theorem recovered_normCut0Guess {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    recovered o (normCut0Guess o g) = recovered o g := by
  unfold normCut0Guess
  dsimp only
  simp only [Bool.and_eq_true]
  repeat' split
  all_goals simp_all [flipGuess, recovered_xor_atom_eq_iff_G, hact.g0 g]

theorem recovered_normCut47Guess {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    recovered o (normCut47Guess o g) = recovered o g := by
  unfold normCut47Guess
  dsimp only
  by_cases hq : (((typeOf o g).q4 &&
      ((GetBit (zOf g) 2) ^^ (GetBit (zOf g) 7))) = true)
  · have hq4 : (typeOf o g).q4 = true :=
      (Bool.and_eq_true_iff.mp hq).1
    by_cases h2 : G o g (2 : Fin 10) = true
    · simp only [hq, h2, if_true]
      exact recovered_flip_of_G h2
    · have h7 : G o g (7 : Fin 10) = true := by
        have h2f : G o g (2 : Fin 10) = false := by
          cases h : G o g (2 : Fin 10) <;> simp_all
        have hx := hact.g27 g
        rw [hq4] at hx
        rw [h2f] at hx
        simpa using hx
      have h2f : G o g (2 : Fin 10) = false := by
        cases h : G o g (2 : Fin 10) <;> simp_all
      simp only [hq, h2f, if_true, if_false]
      exact recovered_flip_of_G h7
  · simp [hq]

theorem recovered_normCut4Guess {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    recovered o (normCut4Guess o g) = recovered o g := by
  unfold normCut4Guess
  dsimp only
  simp only [Bool.and_eq_true]
  repeat' split
  all_goals simp_all [flipGuess, recovered_xor_atom_eq_iff_G, hact.g4 g]

theorem recovered_normCut59Guess {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    recovered o (normCut59Guess o g) = recovered o g := by
  unfold normCut59Guess
  dsimp only
  by_cases hq : (((typeOf o g).A && (!(typeOf o g).D) &&
      ((GetBit (zOf g) 5) ^^ (GetBit (zOf g) 9))) = true)
  · have hAD : ((typeOf o g).A && (!(typeOf o g).D)) = true :=
      (Bool.and_eq_true_iff.mp hq).1
    by_cases h5 : G o g (5 : Fin 10) = true
    · simp only [hq, h5, if_true]
      exact recovered_flip_of_G h5
    · have h9 : G o g (9 : Fin 10) = true := by
        have h5f : G o g (5 : Fin 10) = false := by
          cases h : G o g (5 : Fin 10) <;> simp_all
        have hx := hact.g59 g
        rw [hAD] at hx
        rw [h5f] at hx
        simpa using hx
      have h5f : G o g (5 : Fin 10) = false := by
        cases h : G o g (5 : Fin 10) <;> simp_all
      simp only [hq, h5f, if_true, if_false]
      exact recovered_flip_of_G h9
  · simp [hq]

theorem zOf_normalizeAt (o : Output) (g : W40) :
    zOf (normalizeAt o g) =
      normZ (typeOf o g) (zOf g)
        (G o (normCut0Guess o (normBaseGuess o g)) (2 : Fin 10))
        (G o (normCut4Guess o (normCut47Guess o
          (normCut0Guess o (normBaseGuess o g)))) (5 : Fin 10)) := by
  simp [normalizeAt, normZ, normCuts,
    zOf_normCut59Guess, zOf_normCut4Guess, zOf_normCut47Guess,
    zOf_normCut0Guess, zOf_normBaseGuess,
    typeOf_normCut59Guess, typeOf_normCut4Guess, typeOf_normCut47Guess,
    typeOf_normCut0Guess, typeOf_normBaseGuess]

theorem typeOf_normalizeAt (o : Output) (g : W40) :
    typeOf o (normalizeAt o g) = typeOf o g := by
  simp [normalizeAt, typeOf_normCut59Guess, typeOf_normCut4Guess,
    typeOf_normCut47Guess, typeOf_normCut0Guess, typeOf_normBaseGuess]

theorem recovered_normalizeAt {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    recovered o (normalizeAt o g) = recovered o g := by
  unfold normalizeAt
  rw [recovered_normCut59Guess hact, recovered_normCut4Guess hact,
    recovered_normCut47Guess hact, recovered_normCut0Guess hact,
    recovered_normBaseGuess hact]

theorem normalizeAt_KPred {o : Output} (hact : KActivityLaws o) {g : W40}
    (hE : Eligible (typeOf o g) (zOf g)) :
    KPredAt o (normalizeAt o g) := by
  unfold KPredAt
  rw [typeOf_normalizeAt, zOf_normalizeAt]
  exact KPred_normZ (typeOf o g) (zOf g)
    (G o (normCut0Guess o (normBaseGuess o g)) (2 : Fin 10))
    (G o (normCut4Guess o (normCut47Guess o
      (normCut0Guess o (normBaseGuess o g)))) (5 : Fin 10)) hE

theorem normalizeAt_spec {o : Output} (hact : KActivityLaws o) {g : W40}
    (hE : Eligible (typeOf o g) (zOf g)) :
    KPredAt o (normalizeAt o g) ∧
      recovered o (normalizeAt o g) = recovered o g :=
  ⟨normalizeAt_KPred hact hE, recovered_normalizeAt hact g⟩

/-! ## Conditional K coverage of every two-output preimage -/

theorem K_cover_recovered
    (hH1 : H1) (hA0 : CanonicalA0) (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Out s = o) :
    ∃ g : W40, KPredAt o g ∧ recovered o g = s := by
  let g0 := canonicalGuess s
  have hrec0 : recovered (Out s) g0 = s := recovered_canonical hH1 s
  have hrec : recovered o g0 = s := by
    rw [← hs]
    exact hrec0
  have hE : Eligible (typeOf o g0) (zOf g0) :=
    eligible_of_A0 o g0 (hA0 s)
  have hspec := normalizeAt_spec (hAct o) hE
  refine ⟨normalizeAt o g0, hspec.1, ?_⟩
  rw [hspec.2, hrec]

/-- Conditional K coverage: every state with output pair `o` has an accepting
K candidate, under H1, canonical A0, and the seven cheap-`G` activity laws
(quantified for every output pair).  No LD, C2E, L1, or G3 law is used. -/
theorem K_cover
    (hH1 : H1) (hA0 : CanonicalA0) (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Out s = o) :
    ∃ g : W40, KPredAt o g ∧ AcceptCircuit o g := by
  obtain ⟨g, hk, hrec⟩ := K_cover_recovered hH1 hA0 hAct hs
  refine ⟨g, hk, ?_⟩
  unfold AcceptCircuit
  rw [hrec]
  exact hs

theorem K_cover_preimage
    (hH1 : H1) (hA0 : CanonicalA0) (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Preimage o s) :
    ∃ g : W40, KPredAt o g ∧ Preimage o (recovered o g) := by
  obtain ⟨g, hk, hrec⟩ := K_cover_recovered hH1 hA0 hAct hs
  exact ⟨g, hk, by rw [hrec]; exact hs⟩

/-! ## Canonical peeling to `y & T = 0` for arbitrary guesses -/

def zWeight (z : Z10) : Nat := z.toNat

theorem zWeight_step :
    ∀ (z : Z10) (i : Fin 10), GetBit z i.val = true →
      0 < zWeight z ∧ zWeight (flipZ z i) < zWeight z := by
  decide

theorem zWeight_flipZ_true (z : Z10) (i : Fin 10)
    (h : GetBit z i.val = true) :
    zWeight (flipZ z i) < zWeight z :=
  (zWeight_step z i h).2

theorem zWeight_pos_of_get_true (z : Z10) (i : Fin 10)
    (h : GetBit z i.val = true) : 0 < zWeight z :=
  (zWeight_step z i h).1

/-- The `y & T = 0` canonical-peel stopping condition, in normalized atom
coordinates `y=z`: no coordinate which is one is also an active flip. -/
def YTZero (o : Output) (g : W40) : Prop :=
  ∀ i : Fin 10, GetBit (zOf g) i.val = true → G o g i = false

noncomputable def peelDir (o : Output) (g : W40) : Option (Fin 10) :=
  if h : ∃ i : Fin 10, GetBit (zOf g) i.val = true ∧ G o g i = true then
    some (Classical.choose h)
  else
    none

theorem peelDir_some_spec {o : Output} {g : W40} {i : Fin 10}
    (h : peelDir o g = some i) :
    GetBit (zOf g) i.val = true ∧ G o g i = true := by
  unfold peelDir at h
  by_cases hx : ∃ i : Fin 10, GetBit (zOf g) i.val = true ∧ G o g i = true
  · simp only [hx, dif_pos] at h
    injection h with hi
    rw [← hi]
    exact Classical.choose_spec hx
  · simp [hx] at h

theorem ytzero_of_peelDir_none {o : Output} {g : W40}
    (h : peelDir o g = none) : YTZero o g := by
  intro i hz
  cases hg : G o g i with
  | false => rfl
  | true =>
      have hx : ∃ i : Fin 10, GetBit (zOf g) i.val = true ∧ G o g i = true :=
        ⟨i, hz, hg⟩
      unfold peelDir at h
      simp [hx] at h

noncomputable def peelAux (fuel : Nat) (o : Output) (g : W40) : W40 :=
  match fuel with
  | 0 => g
  | n + 1 =>
      match peelDir o g with
      | some i => peelAux n o (flipGuess g i)
      | none => g

theorem recovered_peelAux (fuel : Nat) (o : Output) (g : W40) :
    recovered o (peelAux fuel o g) = recovered o g := by
  induction fuel generalizing g with
  | zero => rfl
  | succ n ih =>
      cases hd : peelDir o g with
      | none => simp [peelAux, hd]
      | some i =>
          simp only [peelAux, hd]
          rw [ih (flipGuess g i)]
          exact recovered_flip_of_G (peelDir_some_spec hd).2

theorem ytzero_peelAux (fuel : Nat) (o : Output) (g : W40)
    (hle : zWeight (zOf g) ≤ fuel) :
    YTZero o (peelAux fuel o g) := by
  induction fuel generalizing g with
  | zero =>
      have hw : zWeight (zOf g) = 0 := Nat.le_zero.mp hle
      intro i hz
      simp only [peelAux] at hz ⊢
      cases hg : G o g i with
      | false => rfl
      | true =>
          have hpos := zWeight_pos_of_get_true (zOf g) i hz
          omega
  | succ n ih =>
      cases hd : peelDir o g with
      | none =>
          simpa [peelAux, hd] using ytzero_of_peelDir_none (o := o) (g := g) hd
      | some i =>
          have hi := peelDir_some_spec hd
          have hzflip : zOf (flipGuess g i) = flipZ (zOf g) i := by
            simpa [flipGuess] using zOf_xor_atom g i
          have hdec : zWeight (zOf (flipGuess g i)) < zWeight (zOf g) := by
            rw [hzflip]
            exact zWeight_flipZ_true (zOf g) i hi.1
          have hle' : zWeight (zOf (flipGuess g i)) ≤ n := by omega
          simpa [peelAux, hd] using ih (flipGuess g i) hle'

noncomputable def canonicalPeel (o : Output) (g : W40) : W40 :=
  peelAux (zWeight (zOf g)) o g

theorem canonicalPeel_ytzero (o : Output) (g : W40) :
    YTZero o (canonicalPeel o g) := by
  unfold canonicalPeel
  exact ytzero_peelAux _ o g (Nat.le_refl _)

theorem recovered_canonicalPeel (o : Output) (g : W40) :
    recovered o (canonicalPeel o g) = recovered o g :=
  recovered_peelAux _ o g

/-! ## A total deterministic normalizer: K or canonical `y & T = 0` -/

noncomputable def normalizeOrPeel (o : Output) (g : W40) : W40 :=
  let g' := normalizeAt o g
  if KPred (typeOf o g') (zOf g') then g' else canonicalPeel o g'

theorem normalizeOrPeel_spec {o : Output} (hact : KActivityLaws o)
    (g : W40) :
    (KPredAt o (normalizeOrPeel o g) ∨
        YTZero o (normalizeOrPeel o g)) ∧
      recovered o (normalizeOrPeel o g) = recovered o g := by
  unfold normalizeOrPeel
  dsimp only
  by_cases hK : KPred (typeOf o (normalizeAt o g))
      (zOf (normalizeAt o g)) = true
  · simp only [hK, if_true]
    refine ⟨Or.inl hK, ?_⟩
    exact recovered_normalizeAt hact g
  · rw [if_neg hK]
    refine ⟨Or.inr (canonicalPeel_ytzero o (normalizeAt o g)), ?_⟩
    rw [recovered_canonicalPeel, recovered_normalizeAt hact g]

theorem normalizeOrPeel_of_eligible {o : Output} (hact : KActivityLaws o)
    {g : W40} (hE : Eligible (typeOf o g) (zOf g)) :
    KPredAt o (normalizeOrPeel o g) := by
  have hk : KPred (typeOf o (normalizeAt o g))
      (zOf (normalizeAt o g)) = true := normalizeAt_KPred hact hE
  unfold normalizeOrPeel
  dsimp only
  rw [if_pos hk]
  exact hk

end XSinV.Opt
