import XSinV.Opt.KActivityKernel.G59Chain

/-!
# Kernel-checkable branch-difference certificates for atoms 5 and 9

The reverse direction from the closed form to the state-preservation predicate
uses the same chain-prefix candidate differences as the audited period-reverse
proof.  This file proves the soundness of a reflected check for one candidate,
then proves all chain-majority conditions from the branch's `T`/`I` bits.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

/-- Candidate chain-prefix difference vector for one branch.

`K` is the last toggled chain index.  `c63` is the one optional dead-carry
wire in the atom-5 boundary branch. -/
def branchDelta (K : Nat) (c63 : Bool) (w : Wire) : Bool :=
  match w.1 with
  | .S1_ca => decide (29 ≤ w.2.val ∧ w.2.val ≤ K)
  | .S1_is => decide (30 ≤ w.2.val ∧ w.2.val ≤ K + 1)
  | .S1_cb =>
      decide (46 ≤ w.2.val ∧ w.2.val ≤ K + 17) ||
        (c63 && decide (w.2.val = 63))
  | _ => false

/-- The non-automatic majority-exception gates are precisely these chain gates. -/
def isChainGate (K : Nat) (g : Gate) : Bool :=
  match g.op with
  | .maj a b c =>
      (decide (g.lhs.1 = .S1_ca) && decide (30 ≤ g.lhs.2.val ∧ g.lhs.2.val ≤ Nat.min (K + 1) 45) &&
        decide (a.1 = .S1_ca) && decide (a.2.val + 1 = g.lhs.2.val) &&
        decide (b.1 = .S1_hi) && decide (b.2.val = g.lhs.2.val) &&
        decide (c.1 = .S1_lo) && decide (c.2.val = g.lhs.2.val))
      ||
      (decide (g.lhs.1 = .S1_cb) && decide (47 ≤ g.lhs.2.val ∧ g.lhs.2.val ≤ K + 18) &&
        decide (a.1 = .S1_cb) && decide (a.2.val + 1 = g.lhs.2.val) &&
        decide (b.1 = .S1_is) && decide (b.2.val + 17 = g.lhs.2.val) &&
        decide (c.1 = .S1_lo) && decide (c.2.val = g.lhs.2.val))
  | _ => false

/-- Ground check for gates whose derivative needs no baseline hypothesis. -/
def g59GateAutoOK (K : Nat) (c63 : Bool) (g : Gate) : Bool :=
  let d := branchDelta K c63
  match g.op with
  | .xor xs => xs.foldl (fun b w => b ^^ d w) false == d g.lhs
  | .copy x => d g.lhs == d x
  | .band a b => (!d a && !d b) && (d g.lhs == false)
  | .maj a b c =>
      if d a == d b && d b == d c then d g.lhs == d a
      else isChainGate K g

def branchAutoOK (K : Nat) (c63 : Bool) : Bool :=
  CutsetCircuit.all (g59GateAutoOK K c63)

/-- Ground check that the candidate difference toggles exactly the atom pins. -/
def branchPinOK (K : Nat) (c63 : Bool) (mask : W40) : Bool :=
  guessPins.all (fun p => branchDelta K c63 p.wire == mask.getLsbD p.bit.val)

/-- Semantic gate condition for replacing `v` by `v xor delta`. -/
def gateDeltaOK (delta : Wire → Bool) (v : Valuation) (g : Gate) : Bool :=
  g.op.eval (fun w => v w ^^ delta w) == (v g.lhs ^^ delta g.lhs)

theorem g59_foldl_xor_add (xs : List Wire) (f g : Wire → Bool) :
    xs.foldl (fun b w => b ^^ (f w ^^ g w)) false =
      (xs.foldl (fun b w => b ^^ f w) false ^^
        xs.foldl (fun b w => b ^^ g w) false) := by
  simp only [XSinV.GF2.foldl_xor, Bool.false_xor]
  exact XSinV.GF2.xorFold_xor f g xs

theorem gateAutoOK_deltaOK {K : Nat} {c63 : Bool} {v : Valuation} {g : Gate}
    (hauto : g59GateAutoOK K c63 g = true)
    (hnot : isChainGate K g = false)
    (hv : v g.lhs = g.op.eval v) :
    gateDeltaOK (branchDelta K c63) v g = true := by
  unfold gateDeltaOK
  rw [hv]
  cases hop : g.op with
  | xor xs =>
      simp only [hop, GateOp.eval]
      simp only [g59GateAutoOK, hop] at hauto
      have hauto' : xs.foldl (fun b w => b ^^ branchDelta K c63 w) false =
          branchDelta K c63 g.lhs := by simpa using hauto
      rw [g59_foldl_xor_add xs v (branchDelta K c63)]
      rw [hauto']
      simp
  | copy x =>
      simp only [hop, GateOp.eval]
      simp only [g59GateAutoOK, hop, beq_iff_eq] at hauto
      rw [hauto]
      simp
  | band a b =>
      simp only [hop, GateOp.eval]
      simp only [g59GateAutoOK, hop, Bool.and_eq_true, beq_iff_eq] at hauto
      obtain ⟨⟨hda, hdb⟩, hdl⟩ := hauto
      have hda' : branchDelta K c63 a = false := by
        cases h : branchDelta K c63 a <;> simp_all
      have hdb' : branchDelta K c63 b = false := by
        cases h : branchDelta K c63 b <;> simp_all
      simp [hda', hdb', hdl]
  | maj a b c =>
      simp only [hop, GateOp.eval]
      simp only [g59GateAutoOK, hop] at hauto
      by_cases hsame : ((branchDelta K c63 a == branchDelta K c63 b) &&
          (branchDelta K c63 b == branchDelta K c63 c)) = true
      · rw [if_pos hsame] at hauto
        simp only [Bool.and_eq_true, beq_iff_eq] at hsame
        obtain ⟨h1, h2⟩ := hsame
        have h3 : branchDelta K c63 g.lhs = branchDelta K c63 a := by
          simpa using hauto
        rw [h1, h2, h3, h1, h2]
        rw [maj3_toggle_all]
        simp
      · rw [if_neg hsame] at hauto
        have hc : isChainGate K g = true := hauto
        rw [hc] at hnot
        contradiction

theorem g59_branch_cb_value {a b c t : Bool}
    (hI : (a ^^ b) = true) (hT : (a ^^ c) = t) :
    (true ^^ b ^^ c) = t := by
  cases a <;> cases b <;> cases c <;> cases t <;> simp_all

/-! ## Delta conditions of the two chain-gate families -/

theorem g59_chain_ca_delta_exact {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {K : Nat} {c63 : Bool} (k : Nat)
    (hk29 : 29 ≤ k) (hkK : k ≤ K) (hk44 : k ≤ 44)
    (hTx : (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
        v (wire .S1_hi ⟨k + 1, by omega⟩)) = Tval v k)
    (hT : Tval v k = decide (k < K)) :
    gateDeltaOK (branchDelta K c63) v
      (⟨wire .S1_ca ⟨k + 1, by omega⟩,
        .maj (wire .S1_ca ⟨k, by omega⟩)
          (wire .S1_hi ⟨k + 1, by omega⟩)
          (wire .S1_lo ⟨k + 1, by omega⟩)⟩ : Gate) = true := by
  have hmem := caGate_mem k hk29 hk44
  have hgate := hv _ hmem
  simp only [GateOp.eval] at hgate
  unfold gateDeltaOK
  simp only [GateOp.eval]
  rw [hgate]
  have hdca : branchDelta K c63 (wire .S1_ca ⟨k, by omega⟩) = true := by
    simp [branchDelta, wire, hk29, hkK]
  have hdhi : branchDelta K c63 (wire .S1_hi ⟨k + 1, by omega⟩) = false := rfl
  have hdlo : branchDelta K c63 (wire .S1_lo ⟨k + 1, by omega⟩) = false := rfl
  have hdnext : branchDelta K c63 (wire .S1_ca ⟨k + 1, by omega⟩) =
      decide (k < K) := by
    by_cases hk : k < K
    · have hkK1 : k + 1 ≤ K := by omega
      have hk28 : 28 ≤ k := by omega
      simp [branchDelta, wire, hk, hk29, hk28, hkK1]
    · have hkK1 : ¬ k + 1 ≤ K := by omega
      have hk28 : 28 ≤ k := by omega
      simp [branchDelta, wire, hk, hk29, hk28, hkK1]
  rw [hdca, hdhi, hdlo, hdnext]
  simp only [Bool.xor_false]
  rw [maj3_toggle_first]
  have hTx' : (v (wire .S1_hi ⟨k + 1, by omega⟩) ^^
      v (wire .S1_lo ⟨k + 1, by omega⟩)) = Tval v k := by
    rw [Bool.xor_comm]
    exact hTx
  rw [hTx', hT]
  simp

theorem g59_chain_ca_delta {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {K : Nat} {c63 : Bool} (k : Nat) (g : Gate)
    (hk29 : 29 ≤ k) (hkK : k ≤ K) (hk44 : k ≤ 44)
    (hTx : (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
        v (wire .S1_hi ⟨k + 1, by omega⟩)) = Tval v k)
    (hT : Tval v k = decide (k < K))
    (hglhs : g.lhs = wire .S1_ca ⟨k + 1, by omega⟩)
    (hgop : g.op = .maj (wire .S1_ca ⟨k, by omega⟩)
      (wire .S1_hi ⟨k + 1, by omega⟩) (wire .S1_lo ⟨k + 1, by omega⟩)) :
    gateDeltaOK (branchDelta K c63) v g = true := by
  rcases g with ⟨lhs, op⟩
  simp only at hglhs hgop
  rw [hglhs, hgop]
  exact g59_chain_ca_delta_exact (v := v) (K := K) (c63 := c63)
    hv k hk29 hkK hk44 hTx hT

theorem g59_chain_cb_delta_exact {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {K : Nat} {c63 : Bool} (k : Nat)
    (hk29 : 29 ≤ k) (hkK : k ≤ K) (hk44 : k ≤ 44)
    (hT : Tval v k = decide (k < K)) (hI : Ival v k = true) :
    gateDeltaOK (branchDelta K c63) v
      (⟨wire .S1_cb ⟨k + 18, by omega⟩,
        .maj (wire .S1_cb ⟨k + 17, by omega⟩)
          (wire .S1_is ⟨k + 1, by omega⟩)
          (wire .S1_lo ⟨k + 18, by omega⟩)⟩ : Gate) = true := by
  have hmem := cbGate_mem k hk29 (by omega)
  have hgate := hv _ hmem
  simp only [GateOp.eval] at hgate
  unfold gateDeltaOK
  simp only [GateOp.eval]
  rw [hgate]
  have hk64 : k < 64 := by omega
  have hk1 : k + 1 < 64 := by omega
  have hk17 : k + 17 < 64 := by omega
  have hk18 : k + 18 < 64 := by omega
  have hdcold : branchDelta K c63 (wire .S1_cb ⟨k + 17, by omega⟩) = true := by
    simp [branchDelta, wire, hk29, hkK]
  have hdis : branchDelta K c63 (wire .S1_is ⟨k + 1, by omega⟩) = true := by
    simp [branchDelta, wire, hk29, hkK]
  have hdlo : branchDelta K c63 (wire .S1_lo ⟨k + 18, by omega⟩) = false := by
    rfl
  have hdnext : branchDelta K c63 (wire .S1_cb ⟨k + 18, by omega⟩) =
      decide (k < K) := by
    by_cases hk : k < K
    · have hkK1 : k + 18 ≤ K + 17 := by omega
      have hne : k + 18 ≠ 63 := by omega
      have hk28 : 28 ≤ k := by omega
      simp [branchDelta, wire, hk, hk29, hk28, hkK1, hne]
    · have hkK1 : ¬ k + 18 ≤ K + 17 := by omega
      have hne : k + 18 ≠ 63 := by omega
      have hk28 : 28 ≤ k := by omega
      simp [branchDelta, wire, hk, hk29, hk28, hkK1, hne]
  rw [hdcold, hdis, hdlo, hdnext]
  simp only [Bool.xor_false]
  rw [maj3_toggle_first_two]
  have hI' : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_cb ⟨k + 17, by omega⟩)) = true := by
    simpa [Ival, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk17] using hI
  have hT' : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_is ⟨k + 1, by omega⟩)) = Tval v k := by
    simp [Tval, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk1]
  have hbval := g59_branch_cb_value hI' hT'
  rw [hbval, hT]
  simp

theorem g59_chain_cb_delta {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {K : Nat} {c63 : Bool} (k : Nat) (g : Gate)
    (hk29 : 29 ≤ k) (hkK : k ≤ K) (hk44 : k ≤ 44)
    (hT : Tval v k = decide (k < K)) (hI : Ival v k = true)
    (hglhs : g.lhs = wire .S1_cb ⟨k + 18, by omega⟩)
    (hgop : g.op = .maj (wire .S1_cb ⟨k + 17, by omega⟩)
      (wire .S1_is ⟨k + 1, by omega⟩) (wire .S1_lo ⟨k + 18, by omega⟩)) :
    gateDeltaOK (branchDelta K c63) v g = true := by
  rcases g with ⟨lhs, op⟩
  simp only at hglhs hgop
  rw [hglhs, hgop]
  exact g59_chain_cb_delta_exact (v := v) (K := K) (c63 := c63)
    hv k hk29 hkK hk44 hT hI

theorem g59_chain_cb63_delta {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (c63 : Bool) (hc63 : c63 = (Tval v 45 == Ival v 45)) :
    gateDeltaOK (branchDelta 45 c63) v
      (⟨wire .S1_cb 63,
        .maj (wire .S1_cb 62) (wire .S1_is 46) (wire .S1_lo 63)⟩ : Gate) = true := by
  have hgate := hv _ cb63_mem
  simp only [GateOp.eval] at hgate
  unfold gateDeltaOK
  simp only [GateOp.eval]
  rw [hgate]
  have hdcb62 : branchDelta 45 c63 (wire .S1_cb 62) = true := by
    cases c63 <;> decide
  have hdis46 : branchDelta 45 c63 (wire .S1_is 46) = true := by
    cases c63 <;> decide
  have hdlo63 : branchDelta 45 c63 (wire .S1_lo 63) = false := rfl
  have hdlhs : branchDelta 45 c63 (wire .S1_cb 63) = c63 := by
    cases c63 <;> decide
  rw [hdcb62, hdis46, hdlo63, hdlhs]
  simp only [Bool.xor_false]
  rw [maj3_toggle_first_two]
  have hcbis : (v (wire .S1_cb 62) ^^ v (wire .S1_is 46)) =
      (Ival v 45 ^^ Tval v 45) := by
    simp [Ival, Tval, g59Bit, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  rw [show (true ^^ v (wire .S1_cb 62) ^^ v (wire .S1_is 46)) =
      (true ^^ (v (wire .S1_cb 62) ^^ v (wire .S1_is 46))) by rw [Bool.xor_assoc],
    hcbis]
  subst c63
  cases Tval v 45 <;> cases Ival v 45 <;> simp [Bool.xor_assoc]

theorem branchAutoOK_30_33 : ∀ j : Fin 4,
    branchAutoOK (30 + j.val) false = true := by decide

theorem branchPinOK_30_33 : ∀ j : Fin 4,
    branchPinOK (30 + j.val) false (atom 9) = true := by decide

theorem branchAutoOK_34_44 : ∀ j : Fin 11,
    branchAutoOK (34 + j.val) false = true := by decide

theorem branchPinOK_34_44 : ∀ j : Fin 11,
    branchPinOK (34 + j.val) false (atom 5) = true := by decide

theorem branchAutoOK_45_false : branchAutoOK 45 false = true := by decide
theorem branchAutoOK_45_true : branchAutoOK 45 true = true := by decide
theorem branchPinOK_45_false : branchPinOK 45 false (atom 5) = true := by decide
theorem branchPinOK_45_true : branchPinOK 45 true (atom 5) = true := by decide

end XSinV.Opt.KActivityKernel
