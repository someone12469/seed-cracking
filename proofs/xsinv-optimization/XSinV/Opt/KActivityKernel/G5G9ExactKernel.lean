import XSinV.Opt.KActivityKernel.G59Branch

/-!
# Kernel-only exact laws for the coupled activity atoms 5 and 9

The two flips differ by guess pin 29 (`S1_is[35]`).  Under the common open
condition `A29 & !D`, the carry `S1_cb[51]` toggles exactly when
`A30*A31*A32*A33`.  Consequently exactly one of the two flips preserves the
state; this proves the original `KActivityLaws.g59` field without `bv_decide`.

The stronger pointwise formulas

`G5 = A & !D & P` and `G9 = A & !D & !P`

are proved as well.  Forward direction uses the compact difference closures;
the reverse direction uses verifies the same explicit branch-difference
vectors as the independently audited period-reverse certificate, now with a
kernel-only reflected check.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

/-! ## Generic difference helpers -/

theorem basicDiff_evalCircuit (mask : W40) (facts : List ClosureFact)
    (hvalid : facts.all (validBasic mask facts) = true)
    (horder : basicOrderCheck facts = true)
    (o : Output) (g : W40) {w : Wire} {b : Bool} {ids : List Nat}
    (hsup : supOK facts ids (bitOfWire w) b = true) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ mask)) w = b := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ mask)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ mask)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ mask).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ mask)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ mask)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ mask)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ mask)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ mask)] at h2
    exact h1.symm.trans h2
  have hsem := basic_facts_hold mask facts hvalid horder v v' g hv hv' hp hp' ho1 ho2
  have h := supOK_sound (diffVal v v') facts ids (bitOfWire w) b hsup
    (fun j hj _ => hsem j hj)
  rw [wireParity_bitOfWire] at h
  exact h

theorem g5_basic_diff (o : Output) (g : W40) {w : Wire} {b : Bool} {ids : List Nat}
    (hsup : supOK g5BasicFacts ids (bitOfWire w) b = true) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom 5)) w = b :=
  basicDiff_evalCircuit (atom 5) g5BasicFacts g5BasicAll_valid g5BasicOrderOK o g hsup

theorem g9_basic_diff (o : Output) (g : W40) {w : Wire} {b : Bool} {ids : List Nat}
    (hsup : supOK g9BasicFacts ids (bitOfWire w) b = true) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom 9)) w = b :=
  basicDiff_evalCircuit (atom 9) g9BasicFacts g9BasicAll_valid g9BasicOrderOK o g hsup

theorem g59_val'_eq_xor {v v' : Valuation} {w : Wire} {b : Bool}
    (h : diffVal v v' w = b) : v' w = (v w ^^ b) := by
  unfold diffVal at h
  rw [← h]
  simp

theorem g59_bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem g59_bool_eq_of_xor_true {a b : Bool} (h : (a ^^ b) = true) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem g59_diff_maj_first_only {v v' : Valuation} {w a b c : Wire}
    (hw : v w = maj3 (v a) (v b) (v c))
    (hw' : v' w = maj3 (v' a) (v' b) (v' c))
    (ha : diffVal v v' a = true) (hb : diffVal v v' b = false)
    (hc : diffVal v v' c = false) :
    diffVal v v' w = (v b ^^ v c) := by
  have ha' := g59_val'_eq_xor ha
  have hb' := g59_val'_eq_xor hb
  have hc' := g59_val'_eq_xor hc
  unfold diffVal
  rw [hw, hw', ha', hb', hc']
  rw [maj3_toggle_first]
  simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem g59_diff_maj_first_two {v v' : Valuation} {w a b c : Wire}
    (hw : v w = maj3 (v a) (v b) (v c))
    (hw' : v' w = maj3 (v' a) (v' b) (v' c))
    (ha : diffVal v v' a = true) (hb : diffVal v v' b = true)
    (hc : diffVal v v' c = false) :
    diffVal v v' w = (true ^^ v a ^^ v b) := by
  have ha' := g59_val'_eq_xor ha
  have hb' := g59_val'_eq_xor hb
  have hc' := g59_val'_eq_xor hc
  unfold diffVal
  rw [hw, hw', ha', hb', hc']
  rw [maj3_toggle_first_two]
  simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem g59_diff_maj_all_false {v v' : Valuation} {w a b c : Wire}
    (hw : v w = maj3 (v a) (v b) (v c))
    (hw' : v' w = maj3 (v' a) (v' b) (v' c))
    (ha : diffVal v v' a = false) (hb : diffVal v v' b = false)
    (hc : diffVal v v' c = false) : diffVal v v' w = false := by
  have ha' := g59_val'_eq_xor ha
  have hb' := g59_val'_eq_xor hb
  have hc' := g59_val'_eq_xor hc
  unfold diffVal
  rw [hw, hw', ha', hb', hc']
  simp

/-- Prefix product `T_30 * ... * T_{29+n}`. -/
def g59Q (v : Valuation) : Nat → Bool
  | 0 => true
  | n + 1 => g59Q v n && Tval v (30 + n)

theorem T_xor_to_Tval (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (k : Nat) (hk29 : 29 ≤ k) (hk44 : k ≤ 44) :
    (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
      v (wire .S1_hi ⟨k + 1, by omega⟩)) = Tval v k := by
  have h := T_xor_at v hv k hk29 hk44
  rw [h]
  have hk64 : k < 64 := by omega
  have hk1 : k + 1 < 64 := by omega
  simp [Tval, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk1]

theorem g59_val_eq_xor_zero {v v' : Valuation} {w : Wire}
    (h : diffVal v v' w = false) : v w = v' w := by
  unfold diffVal at h
  exact g59_bool_eq_of_xor_false h

theorem g59_xor_diff_swap {a b a' b' : Bool}
    (h : (a ^^ b) = (a' ^^ b')) : (a ^^ a') = (b ^^ b') := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

theorem g59_hi_eq_of_txor {lo hi ca isv : Bool}
    (h : (lo ^^ hi) = (ca ^^ isv)) :
    hi = (lo ^^ ca ^^ isv) := by
  cases lo <;> cases hi <;> cases ca <;> cases isv <;> simp_all

theorem g59_lockstep_sem : ∀ (ca cb lo hi isv lo18 : Bool),
    hi = (lo ^^ ca ^^ isv) → (ca ^^ cb) = true → (ca ^^ isv) = true →
      (maj3 ca lo hi ^^ maj3 cb isv lo18) = true := by
  intro ca cb lo hi isv lo18 hhi hI hT
  cases ca <;> cases lo <;> cases lo18 <;>
    simp_all [maj3]

theorem g59_xor6_diff : ∀ (a b c d e f a' b' c' d' e' f' : Bool),
    (a ^^ b ^^ c ^^ d ^^ e ^^ f) = false →
    (a' ^^ b' ^^ c' ^^ d' ^^ e' ^^ f') = false →
    (a ^^ a') =
      ((b ^^ b') ^^ (c ^^ c') ^^ (d ^^ d') ^^ (e ^^ e') ^^ (f ^^ f')) := by
  intro a b c d e f a' b' c' d' e' f' h h'
  have ha : a = (b ^^ c ^^ d ^^ e ^^ f) := by
    apply g59_bool_eq_of_xor_false
    simpa only [Bool.xor_assoc] using h
  have ha' : a' = (b' ^^ c' ^^ d' ^^ e' ^^ f') := by
    apply g59_bool_eq_of_xor_false
    simpa only [Bool.xor_assoc] using h'
  rw [ha, ha']
  simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem g59_cb_delta_value {a b c t : Bool}
    (hI : (a ^^ b) = true) (hT : (a ^^ c) = t) :
    (true ^^ b ^^ c) = t := by
  cases a <;> cases b <;> cases c <;> cases t <;> simp_all

theorem g59_diff_eq_of_xor_identity {v v' : Valuation} {a b c d : Wire}
    (h1 : (v a ^^ v b) = (v c ^^ v d))
    (h2 : (v' a ^^ v' b) = (v' c ^^ v' d))
    (hc : v c = v' c) (hd : v d = v' d) :
    diffVal v v' a = diffVal v v' b := by
  unfold diffVal
  apply g59_xor_diff_swap
  have h3 : (v a ^^ v b) = (v' a ^^ v' b) := by
    rw [h1, h2, hc, hd]
  exact h3

theorem g59_state_lo_diff_zero_of_G (o : Output) (g : W40) (n : Fin 10)
    (hG : G o g n = true) (i : Fin 64) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom n))
      (wire .S1_lo i) = false := by
  have hrec : recovered o (g ^^^ atom n) = recovered o g := by
    simpa [flipGuess] using recovered_flip_of_G hG
  have hlo : wireWord (evalCircuit o (g ^^^ atom n)) .S1_lo =
      wireWord (evalCircuit o g) .S1_lo := by
    exact congrArg State.lo hrec
  have h1 := wireWord_getLsbD_nat (evalCircuit o (g ^^^ atom n)) .S1_lo i.val i.isLt
  have h2 := wireWord_getLsbD_nat (evalCircuit o g) .S1_lo i.val i.isLt
  have hbit : evalCircuit o (g ^^^ atom n) (wire .S1_lo i) =
      evalCircuit o g (wire .S1_lo i) := by
    simp only [wire]
    rw [← h1, ← h2, hlo]
  unfold diffVal
  rw [hbit]
  cases evalCircuit o g (wire .S1_lo i) <;> simp

theorem g59_state_hi_diff_zero_of_G (o : Output) (g : W40) (n : Fin 10)
    (hG : G o g n = true) (i : Fin 64) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom n))
      (wire .S1_hi i) = false := by
  have hrec : recovered o (g ^^^ atom n) = recovered o g := by
    simpa [flipGuess] using recovered_flip_of_G hG
  have hhi : wireWord (evalCircuit o (g ^^^ atom n)) .S1_hi =
      wireWord (evalCircuit o g) .S1_hi := by
    exact congrArg State.hi hrec
  have h1 := wireWord_getLsbD_nat (evalCircuit o (g ^^^ atom n)) .S1_hi i.val i.isLt
  have h2 := wireWord_getLsbD_nat (evalCircuit o g) .S1_hi i.val i.isLt
  have hbit : evalCircuit o (g ^^^ atom n) (wire .S1_hi i) =
      evalCircuit o g (wire .S1_hi i) := by
    simp only [wire]
    rw [← h1, ← h2, hhi]
  unfold diffVal
  rw [hbit]
  cases evalCircuit o g (wire .S1_hi i) <;> simp

theorem g59_output1_diff_zero (o : Output) (g mask : W40) (i : Fin 64) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ mask))
      (wire .S1_out i) = false := by
  unfold diffVal
  have h1 := wireWord_getLsbD_nat (evalCircuit o g) .S1_out i.val i.isLt
  have h2 := wireWord_getLsbD_nat (evalCircuit o (g ^^^ mask)) .S1_out i.val i.isLt
  simp only [wire]
  rw [← h1, ← h2, evalCircuit_out1 o g, evalCircuit_out1 o (g ^^^ mask)]
  cases o.1.getLsbD i.val <;> simp

theorem g59_output2_diff_zero (o : Output) (g mask : W40) (i : Fin 64) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ mask))
      (wire .S2_out i) = false := by
  unfold diffVal
  have h1 := wireWord_getLsbD_nat (evalCircuit o g) .S2_out i.val i.isLt
  have h2 := wireWord_getLsbD_nat (evalCircuit o (g ^^^ mask)) .S2_out i.val i.isLt
  simp only [wire]
  rw [← h1, ← h2, evalCircuit_out2 o g, evalCircuit_out2 o (g ^^^ mask)]
  cases o.2.getLsbD i.val <;> simp

theorem g59_Tval_eq_AAct (o : Output) (g : W40) (k : Nat)
    (hk : k < 64) (hk1 : k + 1 < 64) :
    Tval (evalCircuit o g) k = AAct o g k := by
  unfold Tval g59Bit AAct AWord
  simp only [wire]
  rw [wireWord_getLsbD_nat (evalCircuit o g) .S1_ca k hk,
    wireWord_getLsbD_nat (evalCircuit o g) .S1_is (k + 1) hk1]
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk1]

theorem g59_eval_out1_bit (o : Output) (g : W40) (i : Fin 64) :
    evalCircuit o g (wire .S1_out i) = o.1.getLsbD i.val := by
  have h := wireWord_getLsbD (evalCircuit o g) .S1_out i
  rw [evalCircuit_out1 o g] at h
  exact h.symm

theorem g59Q_eq_AProduct (o : Output) (g : W40) :
    g59Q (evalCircuit o g) 4 = AProduct o g := by
  simp [g59Q, AProduct, g59_Tval_eq_AAct o g 30 (by decide),
    g59_Tval_eq_AAct o g 31 (by decide),
    g59_Tval_eq_AAct o g 32 (by decide),
    g59_Tval_eq_AAct o g 33 (by decide)]

theorem g59_evalCircuit_eq_of_sat (o : Output) (g : W40) (v : Valuation)
    (hgate : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hinit : ∀ x, externalInputB x = true → initialValuation o g x = v x) :
    v = evalCircuit o g := by
  have hrun := runGates_agree CutsetCircuit [] (initialValuation o g) v
    hinit (by simp) topoFrom_nil_CutsetCircuit hgate
  funext x
  rcases wire_covered x with he | hm
  · exact (hrun x (Or.inl he)).symm
  · exact (hrun x (Or.inr (Or.inr hm))).symm

theorem g59_I_of_TD {a b c D : Bool} (h : (b ^^ c) = D) :
    (a ^^ b) = ((a ^^ c) ^^ D) := by
  rw [← h]
  cases a <;> cases b <;> cases c <;> simp_all

theorem g59_I29_eq (v : Valuation) (g : W40) (o : Output)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hout47 : v (wire .S1_out 47) = o.1.getLsbD 47) :
    Ival v 29 = (Tval v 29 ^^ (dLinBit g ^^ o.1.getLsbD 47)) := by
  have hBD := baseline_D v g o hv hp hout47
  have h := g59_I_of_TD (a := v (wire .S1_ca 29)) hBD
  simpa [Ival, Tval, g59Bit] using h

theorem maj3_swap23 (a b c : Bool) : maj3 a b c = maj3 a c b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem g59_lockstep_at {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {k : Nat} (hk29 : 29 ≤ k) (hk44 : k ≤ 44)
    (hTx : (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
        v (wire .S1_hi ⟨k + 1, by omega⟩)) = Tval v k)
    (hT : Tval v k = true) (hI : Ival v k = true) :
    Ival v (k + 1) = true := by
  have hmemCa := caGate_mem k hk29 hk44
  have hmemCb := cbGate_mem k hk29 (by omega)
  have hca := hv _ hmemCa
  have hcb := hv _ hmemCb
  simp only [GateOp.eval] at hca hcb
  have hk64 : k < 64 := by omega
  have hk1 : k + 1 < 64 := by omega
  have hk17 : k + 17 < 64 := by omega
  have hk18 : k + 18 < 64 := by omega
  have hT' : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_is ⟨k + 1, by omega⟩)) = true := by
    simpa [Tval, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk1] using hT
  have hI' : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_cb ⟨k + 17, by omega⟩)) = true := by
    simpa [Ival, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk17] using hI
  have hTx' : (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
      v (wire .S1_hi ⟨k + 1, by omega⟩)) =
      (v (wire .S1_ca ⟨k, by omega⟩) ^^
        v (wire .S1_is ⟨k + 1, by omega⟩)) := by
    rw [hTx]
    simp [Tval, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk1]
  have hhi := g59_hi_eq_of_txor hTx'
  have hres := g59_lockstep_sem
    (v (wire .S1_ca ⟨k, by omega⟩))
    (v (wire .S1_cb ⟨k + 17, by omega⟩))
    (v (wire .S1_lo ⟨k + 1, by omega⟩))
    (v (wire .S1_hi ⟨k + 1, by omega⟩))
    (v (wire .S1_is ⟨k + 1, by omega⟩))
    (v (wire .S1_lo ⟨k + 18, by omega⟩))
    hhi hI' hT'
  have hcaEq : v (wire .S1_ca ⟨k + 1, by omega⟩) =
      maj3 (v (wire .S1_ca ⟨k, by omega⟩))
        (v (wire .S1_hi ⟨k + 1, by omega⟩))
        (v (wire .S1_lo ⟨k + 1, by omega⟩)) := hca
  have hcbEq : v (wire .S1_cb ⟨k + 18, by omega⟩) =
      maj3 (v (wire .S1_cb ⟨k + 17, by omega⟩))
        (v (wire .S1_is ⟨k + 1, by omega⟩))
        (v (wire .S1_lo ⟨k + 18, by omega⟩)) := hcb
  have hcaEq' : v (wire .S1_ca ⟨k + 1, by omega⟩) =
      maj3 (v (wire .S1_ca ⟨k, by omega⟩))
        (v (wire .S1_lo ⟨k + 1, by omega⟩))
        (v (wire .S1_hi ⟨k + 1, by omega⟩)) := by
    rw [hcaEq, maj3_swap23]
  have hEq : (v (wire .S1_ca ⟨k + 1, by omega⟩) ^^
      v (wire .S1_cb ⟨k + 18, by omega⟩)) = true := by
    rw [hcaEq', hcbEq]
    exact hres
  simpa [Ival, g59Bit, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk18] using hEq

theorem g59_Ivals_of_I29 (v : Valuation)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (K : Nat) (hK30 : 30 ≤ K) (hK44 : K ≤ 44)
    (hI29 : Ival v 29 = true)
    (hT29 : Tval v 29 = true)
    (hTpre : ∀ j, 30 ≤ j → j < K → Tval v j = true) :
    ∀ j, 29 ≤ j → j ≤ K → Ival v j = true := by
  have hmain : ∀ n, n ≤ K - 29 → Ival v (29 + n) = true := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa using hI29
    | succ n ih =>
        intro hsn
        have hbound : n ≤ K - 29 := by omega
        have hIn := ih hbound
        have hnK : 29 + n < K := by omega
        have hn44 : 29 + n ≤ 44 := by omega
        have hT : Tval v (29 + n) = true := by
          by_cases hn0 : n = 0
          · subst hn0
            simpa using hT29
          · exact hTpre (29 + n) (by omega) hnK
        have hTx := T_xor_to_Tval v hv (29 + n) (by omega) hn44
        have hstep := g59_lockstep_at hv (by omega) hn44 hTx hT hIn
        simpa [Nat.add_assoc] using hstep
  intro j hj29 hjK
  have h := hmain (j - 29) (by omega)
  rwa [show 29 + (j - 29) = j by omega] at h

theorem g59_G_of_candidate (o : Output) (g : W40) (n : Fin 10)
    (K : Nat) (c63 : Bool)
    (hpin : branchPinOK K c63 (atom n) = true)
    (hdelta : ∀ g₀ ∈ CutsetCircuit,
      gateDeltaOK (branchDelta K c63) (evalCircuit o g) g₀ = true) :
    G o g n = true := by
  let v := evalCircuit o g
  let delta := branchDelta K c63
  let u : Valuation := fun w => v w ^^ delta w
  have huSat : ∀ g₀ ∈ CutsetCircuit, u g₀.lhs = g₀.op.eval u := by
    intro g₀ hg
    have h := hdelta g₀ hg
    have h' : g₀.op.eval u = u g₀.lhs := by
      simpa [gateDeltaOK, u, delta] using h
    exact h'.symm
  have hvout1 : ∀ i : Fin 64, v (wire .S1_out i) = o.1.getLsbD i.val := by
    intro i
    have h := wireWord_getLsbD v .S1_out i
    rw [show wireWord v .S1_out = o.1 from evalCircuit_out1 o g] at h
    exact h.symm
  have hvout2 : ∀ i : Fin 64, v (wire .S2_out i) = o.2.getLsbD i.val := by
    intro i
    have h := wireWord_getLsbD v .S2_out i
    rw [show wireWord v .S2_out = o.2 from evalCircuit_out2 o g] at h
    exact h.symm
  have huInit : ∀ x, externalInputB x = true →
      initialValuation o (g ^^^ atom n) x = u x := by
    intro x hx
    rcases x with ⟨grp, i⟩
    cases grp with
    | S1_out =>
        rw [initialValuation_out1_bit]
        change o.1.getLsbD i.val = u (wire .S1_out i)
        have hd : delta (wire .S1_out i) = false := by
          simp [delta, branchDelta, wire]
        simp [u, v, hd, hvout1]
    | S2_out =>
        rw [initialValuation_out2_bit]
        change o.2.getLsbD i.val = u (wire .S2_out i)
        have hd : delta (wire .S2_out i) = false := by
          simp [delta, branchDelta, wire]
        simp [u, v, hd, hvout2]
    | S1_lo | S1_hi | S1_ca | S1_is | S1_cb | S2_lo | S2_hi | S2_ca | S2_is | S2_cb =>
        have hx' := hx
        simp only [externalInputB] at hx'
        have hmem := memWire_eq_true.mp hx'
        rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
        rw [← hpeq, initialValuation_guessPin o (g ^^^ atom n) p hp]
        have hpd : delta p.wire = (atom n).getLsbD p.bit.val := by
          have hpall := (List.all_eq_true.mp hpin) p hp
          simpa [delta] using hpall
        have hvpin : v p.wire = g.getLsbD p.bit.val :=
          pin_values_of_pinMatch o g p hp
        have hxor : (g ^^^ atom n).getLsbD p.bit.val =
            (g.getLsbD p.bit.val ^^ (atom n).getLsbD p.bit.val) :=
          BitVec.getLsbD_xor ..
        simp [u, v, delta, hpd, hvpin, hxor]
  have hu_eq : u = evalCircuit o (g ^^^ atom n) :=
    g59_evalCircuit_eq_of_sat o (g ^^^ atom n) u huSat huInit
  have hu_lo : ∀ i : Fin 64, u (wire .S1_lo i) = v (wire .S1_lo i) := by
    intro i
    simp [u, delta, branchDelta, wire]
  have hu_hi : ∀ i : Fin 64, u (wire .S1_hi i) = v (wire .S1_hi i) := by
    intro i
    simp [u, delta, branchDelta, wire]
  have hlo_word : wireWord (evalCircuit o (g ^^^ atom n)) .S1_lo =
      wireWord v .S1_lo := by
    rw [← hu_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat u .S1_lo i hi, wireWord_getLsbD_nat v .S1_lo i hi]
    exact hu_lo ⟨i, hi⟩
  have hhi_word : wireWord (evalCircuit o (g ^^^ atom n)) .S1_hi =
      wireWord v .S1_hi := by
    rw [← hu_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat u .S1_hi i hi, wireWord_getLsbD_nat v .S1_hi i hi]
    exact hu_hi ⟨i, hi⟩
  have hrec : recovered o (g ^^^ atom n) = recovered o g := by
    unfold recovered
    dsimp only
    rw [hlo_word, hhi_word]
  unfold G flipGuess
  simp [hrec]

theorem g59_chain_delta_of_chain {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {K : Nat} {c63 : Bool} (g : Gate) (hg : g ∈ CutsetCircuit)
    (hc : isChainGate K g = true)
    (hK30 : 30 ≤ K) (hK44 : K ≤ 44)
    (hTdec : ∀ j, 29 ≤ j → j ≤ K → Tval v j = decide (j < K))
    (hIall : ∀ j, 29 ≤ j → j ≤ K → Ival v j = true) :
    gateDeltaOK (branchDelta K c63) v g = true := by
  cases hop : g.op with
  | maj a b c =>
      have hcs := hc
      simp [isChainGate, hop] at hcs
      rcases hcs with hca | hcb
      · rcases hca with ⟨⟨⟨⟨⟨⟨⟨hgl, hrange⟩, hag⟩, haidx⟩, hbg⟩, hbidx⟩, hcg⟩, hcidx⟩
        rcases hrange with ⟨hlow, hhi⟩
        let k : Nat := g.lhs.2.val - 1
        have hk29 : 29 ≤ k := by omega
        have hmin : Nat.min (K + 1) 45 = K + 1 := by
          apply Nat.min_eq_left
          omega
        have hhi' : g.lhs.2.val ≤ K + 1 := by rw [hmin] at hhi; exact hhi
        have hkK : k ≤ K := by omega
        have hk44 : k ≤ 44 := by omega
        have hglhs : g.lhs = wire .S1_ca ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hgl
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hawire : a = wire .S1_ca ⟨k, by omega⟩ := by
          apply Prod.ext
          · exact hag
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hbwire : b = wire .S1_hi ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hbg
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hcwire : c = wire .S1_lo ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hcg
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hgop : g.op = .maj (wire .S1_ca ⟨k, by omega⟩)
            (wire .S1_hi ⟨k + 1, by omega⟩) (wire .S1_lo ⟨k + 1, by omega⟩) := by
          rw [hop, hawire, hbwire, hcwire]
        have hTxraw := T_xor_at v hv k hk29 hk44
        have hk64 : k < 64 := by omega
        have hk1 : k + 1 < 64 := by omega
        have hTx : (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
            v (wire .S1_hi ⟨k + 1, by omega⟩)) = Tval v k := by
          rw [hTxraw]
          simp [Tval, g59Bit, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk1]
        exact g59_chain_ca_delta hv k g hk29 hkK hk44 hTx
          (hTdec k hk29 hkK) hglhs hgop
      · rcases hcb with ⟨⟨⟨⟨⟨⟨⟨hgl, hrange⟩, hag⟩, haidx⟩, hbg⟩, hbidx⟩, hcg⟩, hcidx⟩
        rcases hrange with ⟨hlow, hhi⟩
        let k : Nat := g.lhs.2.val - 18
        have hk29 : 29 ≤ k := by omega
        have hkK : k ≤ K := by omega
        have hk44 : k ≤ 44 := by omega
        have hglhs : g.lhs = wire .S1_cb ⟨k + 18, by omega⟩ := by
          apply Prod.ext
          · exact hgl
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hawire : a = wire .S1_cb ⟨k + 17, by omega⟩ := by
          apply Prod.ext
          · exact hag
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hbwire : b = wire .S1_is ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hbg
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hcwire : c = wire .S1_lo ⟨k + 18, by omega⟩ := by
          apply Prod.ext
          · exact hcg
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hgop : g.op = .maj (wire .S1_cb ⟨k + 17, by omega⟩)
            (wire .S1_is ⟨k + 1, by omega⟩) (wire .S1_lo ⟨k + 18, by omega⟩) := by
          rw [hop, hawire, hbwire, hcwire]
        exact g59_chain_cb_delta hv k g hk29 hkK hk44
          (hTdec k hk29 hkK) (hIall k hk29 hkK) hglhs hgop
  | xor xs => simp [isChainGate, hop] at hc
  | copy x => simp [isChainGate, hop] at hc
  | band x y => simp [isChainGate, hop] at hc

theorem g59_open_of_G9 (o : Output) (g : W40) (hG : G o g (9 : Fin 10) = true) :
    aBit g = true ∧ (dLinBit g ^^ o.1.getLsbD 47) = false := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 9)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 9)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hsLo : ∀ i : Fin 64, (diffVal v v') (wire .S1_lo i) = false :=
    fun i => g59_state_lo_diff_zero_of_G o g 9 hG i
  have hsHi : ∀ i : Fin 64, (diffVal v v') (wire .S1_hi i) = false :=
    fun i => g59_state_hi_diff_zero_of_G o g 9 hG i
  have hca29 : (diffVal v v') (wire .S1_ca 29) = true :=
    g9_basic_diff o g (ids := g9SupS1Ca29) (w := wire .S1_ca 29) (b := true) (by decide)
  have his30 : (diffVal v v') (wire .S1_is 30) = true :=
    g9_basic_diff o g (ids := g9SupS1Is30) (w := wire .S1_is 30) (b := true) (by decide)
  have his31 : (diffVal v v') (wire .S1_is 31) = true :=
    g9_basic_diff o g (ids := g9SupS1Is31) (w := wire .S1_is 31) (b := true) (by decide)
  have hcb46 : (diffVal v v') (wire .S1_cb 46) = true :=
    g9_basic_diff o g (ids := g9SupS1Cb46) (w := wire .S1_cb 46) (b := true) (by decide)
  have his14 : (diffVal v v') (wire .S1_is 14) = false :=
    g9_basic_diff o g (ids := g9SupS1Is14) (w := wire .S1_is 14) (b := false) (by decide)
  have hcb30 : (diffVal v v') (wire .S1_cb 30) = false :=
    g9_basic_diff o g (ids := g9SupS1Cb30) (w := wire .S1_cb 30) (b := false) (by decide)
  have hca30 : (diffVal v v') (wire .S1_ca 30) = aBit g := by
    have hmem := caGate_mem 29 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at hw hw'
    have h := g59_diff_maj_first_only hw hw' hca29
      (hsHi ⟨30, by decide⟩) (hsLo ⟨30, by decide⟩)
    have h' : (diffVal v v') (wire .S1_ca 30) =
        (v (wire .S1_hi 30) ^^ v (wire .S1_lo 30)) := by simpa using h
    exact h'.trans (baseline_A v g hv hp)
  have hout31 : (diffVal v v') (wire .S1_out 31) = false :=
    g59_output1_diff_zero o g (atom 9) ⟨31, by decide⟩
  have hlinv := g59_hi31_linear v hv
  have hlinv' := g59_hi31_linear v' hv'
  have hhi31formula : (diffVal v v') (wire .S1_hi 31) = (true ^^ aBit g) := by
    have h6 := g59_xor6_diff
      (v (wire .S1_hi 31)) (v (wire .S1_out 31)) (v (wire .S1_is 31))
      (v (wire .S1_is 14)) (v (wire .S1_ca 30)) (v (wire .S1_cb 30))
      (v' (wire .S1_hi 31)) (v' (wire .S1_out 31)) (v' (wire .S1_is 31))
      (v' (wire .S1_is 14)) (v' (wire .S1_ca 30)) (v' (wire .S1_cb 30))
      hlinv hlinv'
    change (diffVal v v') (wire .S1_hi 31) =
      ((diffVal v v') (wire .S1_out 31) ^^ (diffVal v v') (wire .S1_is 31) ^^ (diffVal v v') (wire .S1_is 14) ^^
        (diffVal v v') (wire .S1_ca 30) ^^ (diffVal v v') (wire .S1_cb 30)) at h6
    rw [hout31, his31, his14, hca30, hcb30] at h6
    simpa [Bool.false_xor, Bool.xor_false] using h6
  have hAtrue : aBit g = true := by
    have hz : (diffVal v v') (wire .S1_hi 31) = false := by
      simpa using hsHi ⟨31, by decide⟩
    rw [hhi31formula] at hz
    simpa using hz
  let D : Bool := dLinBit g ^^ o.1.getLsbD 47
  have hcb47 : (diffVal v v') (wire .S1_cb 47) = (true ^^ D) := by
    have hmem := cbGate_mem 29 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at hw hw'
    have h := g59_diff_maj_first_two hw hw' hcb46 his30
      (hsLo ⟨47, by decide⟩)
    have h' : (diffVal v v') (wire .S1_cb 47) =
        (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) := by simpa using h
    rw [h']
    have hBD := baseline_D v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)
    change (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) = (true ^^ D)
    calc
      (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) =
          (true ^^ (v (wire .S1_cb 46) ^^ v (wire .S1_is 30))) := by
        rw [Bool.xor_assoc]
      _ = (true ^^ D) := by rw [hBD]
  have hlo48 : (diffVal v v') (wire .S1_lo 48) = D := by
    have hw := hv _ lo48_mem
    have hw' := hv' _ lo48_mem
    simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at hw hw'
    have hout48 : (diffVal v v') (wire .S1_out 48) = false :=
      g59_output1_diff_zero o g (atom 9) ⟨48, by decide⟩
    change diffVal v v' (wire .S1_lo 48) = D
    unfold diffVal
    rw [hw, hw', g59_val'_eq_xor his31, g59_val'_eq_xor hcb47,
      g59_val'_eq_xor hout48]
    simp [D, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  have hDfalse : D = false := by
    have hz : (diffVal v v') (wire .S1_lo 48) = false := by
      simpa using hsLo ⟨48, by decide⟩
    rw [hlo48] at hz
    exact hz
  exact ⟨hAtrue, hDfalse⟩

theorem g59_open_of_G5 (o : Output) (g : W40) (hG : G o g (5 : Fin 10) = true) :
    aBit g = true ∧ (dLinBit g ^^ o.1.getLsbD 47) = false := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 5)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 5)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hsLo : ∀ i : Fin 64, (diffVal v v') (wire .S1_lo i) = false :=
    fun i => g59_state_lo_diff_zero_of_G o g 5 hG i
  have hsHi : ∀ i : Fin 64, (diffVal v v') (wire .S1_hi i) = false :=
    fun i => g59_state_hi_diff_zero_of_G o g 5 hG i
  have hca29 : (diffVal v v') (wire .S1_ca 29) = true :=
    g5_basic_diff o g (ids := g5SupS1Ca29) (w := wire .S1_ca 29) (b := true) (by decide)
  have his30 : (diffVal v v') (wire .S1_is 30) = true :=
    g5_basic_diff o g (ids := g5SupS1Is30) (w := wire .S1_is 30) (b := true) (by decide)
  have his31 : (diffVal v v') (wire .S1_is 31) = true :=
    g5_basic_diff o g (ids := g5SupS1Is31) (w := wire .S1_is 31) (b := true) (by decide)
  have hcb46 : (diffVal v v') (wire .S1_cb 46) = true :=
    g5_basic_diff o g (ids := g5SupS1Cb46) (w := wire .S1_cb 46) (b := true) (by decide)
  have his14 : (diffVal v v') (wire .S1_is 14) = false :=
    g5_basic_diff o g (ids := g5SupS1Is14) (w := wire .S1_is 14) (b := false) (by decide)
  have hcb30 : (diffVal v v') (wire .S1_cb 30) = false :=
    g5_basic_diff o g (ids := g5SupS1Cb30) (w := wire .S1_cb 30) (b := false) (by decide)
  have hca30 : (diffVal v v') (wire .S1_ca 30) = aBit g := by
    have hmem := caGate_mem 29 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at hw hw'
    have h := g59_diff_maj_first_only hw hw' hca29
      (hsHi ⟨30, by decide⟩) (hsLo ⟨30, by decide⟩)
    have h' : (diffVal v v') (wire .S1_ca 30) =
        (v (wire .S1_hi 30) ^^ v (wire .S1_lo 30)) := by simpa using h
    exact h'.trans (baseline_A v g hv hp)
  have hout31 : (diffVal v v') (wire .S1_out 31) = false :=
    g59_output1_diff_zero o g (atom 5) ⟨31, by decide⟩
  have hlinv := g59_hi31_linear v hv
  have hlinv' := g59_hi31_linear v' hv'
  have hhi31formula : (diffVal v v') (wire .S1_hi 31) = (true ^^ aBit g) := by
    have h6 := g59_xor6_diff
      (v (wire .S1_hi 31)) (v (wire .S1_out 31)) (v (wire .S1_is 31))
      (v (wire .S1_is 14)) (v (wire .S1_ca 30)) (v (wire .S1_cb 30))
      (v' (wire .S1_hi 31)) (v' (wire .S1_out 31)) (v' (wire .S1_is 31))
      (v' (wire .S1_is 14)) (v' (wire .S1_ca 30)) (v' (wire .S1_cb 30))
      hlinv hlinv'
    change (diffVal v v') (wire .S1_hi 31) =
      ((diffVal v v') (wire .S1_out 31) ^^ (diffVal v v') (wire .S1_is 31) ^^ (diffVal v v') (wire .S1_is 14) ^^
        (diffVal v v') (wire .S1_ca 30) ^^ (diffVal v v') (wire .S1_cb 30)) at h6
    rw [hout31, his31, his14, hca30, hcb30] at h6
    simpa [Bool.false_xor, Bool.xor_false] using h6
  have hAtrue : aBit g = true := by
    have hz : (diffVal v v') (wire .S1_hi 31) = false := by
      simpa using hsHi ⟨31, by decide⟩
    rw [hhi31formula] at hz
    simpa using hz
  let D : Bool := dLinBit g ^^ o.1.getLsbD 47
  have hcb47 : (diffVal v v') (wire .S1_cb 47) = (true ^^ D) := by
    have hmem := cbGate_mem 29 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at hw hw'
    have h := g59_diff_maj_first_two hw hw' hcb46 his30
      (hsLo ⟨47, by decide⟩)
    have h' : (diffVal v v') (wire .S1_cb 47) =
        (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) := by simpa using h
    rw [h']
    have hBD := baseline_D v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)
    change (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) = (true ^^ D)
    calc
      (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) =
          (true ^^ (v (wire .S1_cb 46) ^^ v (wire .S1_is 30))) := by
        rw [Bool.xor_assoc]
      _ = (true ^^ D) := by rw [hBD]
  have hlo48 : (diffVal v v') (wire .S1_lo 48) = D := by
    have hw := hv _ lo48_mem
    have hw' := hv' _ lo48_mem
    simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at hw hw'
    have hout48 : (diffVal v v') (wire .S1_out 48) = false :=
      g59_output1_diff_zero o g (atom 5) ⟨48, by decide⟩
    change diffVal v v' (wire .S1_lo 48) = D
    unfold diffVal
    rw [hw, hw', g59_val'_eq_xor his31, g59_val'_eq_xor hcb47,
      g59_val'_eq_xor hout48]
    simp [D, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  have hDfalse : D = false := by
    have hz : (diffVal v v') (wire .S1_lo 48) = false := by
      simpa using hsLo ⟨48, by decide⟩
    rw [hlo48] at hz
    exact hz
  exact ⟨hAtrue, hDfalse⟩

theorem g59_G_of_chain_branch (o : Output) (g : W40) (n : Fin 10) (K : Nat)
    (hK30 : 30 ≤ K) (hK44 : K ≤ 44)
    (hAtrue : aBit g = true)
    (hDfalse : (dLinBit g ^^ o.1.getLsbD 47) = false)
    (hTpre : ∀ j, 30 ≤ j → j < K → Tval (evalCircuit o g) j = true)
    (hTK : Tval (evalCircuit o g) K = false)
    (hauto : branchAutoOK K false = true)
    (hpin : branchPinOK K false (atom n) = true) :
    G o g n = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hT29 : Tval v 29 = true := by
    rw [g59_T29_eq_aBit v g hv hp]
    exact hAtrue
  have hI29 : Ival v 29 = true := by
    rw [g59_I29_eq v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)]
    change (Tval v 29 ^^ (dLinBit g ^^ o.1.getLsbD 47)) = true
    rw [hT29, hDfalse]
    simp
  have hIall := g59_Ivals_of_I29 v hv K hK30 hK44 hI29 hT29 hTpre
  have hTdec : ∀ j, 29 ≤ j → j ≤ K → Tval v j = decide (j < K) := by
    intro j hj29 hjK
    by_cases hj29eq : j = 29
    · subst hj29eq
      have hlt : 29 < K := by omega
      simp [hT29, hlt]
    · by_cases hjk : j < K
      · have hj30 : 30 ≤ j := by omega
        have ht := hTpre j hj30 hjk
        have hdec : decide (j < K) = true := by simp [hjk]
        rw [hdec]
        simpa [v] using ht
      · have hjeq : j = K := by omega
        subst j
        have hdec : decide (K < K) = false := by simp
        rw [hdec]
        simpa [v] using hTK
  have hdelta : ∀ g₀ ∈ CutsetCircuit,
      gateDeltaOK (branchDelta K false) v g₀ = true := by
    intro g₀ hg
    by_cases hc : isChainGate K g₀ = true
    · exact g59_chain_delta_of_chain hv g₀ hg hc hK30 hK44 hTdec hIall
    · have hc0 : isChainGate K g₀ = false := by
        cases h : isChainGate K g₀ <;> simp_all
      have ha := (List.all_eq_true.mp hauto) g₀ hg
      exact gateAutoOK_deltaOK ha hc0 (hv g₀ hg)
  exact g59_G_of_candidate o g n K false hpin hdelta

theorem g59_forward_chain {v v' : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hsLo : ∀ i : Fin 64, diffVal v v' (wire .S1_lo i) = false)
    (hsHi : ∀ i : Fin 64, diffVal v v' (wire .S1_hi i) = false)
    (hT29 : Tval v 29 = true)
    (hI30 : Ival v 30 = true)
    (hca29 : diffVal v v' (wire .S1_ca 29) = true)
    (his31 : diffVal v v' (wire .S1_is 31) = true)
    (hcb47 : diffVal v v' (wire .S1_cb 47) = true) :
    diffVal v v' (wire .S1_is 35) = g59Q v 4 ∧
    diffVal v v' (wire .S1_ca 34) = g59Q v 4 ∧
    diffVal v v' (wire .S1_cb 51) = g59Q v 4 := by
  have hmain : ∀ (n : Nat) (hn : n ≤ 3),
      (diffVal v v') (wire .S1_ca ⟨30 + n, by omega⟩) = g59Q v n ∧
      (diffVal v v') (wire .S1_is ⟨31 + n, by omega⟩) = g59Q v n ∧
      (diffVal v v') (wire .S1_cb ⟨47 + n, by omega⟩) = g59Q v n ∧
      (g59Q v n = true → Ival v (30 + n) = true) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hmem := caGate_mem 29 (by omega) (by omega)
          have hw := hv _ hmem
          have hw' := hv' _ hmem
          simp only [GateOp.eval] at hw hw'
          have hd := g59_diff_maj_first_only hw hw' hca29
            (hsHi ⟨30, by decide⟩) (hsLo ⟨30, by decide⟩)
          rw [hd]
          rw [Bool.xor_comm]
          rw [T_xor_to_Tval v hv 29 (by omega) (by omega)]
          exact hT29
        · simpa [g59Q] using his31
        · simpa [g59Q] using hcb47
        · intro _
          simpa [g59Q] using hI30
    | succ n ih =>
        intro hsn
        have hprev := ih (by omega)
        rcases hprev with ⟨hcaN, hisN, hcbN, hcond⟩
        have hcaNext : (diffVal v v') (wire .S1_ca ⟨30 + n + 1, by omega⟩) = g59Q v (n + 1) := by
          have hmem := caGate_mem (30 + n) (by omega) (by omega)
          have hw := hv _ hmem
          have hw' := hv' _ hmem
          simp only [GateOp.eval] at hw hw'
          by_cases hQn : g59Q v n = true
          · have hct : (diffVal v v') (wire .S1_ca ⟨30 + n, by omega⟩) = true := by
              simpa [hQn] using hcaN
            have hd := g59_diff_maj_first_only hw hw' hct
              (hsHi ⟨30 + n + 1, by omega⟩) (hsLo ⟨30 + n + 1, by omega⟩)
            rw [hd, Bool.xor_comm, T_xor_to_Tval v hv (30 + n) (by omega) (by omega)]
            simp [g59Q, hQn]
          · have hQnf : g59Q v n = false := by
              cases h : g59Q v n <;> simp_all
            have hcf : (diffVal v v') (wire .S1_ca ⟨30 + n, by omega⟩) = false := by
              simpa [hQnf] using hcaN
            have hd := g59_diff_maj_all_false hw hw' hcf
              (hsHi ⟨30 + n + 1, by omega⟩) (hsLo ⟨30 + n + 1, by omega⟩)
            rw [hd]
            simp [g59Q, hQnf]
        have hisNext : (diffVal v v') (wire .S1_is ⟨31 + n + 1, by omega⟩) = g59Q v (n + 1) := by
          have h1 := T_xor_at v hv (31 + n) (by omega) (by omega)
          have h2 := T_xor_at v' hv' (31 + n) (by omega) (by omega)
          have hloEq : v (wire .S1_lo ⟨31 + n + 1, by omega⟩) =
              v' (wire .S1_lo ⟨31 + n + 1, by omega⟩) :=
            g59_val_eq_xor_zero (hsLo ⟨31 + n + 1, by omega⟩)
          have hhiEq : v (wire .S1_hi ⟨31 + n + 1, by omega⟩) =
              v' (wire .S1_hi ⟨31 + n + 1, by omega⟩) :=
            g59_val_eq_xor_zero (hsHi ⟨31 + n + 1, by omega⟩)
          have heq := g59_diff_eq_of_xor_identity
            (a := wire .S1_ca ⟨31 + n, by omega⟩)
            (b := wire .S1_is ⟨31 + n + 1, by omega⟩)
            (c := wire .S1_lo ⟨31 + n + 1, by omega⟩)
            (d := wire .S1_hi ⟨31 + n + 1, by omega⟩)
            h1.symm h2.symm hloEq hhiEq
          rw [← heq]
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcaNext
        have hcbNext : (diffVal v v') (wire .S1_cb ⟨30 + n + 18, by omega⟩) = g59Q v (n + 1) := by
          have hmem := cbGate_mem (30 + n) (by omega) (by omega)
          have hw := hv _ hmem
          have hw' := hv' _ hmem
          simp only [GateOp.eval] at hw hw'
          by_cases hQn : g59Q v n = true
          · have hcbt : (diffVal v v') (wire .S1_cb ⟨30 + n + 17, by omega⟩) = true := by
              simpa [hQn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcbN
            have hist : (diffVal v v') (wire .S1_is ⟨30 + n + 1, by omega⟩) = true := by
              simpa [hQn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hisN
            have hd := g59_diff_maj_first_two hw hw' hcbt hist
              (hsLo ⟨30 + n + 18, by omega⟩)
            rw [hd]
            have hIraw : (v (wire .S1_ca ⟨30 + n, by omega⟩) ^^
                v (wire .S1_cb ⟨30 + n + 17, by omega⟩)) = true := by
              have hk := hcond hQn
              simpa [Ival, g59Bit, Nat.mod_eq_of_lt (by omega : 30 + n < 64),
                Nat.mod_eq_of_lt (by omega : 30 + n + 17 < 64)] using hk
            have hTraw : (v (wire .S1_ca ⟨30 + n, by omega⟩) ^^
                v (wire .S1_is ⟨30 + n + 1, by omega⟩)) = Tval v (30 + n) := by
              simp [Tval, g59Bit, Nat.mod_eq_of_lt (by omega : 30 + n < 64),
                Nat.mod_eq_of_lt (by omega : 30 + n + 1 < 64)]
            have hbval := g59_branch_cb_value hIraw hTraw
            rw [hbval]
            simp [g59Q, hQn]
          · have hQnf : g59Q v n = false := by
              cases h : g59Q v n <;> simp_all
            have hcbf : (diffVal v v') (wire .S1_cb ⟨30 + n + 17, by omega⟩) = false := by
              simpa [hQnf, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcbN
            have hisf : (diffVal v v') (wire .S1_is ⟨30 + n + 1, by omega⟩) = false := by
              simpa [hQnf, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hisN
            have hd := g59_diff_maj_all_false hw hw' hcbf hisf
              (hsLo ⟨30 + n + 18, by omega⟩)
            rw [hd]
            simp [g59Q, hQnf]
        have hcondNext : g59Q v (n + 1) = true → Ival v (30 + n + 1) = true := by
          intro hq
          have hpair : (g59Q v n = true) ∧ (Tval v (30 + n) = true) := by
            simpa [g59Q] using hq
          have hIk := hcond hpair.1
          have htx := T_xor_to_Tval v hv (30 + n) (by omega) (by omega)
          have hstep := g59_lockstep_at hv (by omega) (by omega) htx hpair.2 hIk
          simpa [Nat.add_assoc] using hstep
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [Nat.add_assoc] using hcaNext
        · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hisNext
        · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcbNext
        · simpa [Nat.add_assoc] using hcondNext
  rcases hmain 3 (by omega) with ⟨hca33, his34, hcb50, hcond33⟩
  have hca34 : (diffVal v v') (wire .S1_ca 34) = g59Q v 4 := by
    have hmem := caGate_mem 33 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval] at hw hw'
    by_cases hQ3 : g59Q v 3 = true
    · have hct : (diffVal v v') (wire .S1_ca 33) = true := by simpa [hQ3] using hca33
      have hd := g59_diff_maj_first_only hw hw' hct
        (hsHi ⟨34, by decide⟩) (hsLo ⟨34, by decide⟩)
      have hd' : (diffVal v v') (wire .S1_ca 34) =
          (v (wire .S1_hi 34) ^^ v (wire .S1_lo 34)) := by simpa using hd
      have htx : (v (wire .S1_lo 34) ^^ v (wire .S1_hi 34)) = Tval v 33 := by
        simpa using T_xor_to_Tval v hv 33 (by omega) (by omega)
      rw [hd', Bool.xor_comm, htx]
      have hQ4 : g59Q v 4 = Tval v 33 := by
        change (g59Q v 3 && Tval v 33) = Tval v 33
        rw [hQ3]
        simp
      rw [hQ4]
    · have hQ3f : g59Q v 3 = false := by cases h : g59Q v 3 <;> simp_all
      have hcf : (diffVal v v') (wire .S1_ca 33) = false := by simpa [hQ3f] using hca33
      have hd := g59_diff_maj_all_false hw hw' hcf
        (hsHi ⟨34, by decide⟩) (hsLo ⟨34, by decide⟩)
      have hd' : (diffVal v v') (wire .S1_ca 34) = false := by simpa using hd
      rw [hd']
      have hQ4 : g59Q v 4 = false := by
        change (g59Q v 3 && Tval v 33) = false
        rw [hQ3f]
        simp
      rw [hQ4]
  have hcb51 : (diffVal v v') (wire .S1_cb 51) = g59Q v 4 := by
    have hmem := cbGate_mem 33 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval] at hw hw'
    by_cases hQ3 : g59Q v 3 = true
    · have hcbt : (diffVal v v') (wire .S1_cb 50) = true := by simpa [hQ3] using hcb50
      have hist : (diffVal v v') (wire .S1_is 34) = true := by simpa [hQ3] using his34
      have hd := g59_diff_maj_first_two hw hw' hcbt hist
        (hsLo ⟨51, by decide⟩)
      have hd' : (diffVal v v') (wire .S1_cb 51) =
          (true ^^ v (wire .S1_cb 50) ^^ v (wire .S1_is 34)) := by simpa using hd
      rw [hd']
      have hIraw : (v (wire .S1_ca 33) ^^ v (wire .S1_cb 50)) = true := by
        have hk := hcond33 hQ3
        simpa [Ival, g59Bit] using hk
      have hTraw : (v (wire .S1_ca 33) ^^ v (wire .S1_is 34)) = Tval v 33 := by
        simp [Tval, g59Bit]
      have hbval := g59_branch_cb_value hIraw hTraw
      rw [hbval]
      have hQ4 : g59Q v 4 = Tval v 33 := by
        change (g59Q v 3 && Tval v 33) = Tval v 33
        rw [hQ3]
        simp
      rw [hQ4]
    · have hQ3f : g59Q v 3 = false := by cases h : g59Q v 3 <;> simp_all
      have hcbf : (diffVal v v') (wire .S1_cb 50) = false := by simpa [hQ3f] using hcb50
      have hisf : (diffVal v v') (wire .S1_is 34) = false := by simpa [hQ3f] using his34
      have hd := g59_diff_maj_all_false hw hw' hcbf hisf
        (hsLo ⟨51, by decide⟩)
      have hd' : (diffVal v v') (wire .S1_cb 51) = false := by simpa using hd
      rw [hd']
      have hQ4 : g59Q v 4 = false := by
        change (g59Q v 3 && Tval v 33) = false
        rw [hQ3f]
        simp
      rw [hQ4]
  have his35 : (diffVal v v') (wire .S1_is 35) = g59Q v 4 := by
    have h1 := T_xor_at v hv 34 (by omega) (by omega)
    have h2 := T_xor_at v' hv' 34 (by omega) (by omega)
    have hloEq : v (wire .S1_lo 35) = v' (wire .S1_lo 35) :=
      g59_val_eq_xor_zero (hsLo ⟨35, by decide⟩)
    have hhiEq : v (wire .S1_hi 35) = v' (wire .S1_hi 35) :=
      g59_val_eq_xor_zero (hsHi ⟨35, by decide⟩)
    have heq := g59_diff_eq_of_xor_identity
      (a := wire .S1_ca 34) (b := wire .S1_is 35)
      (c := wire .S1_lo 35) (d := wire .S1_hi 35)
      h1.symm h2.symm hloEq hhiEq
    exact heq.symm.trans hca34
  exact ⟨his35, hca34, hcb51⟩

theorem g59_exists_first_30_33 (v : Valuation)
    (hnotall : (Tval v 30 && Tval v 31 && Tval v 32 && Tval v 33) = false) :
    ∃ K, 30 ≤ K ∧ K ≤ 33 ∧
      (∀ j, 30 ≤ j → j < K → Tval v j = true) ∧ Tval v K = false := by
  by_cases h30 : Tval v 30 = true
  · by_cases h31 : Tval v 31 = true
    · by_cases h32 : Tval v 32 = true
      · have h33 : Tval v 33 = false := by
          have h := hnotall
          simp [h30, h31, h32] at h
          exact h
        refine ⟨33, by omega, by omega, ?_, h33⟩
        intro j hj hjlt
        have hcases : j = 30 ∨ j = 31 ∨ j = 32 := by omega
        rcases hcases with rfl | rfl | rfl <;> assumption
      · have h32f : Tval v 32 = false := by
          cases h : Tval v 32 <;> simp_all
        refine ⟨32, by omega, by omega, ?_, h32f⟩
        intro j hj hjlt
        have hcases : j = 30 ∨ j = 31 := by omega
        rcases hcases with rfl | rfl <;> assumption
    · have h31f : Tval v 31 = false := by
        cases h : Tval v 31 <;> simp_all
      refine ⟨31, by omega, by omega, ?_, h31f⟩
      intro j hj hjlt
      have hj' : j = 30 := by omega
      subst hj'
      exact h30
  · have h30f : Tval v 30 = false := by
      cases h : Tval v 30 <;> simp_all
    refine ⟨30, by omega, by omega, ?_, h30f⟩
    intro j hj hjlt
    omega

theorem g59_exists_first_34_44 (v : Valuation)
    (hnotall : (Tval v 34 && Tval v 35 && Tval v 36 && Tval v 37 && Tval v 38 &&
      Tval v 39 && Tval v 40 && Tval v 41 && Tval v 42 && Tval v 43 && Tval v 44) = false) :
    ∃ K, 34 ≤ K ∧ K ≤ 44 ∧
      (∀ j, 34 ≤ j → j < K → Tval v j = true) ∧ Tval v K = false := by
  by_cases h34 : Tval v 34 = true
  ·
    by_cases h35 : Tval v 35 = true
    ·
      by_cases h36 : Tval v 36 = true
      ·
        by_cases h37 : Tval v 37 = true
        ·
          by_cases h38 : Tval v 38 = true
          ·
            by_cases h39 : Tval v 39 = true
            ·
              by_cases h40 : Tval v 40 = true
              ·
                by_cases h41 : Tval v 41 = true
                ·
                  by_cases h42 : Tval v 42 = true
                  ·
                    by_cases h43 : Tval v 43 = true
                    ·
                      by_cases h44 : Tval v 44 = true
                      ·
                        exfalso
                        have hh := hnotall
                        simp [h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44] at hh
                      ·
                        have h44f : Tval v 44 = false := by cases h : Tval v 44 <;> simp_all
                        refine ⟨44, by omega, by omega, ?_, h44f⟩
                        intro j hj hjlt
                        have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 := by omega
                        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                    ·
                      have h43f : Tval v 43 = false := by cases h : Tval v 43 <;> simp_all
                      refine ⟨43, by omega, by omega, ?_, h43f⟩
                      intro j hj hjlt
                      have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 := by omega
                      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                  ·
                    have h42f : Tval v 42 = false := by cases h : Tval v 42 <;> simp_all
                    refine ⟨42, by omega, by omega, ?_, h42f⟩
                    intro j hj hjlt
                    have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 := by omega
                    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                ·
                  have h41f : Tval v 41 = false := by cases h : Tval v 41 <;> simp_all
                  refine ⟨41, by omega, by omega, ?_, h41f⟩
                  intro j hj hjlt
                  have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 := by omega
                  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
              ·
                have h40f : Tval v 40 = false := by cases h : Tval v 40 <;> simp_all
                refine ⟨40, by omega, by omega, ?_, h40f⟩
                intro j hj hjlt
                have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 := by omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            ·
              have h39f : Tval v 39 = false := by cases h : Tval v 39 <;> simp_all
              refine ⟨39, by omega, by omega, ?_, h39f⟩
              intro j hj hjlt
              have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl <;> assumption
          ·
            have h38f : Tval v 38 = false := by cases h : Tval v 38 <;> simp_all
            refine ⟨38, by omega, by omega, ?_, h38f⟩
            intro j hj hjlt
            have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 := by omega
            rcases hcases with rfl | rfl | rfl | rfl <;> assumption
        ·
          have h37f : Tval v 37 = false := by cases h : Tval v 37 <;> simp_all
          refine ⟨37, by omega, by omega, ?_, h37f⟩
          intro j hj hjlt
          have hcases : j = 34 ∨ j = 35 ∨ j = 36 := by omega
          rcases hcases with rfl | rfl | rfl <;> assumption
      ·
        have h36f : Tval v 36 = false := by cases h : Tval v 36 <;> simp_all
        refine ⟨36, by omega, by omega, ?_, h36f⟩
        intro j hj hjlt
        have hcases : j = 34 ∨ j = 35 := by omega
        rcases hcases with rfl | rfl <;> assumption
    ·
      have h35f : Tval v 35 = false := by cases h : Tval v 35 <;> simp_all
      refine ⟨35, by omega, by omega, ?_, h35f⟩
      intro j hj hjlt
      have hcases : j = 34 := by omega
      rcases hcases with rfl <;> assumption
  ·
    have h34f : Tval v 34 = false := by cases h : Tval v 34 <;> simp_all
    refine ⟨34, by omega, by omega, ?_, h34f⟩
    intro j hj hjlt
    omega

theorem G9_of_exact_kernel (o : Output) (g : W40)
    (hF : ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) &&
      !(AProduct o g)) = true) :
    G o g (9 : Fin 10) = true := by
  have hF' := hF
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF'
  rcases hF' with ⟨⟨hA, hD⟩, hPnot⟩
  have hP : AProduct o g = false := by
    cases h : AProduct o g <;> simp_all
  let v := evalCircuit o g
  have hTall : (Tval v 30 && Tval v 31 && Tval v 32 && Tval v 33) =
      AProduct o g := by
    simp [v, AProduct, g59_Tval_eq_AAct o g 30 (by decide),
      g59_Tval_eq_AAct o g 31 (by decide),
      g59_Tval_eq_AAct o g 32 (by decide),
      g59_Tval_eq_AAct o g 33 (by decide)]
  have hnotall : (Tval v 30 && Tval v 31 && Tval v 32 && Tval v 33) = false := by
    rw [hTall]
    exact hP
  rcases g59_exists_first_30_33 v hnotall with ⟨K, hK30, hK33, hTpre, hTK⟩
  have hauto : branchAutoOK K false = true := by
    let j : Fin 4 := ⟨K - 30, by omega⟩
    have hj : 30 + j.val = K := by dsimp [j]; omega
    have h := branchAutoOK_30_33 j
    rwa [hj] at h
  have hpin : branchPinOK K false (atom 9) = true := by
    let j : Fin 4 := ⟨K - 30, by omega⟩
    have hj : 30 + j.val = K := by dsimp [j]; omega
    have h := branchPinOK_30_33 j
    rwa [hj] at h
  exact g59_G_of_chain_branch o g 9 K hK30 (by omega) hA hD hTpre hTK hauto hpin

theorem gate_eq_of_lhs_op {g₁ g₂ : Gate} (hl : g₁.lhs = g₂.lhs) (ho : g₁.op = g₂.op) :
    g₁ = g₂ := by
  cases g₁
  cases g₂
  simp_all

theorem g59_chain_delta_of_chain45 {v : Valuation}
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    {c63 : Bool} (hc63 : c63 = (Tval v 45 == Ival v 45))
    (g : Gate) (hg : g ∈ CutsetCircuit) (hc : isChainGate 45 g = true)
    (hTdec : ∀ j, 29 ≤ j → j ≤ 44 → Tval v j = true)
    (hIall : ∀ j, 29 ≤ j → j ≤ 44 → Ival v j = true) :
    gateDeltaOK (branchDelta 45 c63) v g = true := by
  cases hop : g.op with
  | maj a b c =>
      have hcs := hc
      simp [isChainGate, hop] at hcs
      rcases hcs with hca | hcb
      · rcases hca with ⟨⟨⟨⟨⟨⟨⟨hgl, hrange⟩, hag⟩, haidx⟩, hbg⟩, hbidx⟩, hcg⟩, hcidx⟩
        rcases hrange with ⟨hlow, hhi⟩
        let k : Nat := g.lhs.2.val - 1
        have hk29 : 29 ≤ k := by omega
        have hhi' : g.lhs.2.val ≤ 45 := by simpa using hhi
        have hk44 : k ≤ 44 := by omega
        have hglhs : g.lhs = wire .S1_ca ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hgl
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hawire : a = wire .S1_ca ⟨k, by omega⟩ := by
          apply Prod.ext
          · exact hag
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hbwire : b = wire .S1_hi ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hbg
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hcwire : c = wire .S1_lo ⟨k + 1, by omega⟩ := by
          apply Prod.ext
          · exact hcg
          · apply Fin.ext
            dsimp [wire, k]
            omega
        have hgop : g.op = .maj (wire .S1_ca ⟨k, by omega⟩)
            (wire .S1_hi ⟨k + 1, by omega⟩) (wire .S1_lo ⟨k + 1, by omega⟩) := by
          rw [hop, hawire, hbwire, hcwire]
        have hTx := T_xor_to_Tval v hv k hk29 hk44
        have hTk : Tval v k = decide (k < 45) := by
          rw [hTdec k hk29 hk44]
          simp [show k < 45 by omega]
        exact g59_chain_ca_delta (K := 45) (c63 := c63)
          hv k g hk29 (by omega) hk44 hTx hTk hglhs hgop
      · rcases hcb with ⟨⟨⟨⟨⟨⟨⟨hgl, hrange⟩, hag⟩, haidx⟩, hbg⟩, hbidx⟩, hcg⟩, hcidx⟩
        rcases hrange with ⟨hlow, hhi⟩
        let k : Nat := g.lhs.2.val - 18
        have hk29 : 29 ≤ k := by omega
        have hk45 : k ≤ 45 := by omega
        by_cases hk44 : k ≤ 44
        · have hglhs : g.lhs = wire .S1_cb ⟨k + 18, by omega⟩ := by
            apply Prod.ext
            · exact hgl
            · apply Fin.ext
              dsimp [wire, k]
              omega
          have hawire : a = wire .S1_cb ⟨k + 17, by omega⟩ := by
            apply Prod.ext
            · exact hag
            · apply Fin.ext
              dsimp [wire, k]
              omega
          have hbwire : b = wire .S1_is ⟨k + 1, by omega⟩ := by
            apply Prod.ext
            · exact hbg
            · apply Fin.ext
              dsimp [wire, k]
              omega
          have hcwire : c = wire .S1_lo ⟨k + 18, by omega⟩ := by
            apply Prod.ext
            · exact hcg
            · apply Fin.ext
              dsimp [wire, k]
              omega
          have hgop : g.op = .maj (wire .S1_cb ⟨k + 17, by omega⟩)
              (wire .S1_is ⟨k + 1, by omega⟩) (wire .S1_lo ⟨k + 18, by omega⟩) := by
            rw [hop, hawire, hbwire, hcwire]
          have hTk : Tval v k = decide (k < 45) := by
            rw [hTdec k hk29 hk44]
            simp [show k < 45 by omega]
          exact g59_chain_cb_delta (K := 45) (c63 := c63)
            hv k g hk29 (by omega) hk44 hTk (hIall k hk29 hk44) hglhs hgop
        · have hk45eq : k = 45 := by omega
          have hglhs : g.lhs = wire .S1_cb 63 := by
            apply Prod.ext
            · exact hgl
            · apply Fin.ext
              dsimp [wire, k] at *
              omega
          have hawire : a = wire .S1_cb 62 := by
            apply Prod.ext
            · exact hag
            · apply Fin.ext
              dsimp [wire, k] at *
              omega
          have hbwire : b = wire .S1_is 46 := by
            apply Prod.ext
            · exact hbg
            · apply Fin.ext
              dsimp [wire, k] at *
              omega
          have hcwire : c = wire .S1_lo 63 := by
            apply Prod.ext
            · exact hcg
            · apply Fin.ext
              dsimp [wire, k] at *
              omega
          have hgop : g.op = .maj (wire .S1_cb 62) (wire .S1_is 46) (wire .S1_lo 63) := by
            rw [hop, hawire, hbwire, hcwire]
          have hgeq : g = (⟨wire .S1_cb 63,
              .maj (wire .S1_cb 62) (wire .S1_is 46) (wire .S1_lo 63)⟩ : Gate) :=
            gate_eq_of_lhs_op hglhs hgop
          rw [hgeq]
          exact g59_chain_cb63_delta hv c63 hc63
  | xor xs => simp [isChainGate, hop] at hc
  | copy x => simp [isChainGate, hop] at hc
  | band x y => simp [isChainGate, hop] at hc

theorem g59_G5_boundary_branch (o : Output) (g : W40)
    (hAtrue : aBit g = true)
    (hDfalse : (dLinBit g ^^ o.1.getLsbD 47) = false)
    (hTpre : ∀ j, 30 ≤ j → j ≤ 44 → Tval (evalCircuit o g) j = true) :
    G o g (5 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hT29 : Tval v 29 = true := by
    rw [g59_T29_eq_aBit v g hv hp]
    exact hAtrue
  have hI29 : Ival v 29 = true := by
    rw [g59_I29_eq v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)]
    change (Tval v 29 ^^ (dLinBit g ^^ o.1.getLsbD 47)) = true
    rw [hT29, hDfalse]
    simp
  have hIall : ∀ j, 29 ≤ j → j ≤ 44 → Ival v j = true :=
    g59_Ivals_of_I29 v hv 44 (by omega) (by omega) hI29 hT29
      (fun j hj hlt => hTpre j hj (by omega))
  have hI45 : Ival v 45 = true := by
    have htx := T_xor_to_Tval v hv 44 (by omega) (by omega)
    have hI44 := hIall 44 (by omega) (by omega)
    have h := g59_lockstep_at hv (k := 44) (by omega) (by omega) htx
      (hTpre 44 (by omega) (by omega)) hI44
    simpa using h
  let c63 : Bool := (Tval v 45 == Ival v 45)
  have hauto : branchAutoOK 45 c63 = true := by
    cases c63 <;> simp [branchAutoOK_45_false, branchAutoOK_45_true]
  have hpin : branchPinOK 45 c63 (atom 5) = true := by
    cases c63 <;> simp [branchPinOK_45_false, branchPinOK_45_true]
  have hdelta : ∀ g₀ ∈ CutsetCircuit,
      gateDeltaOK (branchDelta 45 c63) v g₀ = true := by
    intro g₀ hg
    by_cases hc : isChainGate 45 g₀ = true
    · exact g59_chain_delta_of_chain45 hv (c63 := c63) rfl g₀ hg hc
        (fun j hj hle => by
          by_cases hj29 : j = 29
          · subst hj29
            exact hT29
          · exact hTpre j (by omega) hle) hIall
    · have hc0 : isChainGate 45 g₀ = false := by
        cases h : isChainGate 45 g₀ <;> simp_all
      have ha := (List.all_eq_true.mp hauto) g₀ hg
      exact gateAutoOK_deltaOK ha hc0 (hv g₀ hg)
  exact g59_G_of_candidate o g 5 45 c63 hpin hdelta

theorem G5_of_exact_kernel (o : Output) (g : W40)
    (hF : ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) &&
      AProduct o g) = true) :
    G o g (5 : Fin 10) = true := by
  have hF' := hF
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF'
  rcases hF' with ⟨⟨hA, hD⟩, hPnot⟩
  have hP : AProduct o g = true := by
    cases h : AProduct o g <;> simp_all
  let v := evalCircuit o g
  have hTall : (Tval v 30 && Tval v 31 && Tval v 32 && Tval v 33) =
      AProduct o g := by
    simp [v, AProduct, g59_Tval_eq_AAct o g 30 (by decide),
      g59_Tval_eq_AAct o g 31 (by decide),
      g59_Tval_eq_AAct o g 32 (by decide),
      g59_Tval_eq_AAct o g 33 (by decide)]
  have hT30_33 : (Tval v 30 && Tval v 31 && Tval v 32 && Tval v 33) = true := by
    rw [hTall]
    exact hP
  have hp4 := hT30_33
  simp only [Bool.and_eq_true] at hp4
  rcases hp4 with ⟨⟨⟨h30, h31⟩, h32⟩, h33⟩
  by_cases h34_44 : (Tval v 34 && Tval v 35 && Tval v 36 && Tval v 37 &&
      Tval v 38 && Tval v 39 && Tval v 40 && Tval v 41 && Tval v 42 &&
        Tval v 43 && Tval v 44) = true
  · have hp11 := h34_44
    simp only [Bool.and_eq_true] at hp11
    rcases hp11 with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h34, h35⟩, h36⟩, h37⟩, h38⟩, h39⟩, h40⟩, h41⟩, h42⟩, h43⟩, h44⟩
    have hTpre : ∀ j, 30 ≤ j → j ≤ 44 → Tval v j = true := by
      intro j hj30 hj44
      by_cases hj33 : j ≤ 33
      · have hcases : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact h30
        · exact h31
        · exact h32
        · exact h33
      · have hcases : j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨
            j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h34
        · exact h35
        · exact h36
        · exact h37
        · exact h38
        · exact h39
        · exact h40
        · exact h41
        · exact h42
        · exact h43
        · exact h44
    exact g59_G5_boundary_branch o g hA hD hTpre
  · have hf : (Tval v 34 && Tval v 35 && Tval v 36 && Tval v 37 &&
        Tval v 38 && Tval v 39 && Tval v 40 && Tval v 41 && Tval v 42 &&
          Tval v 43 && Tval v 44) = false := by
      cases h : (Tval v 34 && Tval v 35 && Tval v 36 && Tval v 37 &&
        Tval v 38 && Tval v 39 && Tval v 40 && Tval v 41 && Tval v 42 &&
          Tval v 43 && Tval v 44) <;> simp_all
    rcases g59_exists_first_34_44 v hf with ⟨K, hK34, hK44, hpre, hTK⟩
    have hTpre : ∀ j, 30 ≤ j → j < K → Tval v j = true := by
      intro j hj30 hjK
      by_cases hj33 : j ≤ 33
      · have hcases : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact h30
        · exact h31
        · exact h32
        · exact h33
      · exact hpre j (by omega) hjK
    have hauto : branchAutoOK K false = true := by
      let j : Fin 11 := ⟨K - 34, by omega⟩
      have hj : 34 + j.val = K := by dsimp [j]; omega
      have h := branchAutoOK_34_44 j
      rwa [hj] at h
    have hpin : branchPinOK K false (atom 5) = true := by
      let j : Fin 11 := ⟨K - 34, by omega⟩
      have hj : 34 + j.val = K := by dsimp [j]; omega
      have h := branchPinOK_34_44 j
      rwa [hj] at h
    exact g59_G_of_chain_branch o g 5 K (by omega) hK44 hA hD hTpre hTK hauto hpin

theorem G5_forward_of_G (o : Output) (g : W40)
    (hG : G o g (5 : Fin 10) = true) :
    ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) && AProduct o g) = true := by
  rcases g59_open_of_G5 o g hG with ⟨hA, hD⟩
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 5)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 5)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hsLo : ∀ i : Fin 64, diffVal v v' (wire .S1_lo i) = false :=
    fun i => g59_state_lo_diff_zero_of_G o g 5 hG i
  have hsHi : ∀ i : Fin 64, diffVal v v' (wire .S1_hi i) = false :=
    fun i => g59_state_hi_diff_zero_of_G o g 5 hG i
  have hca29 : diffVal v v' (wire .S1_ca 29) = true :=
    g5_basic_diff o g (ids := g5SupS1Ca29) (w := wire .S1_ca 29) (b := true) (by decide)
  have his30 : diffVal v v' (wire .S1_is 30) = true :=
    g5_basic_diff o g (ids := g5SupS1Is30) (w := wire .S1_is 30) (b := true) (by decide)
  have his31 : diffVal v v' (wire .S1_is 31) = true :=
    g5_basic_diff o g (ids := g5SupS1Is31) (w := wire .S1_is 31) (b := true) (by decide)
  have his35 : diffVal v v' (wire .S1_is 35) = true :=
    g5_basic_diff o g (ids := g5SupS1Is35) (w := wire .S1_is 35) (b := true) (by decide)
  have hcb46 : diffVal v v' (wire .S1_cb 46) = true :=
    g5_basic_diff o g (ids := g5SupS1Cb46) (w := wire .S1_cb 46) (b := true) (by decide)
  have hT29 : Tval v 29 = true := by
    rw [g59_T29_eq_aBit v g hv hp]
    exact hA
  have hI29 : Ival v 29 = true := by
    rw [g59_I29_eq v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)]
    change (Tval v 29 ^^ (dLinBit g ^^ o.1.getLsbD 47)) = true
    rw [hT29, hD]
    simp
  have hI30 : Ival v 30 = true := by
    have htx := T_xor_to_Tval v hv 29 (by omega) (by omega)
    have h := g59_lockstep_at hv (k := 29) (by omega) (by omega) htx hT29 hI29
    simpa using h
  have hcb47 : diffVal v v' (wire .S1_cb 47) = true := by
    have hmem := cbGate_mem 29 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval] at hw hw'
    have hd := g59_diff_maj_first_two hw hw' hcb46 his30
      (hsLo ⟨47, by decide⟩)
    have hd' : diffVal v v' (wire .S1_cb 47) =
        (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) := by
      simpa using hd
    rw [hd']
    have hBD := baseline_D v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)
    rw [show (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) =
        (true ^^ (v (wire .S1_cb 46) ^^ v (wire .S1_is 30))) by rw [Bool.xor_assoc],
      hBD, hD]
    simp
  have hres := g59_forward_chain hv hv' hsLo hsHi hT29 hI30 hca29 his31 hcb47
  rcases hres with ⟨his35eq, _, _⟩
  have hQ : g59Q v 4 = true := by
    rw [← his35eq]
    exact his35
  have hProd : AProduct o g = true := by
    rw [← g59Q_eq_AProduct o g]
    exact hQ
  rw [hA, hProd]
  rw [hD]
  simp

theorem G9_forward_of_G (o : Output) (g : W40)
    (hG : G o g (9 : Fin 10) = true) :
    ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) && !(AProduct o g)) = true := by
  rcases g59_open_of_G9 o g hG with ⟨hA, hD⟩
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 9)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 9)
  have hsLo : ∀ i : Fin 64, diffVal v v' (wire .S1_lo i) = false :=
    fun i => g59_state_lo_diff_zero_of_G o g 9 hG i
  have hsHi : ∀ i : Fin 64, diffVal v v' (wire .S1_hi i) = false :=
    fun i => g59_state_hi_diff_zero_of_G o g 9 hG i
  have hca29 : diffVal v v' (wire .S1_ca 29) = true :=
    g9_basic_diff o g (ids := g9SupS1Ca29) (w := wire .S1_ca 29) (b := true) (by decide)
  have his30 : diffVal v v' (wire .S1_is 30) = true :=
    g9_basic_diff o g (ids := g9SupS1Is30) (w := wire .S1_is 30) (b := true) (by decide)
  have his31 : diffVal v v' (wire .S1_is 31) = true :=
    g9_basic_diff o g (ids := g9SupS1Is31) (w := wire .S1_is 31) (b := true) (by decide)
  have his35 : diffVal v v' (wire .S1_is 35) = false :=
    g9_basic_diff o g (ids := g9SupS1Is35) (w := wire .S1_is 35) (b := false) (by decide)
  have hcb46 : diffVal v v' (wire .S1_cb 46) = true :=
    g9_basic_diff o g (ids := g9SupS1Cb46) (w := wire .S1_cb 46) (b := true) (by decide)
  have hT29 : Tval v 29 = true := by
    have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
      pin_values_of_pinMatch o g
    rw [g59_T29_eq_aBit v g hv hp]
    exact hA
  have hI29 : Ival v 29 = true := by
    have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
      pin_values_of_pinMatch o g
    rw [g59_I29_eq v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)]
    change (Tval v 29 ^^ (dLinBit g ^^ o.1.getLsbD 47)) = true
    rw [hT29, hD]
    simp
  have hI30 : Ival v 30 = true := by
    have htx := T_xor_to_Tval v hv 29 (by omega) (by omega)
    have h := g59_lockstep_at hv (k := 29) (by omega) (by omega) htx hT29 hI29
    simpa using h
  have hcb47 : diffVal v v' (wire .S1_cb 47) = true := by
    have hmem := cbGate_mem 29 (by omega) (by omega)
    have hw := hv _ hmem
    have hw' := hv' _ hmem
    simp only [GateOp.eval] at hw hw'
    have hd := g59_diff_maj_first_two hw hw' hcb46 his30
      (hsLo ⟨47, by decide⟩)
    have hd' : diffVal v v' (wire .S1_cb 47) =
        (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) := by
      simpa using hd
    rw [hd']
    have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
      pin_values_of_pinMatch o g
    have hBD := baseline_D v g o hv hp (by simpa [v] using g59_eval_out1_bit o g ⟨47, by decide⟩)
    rw [show (true ^^ v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) =
        (true ^^ (v (wire .S1_cb 46) ^^ v (wire .S1_is 30))) by rw [Bool.xor_assoc],
      hBD, hD]
    simp
  have hres := g59_forward_chain hv hv' hsLo hsHi hT29 hI30 hca29 his31 hcb47
  rcases hres with ⟨his35eq, _, _⟩
  have hQ : g59Q v 4 = false := by
    rw [← his35eq]
    exact his35
  have hProd : AProduct o g = false := by
    rw [← g59Q_eq_AProduct o g]
    exact hQ
  rw [hA, hProd]
  rw [hD]
  simp

theorem G5_exact_kernel (o : Output) (g : W40) :
    G o g (5 : Fin 10) =
      ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) && AProduct o g) := by
  cases hG : G o g (5 : Fin 10) <;>
    cases hR : ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) && AProduct o g)
  · rfl
  · exfalso
    have h := G5_of_exact_kernel o g hR
    rw [hG] at h
    exact Bool.noConfusion h
  · exfalso
    have h := G5_forward_of_G o g hG
    rw [hR] at h
    exact Bool.noConfusion h
  · rfl

theorem G9_exact_kernel (o : Output) (g : W40) :
    G o g (9 : Fin 10) =
      ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) && !(AProduct o g)) := by
  cases hG : G o g (9 : Fin 10) <;>
    cases hR : ((aBit g && !(dLinBit g ^^ o.1.getLsbD 47)) && !(AProduct o g))
  · rfl
  · exfalso
    have h := G9_of_exact_kernel o g hR
    rw [hG] at h
    exact Bool.noConfusion h
  · exfalso
    have h := G9_forward_of_G o g hG
    rw [hR] at h
    exact Bool.noConfusion h
  · rfl

theorem G59_law_kernel (o : Output) (g : W40) :
    (G o g (5 : Fin 10) ^^ G o g (9 : Fin 10)) =
      ((typeOf o g).A && !((typeOf o g).D)) := by
  rw [G5_exact_kernel, G9_exact_kernel]
  cases hP : AProduct o g <;> cases hA : aBit g <;>
    cases hD0 : dLinBit g <;> cases hD1 : o.1.getLsbD 47 <;>
    simp_all [typeOf]

end XSinV.Opt.KActivityKernel
