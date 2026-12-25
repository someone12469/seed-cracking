import XSinV.Opt.KActivityKernel.G1BranchSem
import XSinV.Opt.KActivityKernel.G1RevData
import XSinV.Opt.KActivityKernel.G1TlinData
import XSinV.Opt.KActivityKernel.G6ExactKernel

/-!
# Auxiliary structural facts for the atom-1 kernel proof

Gate and pin membership facts, the `q`-bit wire forms, and the local ripple
step used in the branch analysis.  All membership facts are kernel `decide`
checks over the frozen circuit table.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g1_pin16_mem :
    (⟨⟨16, by decide⟩, wire .S2_hi 41⟩ : GuessPin) ∈ guessPins := by decide
theorem g1_pin23_mem :
    (⟨⟨23, by decide⟩, wire .S1_ca 14⟩ : GuessPin) ∈ guessPins := by decide
theorem g1_pin24_mem :
    (⟨⟨24, by decide⟩, wire .S1_ca 12⟩ : GuessPin) ∈ guessPins := by decide
theorem g1_pin31_mem :
    (⟨⟨31, by decide⟩, wire .S1_is 14⟩ : GuessPin) ∈ guessPins := by decide

theorem g1_gate_is13_mem :
    (⟨wire .S1_is 13, .xor [wire .S2_hi 41, wire .S1_ca 12]⟩ : Gate) ∈
      CutsetCircuit := by decide
theorem g1_gate_is15_mem :
    (⟨wire .S1_is 15, .xor [wire .S2_hi 43, wire .S1_ca 14]⟩ : Gate) ∈
      CutsetCircuit := by decide
theorem g1_gate_cb30_mem :
    (⟨wire .S1_cb 30,
      .maj (wire .S1_cb 29) (wire .S1_is 13) (wire .S1_lo 30)⟩ : Gate) ∈
        CutsetCircuit := by decide
theorem g1_gate_cb31_mem :
    (⟨wire .S1_cb 31,
      .maj (wire .S1_cb 30) (wire .S1_is 14) (wire .S1_lo 31)⟩ : Gate) ∈
        CutsetCircuit := by decide
theorem g1_gate_cb32_mem :
    (⟨wire .S1_cb 32,
      .maj (wire .S1_cb 31) (wire .S1_is 15) (wire .S1_lo 32)⟩ : Gate) ∈
        CutsetCircuit := by decide
theorem g1_gate_ca15_mem :
    (⟨wire .S1_ca 15,
      .maj (wire .S1_ca 14) (wire .S1_hi 15) (wire .S1_lo 15)⟩ : Gate) ∈
        CutsetCircuit := by decide

theorem g1_ca_step_14 :
    (⟨wire .S1_ca 15,
      .maj (wire .S1_ca 14) (wire .S1_hi 15)
        (wire .S1_lo 15)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_14 :
    (⟨wire .S1_cb 32,
      .maj (wire .S1_cb 31) (wire .S1_is 15)
        (wire .S1_lo 32)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_15 :
    (⟨wire .S1_ca 16,
      .maj (wire .S1_ca 15) (wire .S1_hi 16)
        (wire .S1_lo 16)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_15 :
    (⟨wire .S1_cb 33,
      .maj (wire .S1_cb 32) (wire .S1_is 16)
        (wire .S1_lo 33)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_16 :
    (⟨wire .S1_ca 17,
      .maj (wire .S1_ca 16) (wire .S1_hi 17)
        (wire .S1_lo 17)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_16 :
    (⟨wire .S1_cb 34,
      .maj (wire .S1_cb 33) (wire .S1_is 17)
        (wire .S1_lo 34)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_17 :
    (⟨wire .S1_ca 18,
      .maj (wire .S1_ca 17) (wire .S1_hi 18)
        (wire .S1_lo 18)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_17 :
    (⟨wire .S1_cb 35,
      .maj (wire .S1_cb 34) (wire .S1_is 18)
        (wire .S1_lo 35)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_18 :
    (⟨wire .S1_ca 19,
      .maj (wire .S1_ca 18) (wire .S1_hi 19)
        (wire .S1_lo 19)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_18 :
    (⟨wire .S1_cb 36,
      .maj (wire .S1_cb 35) (wire .S1_is 19)
        (wire .S1_lo 36)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_19 :
    (⟨wire .S1_ca 20,
      .maj (wire .S1_ca 19) (wire .S1_hi 20)
        (wire .S1_lo 20)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_19 :
    (⟨wire .S1_cb 37,
      .maj (wire .S1_cb 36) (wire .S1_is 20)
        (wire .S1_lo 37)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_20 :
    (⟨wire .S1_ca 21,
      .maj (wire .S1_ca 20) (wire .S1_hi 21)
        (wire .S1_lo 21)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_20 :
    (⟨wire .S1_cb 38,
      .maj (wire .S1_cb 37) (wire .S1_is 21)
        (wire .S1_lo 38)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_21 :
    (⟨wire .S1_ca 22,
      .maj (wire .S1_ca 21) (wire .S1_hi 22)
        (wire .S1_lo 22)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_21 :
    (⟨wire .S1_cb 39,
      .maj (wire .S1_cb 38) (wire .S1_is 22)
        (wire .S1_lo 39)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_22 :
    (⟨wire .S1_ca 23,
      .maj (wire .S1_ca 22) (wire .S1_hi 23)
        (wire .S1_lo 23)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_22 :
    (⟨wire .S1_cb 40,
      .maj (wire .S1_cb 39) (wire .S1_is 23)
        (wire .S1_lo 40)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_23 :
    (⟨wire .S1_ca 24,
      .maj (wire .S1_ca 23) (wire .S1_hi 24)
        (wire .S1_lo 24)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_23 :
    (⟨wire .S1_cb 41,
      .maj (wire .S1_cb 40) (wire .S1_is 24)
        (wire .S1_lo 41)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_24 :
    (⟨wire .S1_ca 25,
      .maj (wire .S1_ca 24) (wire .S1_hi 25)
        (wire .S1_lo 25)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_24 :
    (⟨wire .S1_cb 42,
      .maj (wire .S1_cb 41) (wire .S1_is 25)
        (wire .S1_lo 42)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_25 :
    (⟨wire .S1_ca 26,
      .maj (wire .S1_ca 25) (wire .S1_hi 26)
        (wire .S1_lo 26)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_25 :
    (⟨wire .S1_cb 43,
      .maj (wire .S1_cb 42) (wire .S1_is 26)
        (wire .S1_lo 43)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_26 :
    (⟨wire .S1_ca 27,
      .maj (wire .S1_ca 26) (wire .S1_hi 27)
        (wire .S1_lo 27)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_26 :
    (⟨wire .S1_cb 44,
      .maj (wire .S1_cb 43) (wire .S1_is 27)
        (wire .S1_lo 44)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_27 :
    (⟨wire .S1_ca 28,
      .maj (wire .S1_ca 27) (wire .S1_hi 28)
        (wire .S1_lo 28)⟩ : Gate) ∈ CutsetCircuit := by decide
theorem g1_cb_step_27 :
    (⟨wire .S1_cb 45,
      .maj (wire .S1_cb 44) (wire .S1_is 28)
        (wire .S1_lo 45)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem g1_ca_step_mem (k : Nat) (hk14 : 14 ≤ k) (hk27 : k < 28) :
    (⟨wire .S1_ca ⟨k + 1, by omega⟩,
      .maj (wire .S1_ca ⟨k, by omega⟩) (wire .S1_hi ⟨k + 1, by omega⟩)
        (wire .S1_lo ⟨k + 1, by omega⟩)⟩ : Gate) ∈ CutsetCircuit := by
  have hk : k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_ca_step_14
  · exact g1_ca_step_15
  · exact g1_ca_step_16
  · exact g1_ca_step_17
  · exact g1_ca_step_18
  · exact g1_ca_step_19
  · exact g1_ca_step_20
  · exact g1_ca_step_21
  · exact g1_ca_step_22
  · exact g1_ca_step_23
  · exact g1_ca_step_24
  · exact g1_ca_step_25
  · exact g1_ca_step_26
  · exact g1_ca_step_27

theorem g1_cb_step_mem (k : Nat) (hk14 : 14 ≤ k) (hk27 : k < 28) :
    (⟨wire .S1_cb ⟨k + 18, by omega⟩,
      .maj (wire .S1_cb ⟨k + 17, by omega⟩) (wire .S1_is ⟨k + 1, by omega⟩)
        (wire .S1_lo ⟨k + 18, by omega⟩)⟩ : Gate) ∈ CutsetCircuit := by
  have hk : k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_cb_step_14
  · exact g1_cb_step_15
  · exact g1_cb_step_16
  · exact g1_cb_step_17
  · exact g1_cb_step_18
  · exact g1_cb_step_19
  · exact g1_cb_step_20
  · exact g1_cb_step_21
  · exact g1_cb_step_22
  · exact g1_cb_step_23
  · exact g1_cb_step_24
  · exact g1_cb_step_25
  · exact g1_cb_step_26
  · exact g1_cb_step_27

/-! ## The pin-bit linear forms -/

theorem g1_q1_wire (o : Output) (g : W40) :
    q1Bit g = (evalCircuit o g (wire .S1_ca 14) ^^
      evalCircuit o g (wire .S1_is 14)) := by
  have h23 := pin_values_of_pinMatch o g
    ⟨⟨23, by decide⟩, wire .S1_ca 14⟩ g1_pin23_mem
  have h31 := pin_values_of_pinMatch o g
    ⟨⟨31, by decide⟩, wire .S1_is 14⟩ g1_pin31_mem
  simp [q1Bit, bitParity, h23, h31]

theorem g1_q0_wire (o : Output) (g : W40) :
    q0Bit g = evalCircuit o g (wire .S2_hi 41) := by
  have h16 := pin_values_of_pinMatch o g
    ⟨⟨16, by decide⟩, wire .S2_hi 41⟩ g1_pin16_mem
  simp [q0Bit, bitParity, h16]

theorem g1_q2_wire (o : Output) (g : W40) :
    q2Bit g = (evalCircuit o g (wire .S1_ca 12) ^^
      evalCircuit o g (wire .S1_is 14)) := by
  have h24 := pin_values_of_pinMatch o g
    ⟨⟨24, by decide⟩, wire .S1_ca 12⟩ g1_pin24_mem
  have h31 := pin_values_of_pinMatch o g
    ⟨⟨31, by decide⟩, wire .S1_is 14⟩ g1_pin31_mem
  simp [q2Bit, bitParity, h24, h31]

/-! ## The local ripple step (Lemma 2) -/

theorem g1_ripple_bool (a b c lo hi lo18 : Bool)
    (hI : (a ^^ b) = true) (hT : (a ^^ c) = true)
    (hlin : (a ^^ c ^^ lo ^^ hi) = false) :
    (maj3 a hi lo ^^ maj3 b c lo18) = true := by
  cases a <;> cases b <;> cases c <;> cases lo <;> cases hi <;> cases lo18 <;>
    simp_all [maj3]

theorem g1_ripple_step (v : Valuation)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (k : Nat) (hk14 : 14 ≤ k) (hk27 : k < 28)
    (hI : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_cb ⟨k + 17, by omega⟩)) = true)
    (hT : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_is ⟨k + 1, by omega⟩)) = true)
    (hlin : wireParity v
      (bitOfWire (wire .S1_ca ⟨k, by omega⟩) ^^^
        bitOfWire (wire .S1_is ⟨k + 1, by omega⟩) ^^^
        bitOfWire (wire .S1_lo ⟨k + 1, by omega⟩) ^^^
        bitOfWire (wire .S1_hi ⟨k + 1, by omega⟩)) = false) :
    (v (wire .S1_ca ⟨k + 1, by omega⟩) ^^
      v (wire .S1_cb ⟨k + 18, by omega⟩)) = true := by
  have hca := hv _ (g1_ca_step_mem k hk14 hk27)
  have hcb := hv _ (g1_cb_step_mem k hk14 hk27)
  simp only [GateOp.eval] at hca hcb
  have hlin' : (v (wire .S1_ca ⟨k, by omega⟩) ^^
      v (wire .S1_is ⟨k + 1, by omega⟩) ^^
      v (wire .S1_lo ⟨k + 1, by omega⟩) ^^
      v (wire .S1_hi ⟨k + 1, by omega⟩)) = false := by
    simpa [wireParity_xor, wireParity_bitOfWire] using hlin
  rw [hca, hcb]
  exact g1_ripple_bool _ _ _ _ _ _ hI hT hlin'

theorem g1_bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem g1_bool_eq_of_xor_true {a b : Bool} (h : (a ^^ b) = true) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem g1_deriv_110 (v v' : Valuation) {w a b c : Wire}
    (hw : v w = maj3 (v a) (v b) (v c))
    (hw' : v' w = maj3 (v' a) (v' b) (v' c))
    (ha : diffVal v v' a = true) (hb : diffVal v v' b = true)
    (hc : diffVal v v' c = false) :
    diffVal v v' w = (v a ^^ v b ^^ true) := by
  have ha' := val'_eq_xor ha
  have hb' := val'_eq_xor hb
  have hc' := val'_eq_xor hc
  unfold diffVal
  rw [hw, hw', ha', hb', hc']
  rw [maj3_deriv_affine (v a) (v b) (v c) true true false]
  simp [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem g1_deriv_100 (v v' : Valuation) {w a b c : Wire}
    (hw : v w = maj3 (v a) (v b) (v c))
    (hw' : v' w = maj3 (v' a) (v' b) (v' c))
    (ha : diffVal v v' a = true) (hb : diffVal v v' b = false)
    (hc : diffVal v v' c = false) :
    diffVal v v' w = (v b ^^ v c) := by
  have ha' := val'_eq_xor ha
  have hb' := val'_eq_xor hb
  have hc' := val'_eq_xor hc
  unfold diffVal
  rw [hw, hw', ha', hb', hc']
  rw [maj3_deriv_affine (v a) (v b) (v c) true false false]
  simp [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

end XSinV.Opt.KActivityKernel
