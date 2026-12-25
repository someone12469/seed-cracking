import XSinV.Opt.KActivityKernel.G2G7BranchSem

/-!
# S2 carry-chain locked-pair propagation for indices 14..22

If `ca_k ^^ cb_{k+17} = 1` and `ca_k ^^ is_{k+1} = 1`, the two S2
majority gates at index k keep both carry values and the invariant.  This
is the local lockstep lemma used by the C2 branch coverage argument.
-/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem lockstep_core {ca cb is hi lo lo18 caNext cbNext : Bool}
    (hI : (ca ^^ cb) = true) (hT : (ca ^^ is) = true)
    (hhi : hi = (lo ^^ ca ^^ is))
    (hcaNext : caNext = maj3 ca hi lo)
    (hcbNext : cbNext = maj3 cb is lo18) :
    (caNext ^^ cbNext) = true := by
  cases ca <;> cases cb <;> cases is <;> cases lo <;> cases lo18 <;>
    simp_all [maj3, hhi, hcaNext, hcbNext]

theorem xor4_eq_of_false {a b c d : Bool}
    (h : (((a ^^ b) ^^ c) ^^ d) = false) : d = ((a ^^ b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem s2Lockstep14 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 14) ^^ v (wire .S2_cb 31)) = true)
    (hT : (v (wire .S2_ca 14) ^^ v (wire .S2_is 15)) = true) :
    (v (wire .S2_ca 15) ^^ v (wire .S2_cb 32)) = true := by
  have hcaMem : (⟨wire .S2_ca 15, .maj (wire .S2_ca 14) (wire .S2_hi 15) (wire .S2_lo 15)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 32, .maj (wire .S2_cb 31) (wire .S2_is 15) (wire .S2_lo 32)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 15) = maj3 (v (wire .S2_ca 14)) (v (wire .S2_hi 15)) (v (wire .S2_lo 15)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 32) = maj3 (v (wire .S2_cb 31)) (v (wire .S2_is 15)) (v (wire .S2_lo 32)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 19]
      (bitOfWire (wire .S2_lo 15) ^^^ bitOfWire (wire .S2_ca 14) ^^^ bitOfWire (wire .S2_is 15) ^^^ bitOfWire (wire .S2_hi 15)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 19] (bitOfWire (wire .S2_lo 15) ^^^ bitOfWire (wire .S2_ca 14) ^^^ bitOfWire (wire .S2_is 15) ^^^ bitOfWire (wire .S2_hi 15)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 15) = (v (wire .S2_lo 15) ^^ v (wire .S2_ca 14) ^^ v (wire .S2_is 15)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep15 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 15) ^^ v (wire .S2_cb 32)) = true)
    (hT : (v (wire .S2_ca 15) ^^ v (wire .S2_is 16)) = true) :
    (v (wire .S2_ca 16) ^^ v (wire .S2_cb 33)) = true := by
  have hcaMem : (⟨wire .S2_ca 16, .maj (wire .S2_ca 15) (wire .S2_hi 16) (wire .S2_lo 16)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 33, .maj (wire .S2_cb 32) (wire .S2_is 16) (wire .S2_lo 33)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 16) = maj3 (v (wire .S2_ca 15)) (v (wire .S2_hi 16)) (v (wire .S2_lo 16)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 33) = maj3 (v (wire .S2_cb 32)) (v (wire .S2_is 16)) (v (wire .S2_lo 33)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 66]
      (bitOfWire (wire .S2_lo 16) ^^^ bitOfWire (wire .S2_ca 15) ^^^ bitOfWire (wire .S2_is 16) ^^^ bitOfWire (wire .S2_hi 16)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 66] (bitOfWire (wire .S2_lo 16) ^^^ bitOfWire (wire .S2_ca 15) ^^^ bitOfWire (wire .S2_is 16) ^^^ bitOfWire (wire .S2_hi 16)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 16) = (v (wire .S2_lo 16) ^^ v (wire .S2_ca 15) ^^ v (wire .S2_is 16)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep16 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 16) ^^ v (wire .S2_cb 33)) = true)
    (hT : (v (wire .S2_ca 16) ^^ v (wire .S2_is 17)) = true) :
    (v (wire .S2_ca 17) ^^ v (wire .S2_cb 34)) = true := by
  have hcaMem : (⟨wire .S2_ca 17, .maj (wire .S2_ca 16) (wire .S2_hi 17) (wire .S2_lo 17)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 34, .maj (wire .S2_cb 33) (wire .S2_is 17) (wire .S2_lo 34)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 17) = maj3 (v (wire .S2_ca 16)) (v (wire .S2_hi 17)) (v (wire .S2_lo 17)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 34) = maj3 (v (wire .S2_cb 33)) (v (wire .S2_is 17)) (v (wire .S2_lo 34)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 137]
      (bitOfWire (wire .S2_lo 17) ^^^ bitOfWire (wire .S2_ca 16) ^^^ bitOfWire (wire .S2_is 17) ^^^ bitOfWire (wire .S2_hi 17)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 137] (bitOfWire (wire .S2_lo 17) ^^^ bitOfWire (wire .S2_ca 16) ^^^ bitOfWire (wire .S2_is 17) ^^^ bitOfWire (wire .S2_hi 17)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 17) = (v (wire .S2_lo 17) ^^ v (wire .S2_ca 16) ^^ v (wire .S2_is 17)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep17 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 17) ^^ v (wire .S2_cb 34)) = true)
    (hT : (v (wire .S2_ca 17) ^^ v (wire .S2_is 18)) = true) :
    (v (wire .S2_ca 18) ^^ v (wire .S2_cb 35)) = true := by
  have hcaMem : (⟨wire .S2_ca 18, .maj (wire .S2_ca 17) (wire .S2_hi 18) (wire .S2_lo 18)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 35, .maj (wire .S2_cb 34) (wire .S2_is 18) (wire .S2_lo 35)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 18) = maj3 (v (wire .S2_ca 17)) (v (wire .S2_hi 18)) (v (wire .S2_lo 18)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 35) = maj3 (v (wire .S2_cb 34)) (v (wire .S2_is 18)) (v (wire .S2_lo 35)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 143]
      (bitOfWire (wire .S2_lo 18) ^^^ bitOfWire (wire .S2_ca 17) ^^^ bitOfWire (wire .S2_is 18) ^^^ bitOfWire (wire .S2_hi 18)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 143] (bitOfWire (wire .S2_lo 18) ^^^ bitOfWire (wire .S2_ca 17) ^^^ bitOfWire (wire .S2_is 18) ^^^ bitOfWire (wire .S2_hi 18)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 18) = (v (wire .S2_lo 18) ^^ v (wire .S2_ca 17) ^^ v (wire .S2_is 18)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep18 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 18) ^^ v (wire .S2_cb 35)) = true)
    (hT : (v (wire .S2_ca 18) ^^ v (wire .S2_is 19)) = true) :
    (v (wire .S2_ca 19) ^^ v (wire .S2_cb 36)) = true := by
  have hcaMem : (⟨wire .S2_ca 19, .maj (wire .S2_ca 18) (wire .S2_hi 19) (wire .S2_lo 19)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 36, .maj (wire .S2_cb 35) (wire .S2_is 19) (wire .S2_lo 36)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 19) = maj3 (v (wire .S2_ca 18)) (v (wire .S2_hi 19)) (v (wire .S2_lo 19)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 36) = maj3 (v (wire .S2_cb 35)) (v (wire .S2_is 19)) (v (wire .S2_lo 36)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 191]
      (bitOfWire (wire .S2_lo 19) ^^^ bitOfWire (wire .S2_ca 18) ^^^ bitOfWire (wire .S2_is 19) ^^^ bitOfWire (wire .S2_hi 19)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 191] (bitOfWire (wire .S2_lo 19) ^^^ bitOfWire (wire .S2_ca 18) ^^^ bitOfWire (wire .S2_is 19) ^^^ bitOfWire (wire .S2_hi 19)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 19) = (v (wire .S2_lo 19) ^^ v (wire .S2_ca 18) ^^ v (wire .S2_is 19)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep19 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 19) ^^ v (wire .S2_cb 36)) = true)
    (hT : (v (wire .S2_ca 19) ^^ v (wire .S2_is 20)) = true) :
    (v (wire .S2_ca 20) ^^ v (wire .S2_cb 37)) = true := by
  have hcaMem : (⟨wire .S2_ca 20, .maj (wire .S2_ca 19) (wire .S2_hi 20) (wire .S2_lo 20)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 37, .maj (wire .S2_cb 36) (wire .S2_is 20) (wire .S2_lo 37)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 20) = maj3 (v (wire .S2_ca 19)) (v (wire .S2_hi 20)) (v (wire .S2_lo 20)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 37) = maj3 (v (wire .S2_cb 36)) (v (wire .S2_is 20)) (v (wire .S2_lo 37)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 236]
      (bitOfWire (wire .S2_lo 20) ^^^ bitOfWire (wire .S2_ca 19) ^^^ bitOfWire (wire .S2_is 20) ^^^ bitOfWire (wire .S2_hi 20)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 236] (bitOfWire (wire .S2_lo 20) ^^^ bitOfWire (wire .S2_ca 19) ^^^ bitOfWire (wire .S2_is 20) ^^^ bitOfWire (wire .S2_hi 20)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 20) = (v (wire .S2_lo 20) ^^ v (wire .S2_ca 19) ^^ v (wire .S2_is 20)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep20 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 20) ^^ v (wire .S2_cb 37)) = true)
    (hT : (v (wire .S2_ca 20) ^^ v (wire .S2_is 21)) = true) :
    (v (wire .S2_ca 21) ^^ v (wire .S2_cb 38)) = true := by
  have hcaMem : (⟨wire .S2_ca 21, .maj (wire .S2_ca 20) (wire .S2_hi 21) (wire .S2_lo 21)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 38, .maj (wire .S2_cb 37) (wire .S2_is 21) (wire .S2_lo 38)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 21) = maj3 (v (wire .S2_ca 20)) (v (wire .S2_hi 21)) (v (wire .S2_lo 21)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 38) = maj3 (v (wire .S2_cb 37)) (v (wire .S2_is 21)) (v (wire .S2_lo 38)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 272]
      (bitOfWire (wire .S2_lo 21) ^^^ bitOfWire (wire .S2_ca 20) ^^^ bitOfWire (wire .S2_is 21) ^^^ bitOfWire (wire .S2_hi 21)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 272] (bitOfWire (wire .S2_lo 21) ^^^ bitOfWire (wire .S2_ca 20) ^^^ bitOfWire (wire .S2_is 21) ^^^ bitOfWire (wire .S2_hi 21)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 21) = (v (wire .S2_lo 21) ^^ v (wire .S2_ca 20) ^^ v (wire .S2_is 21)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep21 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 21) ^^ v (wire .S2_cb 38)) = true)
    (hT : (v (wire .S2_ca 21) ^^ v (wire .S2_is 22)) = true) :
    (v (wire .S2_ca 22) ^^ v (wire .S2_cb 39)) = true := by
  have hcaMem : (⟨wire .S2_ca 22, .maj (wire .S2_ca 21) (wire .S2_hi 22) (wire .S2_lo 22)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 39, .maj (wire .S2_cb 38) (wire .S2_is 22) (wire .S2_lo 39)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 22) = maj3 (v (wire .S2_ca 21)) (v (wire .S2_hi 22)) (v (wire .S2_lo 22)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 39) = maj3 (v (wire .S2_cb 38)) (v (wire .S2_is 22)) (v (wire .S2_lo 39)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 352, .gate 353]
      (bitOfWire (wire .S2_lo 22) ^^^ bitOfWire (wire .S2_ca 21) ^^^ bitOfWire (wire .S2_is 22) ^^^ bitOfWire (wire .S2_hi 22)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 352, .gate 353] (bitOfWire (wire .S2_lo 22) ^^^ bitOfWire (wire .S2_ca 21) ^^^ bitOfWire (wire .S2_is 22) ^^^ bitOfWire (wire .S2_hi 22)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 22) = (v (wire .S2_lo 22) ^^ v (wire .S2_ca 21) ^^ v (wire .S2_is 22)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

theorem s2Lockstep22 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : (v (wire .S2_ca 22) ^^ v (wire .S2_cb 39)) = true)
    (hT : (v (wire .S2_ca 22) ^^ v (wire .S2_is 23)) = true) :
    (v (wire .S2_ca 23) ^^ v (wire .S2_cb 40)) = true := by
  have hcaMem : (⟨wire .S2_ca 23, .maj (wire .S2_ca 22) (wire .S2_hi 23) (wire .S2_lo 23)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcbMem : (⟨wire .S2_cb 40, .maj (wire .S2_cb 39) (wire .S2_is 23) (wire .S2_lo 40)⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcaEq : v (wire .S2_ca 23) = maj3 (v (wire .S2_ca 22)) (v (wire .S2_hi 23)) (v (wire .S2_lo 23)) := by
    have h := hv _ hcaMem
    simpa [GateOp.eval] using h
  have hcbEq : v (wire .S2_cb 40) = maj3 (v (wire .S2_cb 39)) (v (wire .S2_is 23)) (v (wire .S2_lo 40)) := by
    have h := hv _ hcbMem
    simpa [GateOp.eval] using h
  have hlinOK : refsOK CutsetCircuit [] [.gate 384]
      (bitOfWire (wire .S2_lo 23) ^^^ bitOfWire (wire .S2_ca 22) ^^^ bitOfWire (wire .S2_is 23) ^^^ bitOfWire (wire .S2_hi 23)) false = true := by decide
  have hlin := refsOK_sound v CutsetCircuit []
      (fun i gg rr hg hr => wireParity_linearRow_of_sat (hv gg (List.mem_of_getElem? hg)) hr)
      (by intro j hj; simp at hj)
      [.gate 384] (bitOfWire (wire .S2_lo 23) ^^^ bitOfWire (wire .S2_ca 22) ^^^ bitOfWire (wire .S2_is 23) ^^^ bitOfWire (wire .S2_hi 23)) false hlinOK
  rw [wireParity_xor, wireParity_xor, wireParity_xor, wireParity_bitOfWire,
    wireParity_bitOfWire, wireParity_bitOfWire, wireParity_bitOfWire] at hlin
  have hhi : v (wire .S2_hi 23) = (v (wire .S2_lo 23) ^^ v (wire .S2_ca 22) ^^ v (wire .S2_is 23)) := by
    exact xor4_eq_of_false hlin
  exact lockstep_core hI hT hhi hcaEq hcbEq

end XSinV.Opt.KActivityKernel.G2G7
