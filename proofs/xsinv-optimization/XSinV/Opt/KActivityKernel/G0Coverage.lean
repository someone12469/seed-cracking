import XSinV.Opt.KActivityKernel.G0BranchSound
import XSinV.Opt.KActivityKernel.G0Frontier
import XSinV.Opt.KActivityKernel.G0BranchOK

/-!
# Atom-0 carry-ripple coverage

The locked-pair step of the carry chain, the concrete branch validator
instances with their first-zero branch application lemmas, and the finite
coverage theorem `g0_q3_one : q3 = 1 -> G0`.  Everything is kernel-checked;
the only large finite checks are the `decide` theorems `g0BranchK.._ok`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

/-- `q3 = 1` is the index-32 locked-pair invariant `I32` of the S2 carry chain. -/
theorem g0_q3I (o : Output) (g : W40) (hq : q3Bit g = true) :
    g0I (evalCircuit o g) 32 = true := by
  have hp := pin_values_of_pinMatch o g
  have hpin33 : (⟨⟨33, by decide⟩, wire .S2_ca ⟨32, by decide⟩⟩ : GuessPin) ∈ guessPins := by decide
  have hpin37 : (⟨⟨37, by decide⟩, wire .S2_cb ⟨49, by decide⟩⟩ : GuessPin) ∈ guessPins := by decide
  have h33 : evalCircuit o g (wire .S2_ca ⟨32, by decide⟩) = g.getLsbD 33 := by
    simpa using hp _ hpin33
  have h37 : evalCircuit o g (wire .S2_cb ⟨49, by decide⟩) = g.getLsbD 37 := by
    simpa using hp _ hpin37
  have hq' : (g.getLsbD 33 ^^ g.getLsbD 37) = true := by
    simpa [q3Bit, bitParity] using hq
  have h33' : evalCircuit o g (g0W .S2_ca 32) = g.getLsbD 33 := by
    simpa [g0W] using h33
  have h37' : evalCircuit o g (g0W .S2_cb 49) = g.getLsbD 37 := by
    simpa [g0W] using h37
  unfold g0I
  rw [h33', h37']
  exact hq'

/-- Closed Boolean locked-pair step: matching the two carry inputs and the carry-advance XOR identity forces the two successor majorities to agree. -/
theorem g0_lockstep_bool (c l h cb is lo2 : Bool)
    (hI : (c ^^ cb) = true) (hT : (c ^^ is) = true)
    (hx : h = (l ^^ c ^^ is)) :
    (maj3 c h l ^^ maj3 cb is lo2) = true := by
  cases c <;> cases l <;> cases h <;> cases cb <;> cases is <;> cases lo2 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.and_true, Bool.and_false,
      Bool.and_self, Bool.or_true, Bool.or_false, Bool.or_self,
      Bool.true_eq_false, Bool.false_eq_true, maj3] at * <;>
    first | contradiction | decide

/-- The same locked-pair step when the XOR identity is solved for the sum bit. -/
theorem g0_lockstep_bool2 (c l h cb is lo2 : Bool)
    (hI : (c ^^ cb) = true) (hT : (c ^^ is) = true)
    (hx : is = (l ^^ h ^^ c)) :
    (maj3 c h l ^^ maj3 cb is lo2) = true := by
  cases c <;> cases l <;> cases h <;> cases cb <;> cases is <;> cases lo2 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.and_true, Bool.and_false,
      Bool.and_self, Bool.or_true, Bool.or_false, Bool.or_self,
      Bool.true_eq_false, Bool.false_eq_true, maj3] at * <;>
    first | contradiction | decide

/-! ## Locked-pair carry step -/

theorem g0LockStep32 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 32 = true) (hT : g0T v 32 = true) :
    g0I v 33 = true := by
  have hca : (⟨(wire .S2_ca 33), (.maj (wire .S2_ca 32) (wire .S2_hi 33) (wire .S2_lo 33))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 50), (.maj (wire .S2_cb 49) (wire .S2_is 33) (wire .S2_lo 50))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_hi 33), (.xor [(wire .S2_lo 33), (wire .S2_ca 32), (wire .S2_is 33)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 32) ^^ v (wire .S2_cb 49)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 32) ^^ v (wire .S2_is 33)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool (v (wire .S2_ca 32)) (v (wire .S2_lo 33)) (v (wire .S2_hi 33)) (v (wire .S2_cb 49)) (v (wire .S2_is 33)) (v (wire .S2_lo 50)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 33) ^^ v (wire .S2_cb 50)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

theorem g0LockStep33 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 33 = true) (hT : g0T v 33 = true) :
    g0I v 34 = true := by
  have hca : (⟨(wire .S2_ca 34), (.maj (wire .S2_ca 33) (wire .S2_hi 34) (wire .S2_lo 34))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 51), (.maj (wire .S2_cb 50) (wire .S2_is 34) (wire .S2_lo 51))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_hi 34), (.xor [(wire .S2_lo 34), (wire .S2_ca 33), (wire .S2_is 34)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 33) ^^ v (wire .S2_cb 50)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 33) ^^ v (wire .S2_is 34)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool (v (wire .S2_ca 33)) (v (wire .S2_lo 34)) (v (wire .S2_hi 34)) (v (wire .S2_cb 50)) (v (wire .S2_is 34)) (v (wire .S2_lo 51)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 34) ^^ v (wire .S2_cb 51)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

theorem g0LockStep34 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 34 = true) (hT : g0T v 34 = true) :
    g0I v 35 = true := by
  have hca : (⟨(wire .S2_ca 35), (.maj (wire .S2_ca 34) (wire .S2_hi 35) (wire .S2_lo 35))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 52), (.maj (wire .S2_cb 51) (wire .S2_is 35) (wire .S2_lo 52))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_hi 35), (.xor [(wire .S2_lo 35), (wire .S2_ca 34), (wire .S2_is 35)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 34) ^^ v (wire .S2_cb 51)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 34) ^^ v (wire .S2_is 35)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool (v (wire .S2_ca 34)) (v (wire .S2_lo 35)) (v (wire .S2_hi 35)) (v (wire .S2_cb 51)) (v (wire .S2_is 35)) (v (wire .S2_lo 52)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 35) ^^ v (wire .S2_cb 52)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

theorem g0LockStep35 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 35 = true) (hT : g0T v 35 = true) :
    g0I v 36 = true := by
  have hca : (⟨(wire .S2_ca 36), (.maj (wire .S2_ca 35) (wire .S2_hi 36) (wire .S2_lo 36))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 53), (.maj (wire .S2_cb 52) (wire .S2_is 36) (wire .S2_lo 53))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_hi 36), (.xor [(wire .S2_lo 36), (wire .S2_ca 35), (wire .S2_is 36)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 35) ^^ v (wire .S2_cb 52)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 35) ^^ v (wire .S2_is 36)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool (v (wire .S2_ca 35)) (v (wire .S2_lo 36)) (v (wire .S2_hi 36)) (v (wire .S2_cb 52)) (v (wire .S2_is 36)) (v (wire .S2_lo 53)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 36) ^^ v (wire .S2_cb 53)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

theorem g0LockStep36 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 36 = true) (hT : g0T v 36 = true) :
    g0I v 37 = true := by
  have hca : (⟨(wire .S2_ca 37), (.maj (wire .S2_ca 36) (wire .S2_hi 37) (wire .S2_lo 37))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 54), (.maj (wire .S2_cb 53) (wire .S2_is 37) (wire .S2_lo 54))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_hi 37), (.xor [(wire .S2_lo 37), (wire .S2_ca 36), (wire .S2_is 37)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 36) ^^ v (wire .S2_cb 53)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 36) ^^ v (wire .S2_is 37)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool (v (wire .S2_ca 36)) (v (wire .S2_lo 37)) (v (wire .S2_hi 37)) (v (wire .S2_cb 53)) (v (wire .S2_is 37)) (v (wire .S2_lo 54)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 37) ^^ v (wire .S2_cb 54)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

theorem g0LockStep37 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 37 = true) (hT : g0T v 37 = true) :
    g0I v 38 = true := by
  have hca : (⟨(wire .S2_ca 38), (.maj (wire .S2_ca 37) (wire .S2_hi 38) (wire .S2_lo 38))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 55), (.maj (wire .S2_cb 54) (wire .S2_is 38) (wire .S2_lo 55))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_hi 38), (.xor [(wire .S2_lo 38), (wire .S2_ca 37), (wire .S2_is 38)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 37) ^^ v (wire .S2_cb 54)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 37) ^^ v (wire .S2_is 38)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool (v (wire .S2_ca 37)) (v (wire .S2_lo 38)) (v (wire .S2_hi 38)) (v (wire .S2_cb 54)) (v (wire .S2_is 38)) (v (wire .S2_lo 55)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 38) ^^ v (wire .S2_cb 55)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

theorem g0LockStep38 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI : g0I v 38 = true) (hT : g0T v 38 = true) :
    g0I v 39 = true := by
  have hca : (⟨(wire .S2_ca 39), (.maj (wire .S2_ca 38) (wire .S2_hi 39) (wire .S2_lo 39))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hcb : (⟨(wire .S2_cb 56), (.maj (wire .S2_cb 55) (wire .S2_is 39) (wire .S2_lo 56))⟩ : Gate) ∈ CutsetCircuit := by decide
  have hca_e := hv _ hca
  have hcb_e := hv _ hcb
  simp only [GateOp.eval] at hca_e hcb_e
  have hx : (⟨(wire .S2_is 39), (.xor [(wire .S2_lo 39), (wire .S2_hi 39), (wire .S2_ca 38)])⟩ : Gate) ∈ CutsetCircuit := by decide
  have hx_e := hv _ hx
  have hx3 := g0_xor3_eval_eq hx_e
  have hI' : (v (wire .S2_ca 38) ^^ v (wire .S2_cb 55)) = true := by
      simpa [g0I, g0W] using hI
  have hT' : (v (wire .S2_ca 38) ^^ v (wire .S2_is 39)) = true := by
      simpa [g0T, g0W] using hT
  have hgoal := g0_lockstep_bool2 (v (wire .S2_ca 38)) (v (wire .S2_lo 39)) (v (wire .S2_hi 39)) (v (wire .S2_cb 55)) (v (wire .S2_is 39)) (v (wire .S2_lo 56)) hI' hT' hx3
  have goal' : (v (wire .S2_ca 39) ^^ v (wire .S2_cb 56)) = true := by
    simpa [hca_e, hcb_e, hx3] using hgoal
  simpa [g0I, g0W] using goal'

/-! ## Locked-pair chains -/

theorem g0I_chain_33 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) :
    g0I v 33 = true := g0LockStep32 hv hI32 hT32

theorem g0I_chain_34 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) (hT33 : g0T v 33 = true) :
    g0I v 34 = true :=
  g0LockStep33 hv (g0I_chain_33 hv hI32 hT32) hT33

theorem g0I_chain_35 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) (hT33 : g0T v 33 = true) (hT34 : g0T v 34 = true) :
    g0I v 35 = true :=
  g0LockStep34 hv (g0I_chain_34 hv hI32 hT32 hT33) hT34

theorem g0I_chain_36 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) (hT33 : g0T v 33 = true) (hT34 : g0T v 34 = true) (hT35 : g0T v 35 = true) :
    g0I v 36 = true :=
  g0LockStep35 hv (g0I_chain_35 hv hI32 hT32 hT33 hT34) hT35

theorem g0I_chain_37 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) (hT33 : g0T v 33 = true) (hT34 : g0T v 34 = true) (hT35 : g0T v 35 = true) (hT36 : g0T v 36 = true) :
    g0I v 37 = true :=
  g0LockStep36 hv (g0I_chain_36 hv hI32 hT32 hT33 hT34 hT35) hT36

theorem g0I_chain_38 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) (hT33 : g0T v 33 = true) (hT34 : g0T v 34 = true) (hT35 : g0T v 35 = true) (hT36 : g0T v 36 = true) (hT37 : g0T v 37 = true) :
    g0I v 38 = true :=
  g0LockStep37 hv (g0I_chain_37 hv hI32 hT32 hT33 hT34 hT35 hT36) hT37

theorem g0I_chain_39 {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hI32 : g0I v 32 = true) (hT32 : g0T v 32 = true) (hT33 : g0T v 33 = true) (hT34 : g0T v 34 = true) (hT35 : g0T v 35 = true) (hT36 : g0T v 36 = true) (hT37 : g0T v 37 = true) (hT38 : g0T v 38 = true) :
    g0I v 39 = true :=
  g0LockStep38 hv (g0I_chain_38 hv hI32 hT32 hT33 hT34 hT35 hT36 hT37) hT38

/-! ## Branch application lemmas -/

theorem g0CoverK32 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hhyps : ∀ f ∈ g0BranchK32.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK32, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0T, g0W] using hT32
  exact g0_of_branch g0BranchK32 g0BranchK32_ok o g hhyps

theorem g0CoverK33 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hhyps : ∀ f ∈ g0BranchK33.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK33, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
  exact g0_of_branch g0BranchK33 g0BranchK33_ok o g hhyps

theorem g0CoverK34 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hhyps : ∀ f ∈ g0BranchK34.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK34, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
  exact g0_of_branch g0BranchK34 g0BranchK34_ok o g hhyps

theorem g0CoverK35 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hhyps : ∀ f ∈ g0BranchK35.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK35, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
  exact g0_of_branch g0BranchK35 g0BranchK35_ok o g hhyps

theorem g0CoverK36 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hhyps : ∀ f ∈ g0BranchK36.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK36, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
  exact g0_of_branch g0BranchK36 g0BranchK36_ok o g hhyps

theorem g0CoverK37 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hhyps : ∀ f ∈ g0BranchK37.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK37, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
  exact g0_of_branch g0BranchK37 g0BranchK37_ok o g hhyps

theorem g0CoverK38 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hhyps : ∀ f ∈ g0BranchK38.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK38, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
  exact g0_of_branch g0BranchK38 g0BranchK38_ok o g hhyps

theorem g0CoverK39 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchK39.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK39, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
  exact g0_of_branch g0BranchK39 g0BranchK39_ok o g hhyps

theorem g0CoverK40 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchK40.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK40, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
  exact g0_of_branch g0BranchK40 g0BranchK40_ok o g hhyps

theorem g0CoverK41 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchK41.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK41, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
  exact g0_of_branch g0BranchK41 g0BranchK41_ok o g hhyps

theorem g0CoverK42 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchK42.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK42, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
  exact g0_of_branch g0BranchK42 g0BranchK42_ok o g hhyps

theorem g0CoverK43 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = true) (hT43 : g0T (evalCircuit o g) 43 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchK43.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK43, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
    · simpa [g0Row_pair, g0T, g0W] using hT43
  exact g0_of_branch g0BranchK43 g0BranchK43_ok o g hhyps

theorem g0CoverK44 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = true) (hT43 : g0T (evalCircuit o g) 43 = true) (hT44 : g0T (evalCircuit o g) 44 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchK44.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchK44, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
    · simpa [g0Row_pair, g0T, g0W] using hT43
    · simpa [g0Row_pair, g0T, g0W] using hT44
  exact g0_of_branch g0BranchK44 g0BranchK44_ok o g hhyps

theorem g0CoverB00C1 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = true) (hT43 : g0T (evalCircuit o g) 43 = true) (hT44 : g0T (evalCircuit o g) 44 = true) (hT45 : g0T (evalCircuit o g) 45 = false) (hI45 : g0I (evalCircuit o g) 45 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchB00C1.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchB00C1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
    · simpa [g0Row_pair, g0T, g0W] using hT43
    · simpa [g0Row_pair, g0T, g0W] using hT44
    · simpa [g0Row_pair, g0T, g0W] using hT45
    · simpa [g0Row_pair, g0I, g0W] using hI45
  exact g0_of_branch g0BranchB00C1 g0BranchB00C1_ok o g hhyps

theorem g0CoverB01C0 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = true) (hT43 : g0T (evalCircuit o g) 43 = true) (hT44 : g0T (evalCircuit o g) 44 = true) (hT45 : g0T (evalCircuit o g) 45 = false) (hI45 : g0I (evalCircuit o g) 45 = true) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchB01C0.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchB01C0, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
    · simpa [g0Row_pair, g0T, g0W] using hT43
    · simpa [g0Row_pair, g0T, g0W] using hT44
    · simpa [g0Row_pair, g0T, g0W] using hT45
    · simpa [g0Row_pair, g0I, g0W] using hI45
  exact g0_of_branch g0BranchB01C0 g0BranchB01C0_ok o g hhyps

theorem g0CoverB10C0 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = true) (hT43 : g0T (evalCircuit o g) 43 = true) (hT44 : g0T (evalCircuit o g) 44 = true) (hT45 : g0T (evalCircuit o g) 45 = true) (hI45 : g0I (evalCircuit o g) 45 = false) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchB10C0.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchB10C0, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
    · simpa [g0Row_pair, g0T, g0W] using hT43
    · simpa [g0Row_pair, g0T, g0W] using hT44
    · simpa [g0Row_pair, g0T, g0W] using hT45
    · simpa [g0Row_pair, g0I, g0W] using hI45
  exact g0_of_branch g0BranchB10C0 g0BranchB10C0_ok o g hhyps

theorem g0CoverB11C1 (o : Output) (g : W40) (hq : q3Bit g = true) (hT32 : g0T (evalCircuit o g) 32 = true) (hT33 : g0T (evalCircuit o g) 33 = true) (hT34 : g0T (evalCircuit o g) 34 = true) (hT35 : g0T (evalCircuit o g) 35 = true) (hT36 : g0T (evalCircuit o g) 36 = true) (hT37 : g0T (evalCircuit o g) 37 = true) (hT38 : g0T (evalCircuit o g) 38 = true) (hT39 : g0T (evalCircuit o g) 39 = true) (hT40 : g0T (evalCircuit o g) 40 = true) (hT41 : g0T (evalCircuit o g) 41 = true) (hT42 : g0T (evalCircuit o g) 42 = true) (hT43 : g0T (evalCircuit o g) 43 = true) (hT44 : g0T (evalCircuit o g) 44 = true) (hT45 : g0T (evalCircuit o g) 45 = true) (hI45 : g0I (evalCircuit o g) 45 = true) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hqI : g0I v 32 = true := g0_q3I o g hq
  have hI32 : g0I v 32 = true := hqI
  have hI33 : g0I v 33 = true := g0I_chain_33 hv hqI hT32
  have hI34 : g0I v 34 = true := g0I_chain_34 hv hqI hT32 hT33
  have hI35 : g0I v 35 = true := g0I_chain_35 hv hqI hT32 hT33 hT34
  have hI36 : g0I v 36 = true := g0I_chain_36 hv hqI hT32 hT33 hT34 hT35
  have hI37 : g0I v 37 = true := g0I_chain_37 hv hqI hT32 hT33 hT34 hT35 hT36
  have hI38 : g0I v 38 = true := g0I_chain_38 hv hqI hT32 hT33 hT34 hT35 hT36 hT37
  have hI39 : g0I v 39 = true := g0I_chain_39 hv hqI hT32 hT33 hT34 hT35 hT36 hT37 hT38
  have hhyps : ∀ f ∈ g0BranchB11C1.hyps, wireParity v f.1 = f.2 := by
    intro f hf
    simp only [g0BranchB11C1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [g0Row_pair, g0I, g0W] using hqI
    · simpa [g0Row_pair, g0I, g0W] using hI32
    · simpa [g0Row_pair, g0I, g0W] using hI33
    · simpa [g0Row_pair, g0I, g0W] using hI34
    · simpa [g0Row_pair, g0I, g0W] using hI35
    · simpa [g0Row_pair, g0I, g0W] using hI36
    · simpa [g0Row_pair, g0I, g0W] using hI37
    · simpa [g0Row_pair, g0I, g0W] using hI38
    · simpa [g0Row_pair, g0I, g0W] using hI39
    · simpa [g0Row_pair, g0T, g0W] using hT32
    · simpa [g0Row_pair, g0T, g0W] using hT33
    · simpa [g0Row_pair, g0T, g0W] using hT34
    · simpa [g0Row_pair, g0T, g0W] using hT35
    · simpa [g0Row_pair, g0T, g0W] using hT36
    · simpa [g0Row_pair, g0T, g0W] using hT37
    · simpa [g0Row_pair, g0T, g0W] using hT38
    · simpa [g0Row_pair, g0T, g0W] using hT39
    · simpa [g0Row_pair, g0T, g0W] using hT40
    · simpa [g0Row_pair, g0T, g0W] using hT41
    · simpa [g0Row_pair, g0T, g0W] using hT42
    · simpa [g0Row_pair, g0T, g0W] using hT43
    · simpa [g0Row_pair, g0T, g0W] using hT44
    · simpa [g0Row_pair, g0T, g0W] using hT45
    · simpa [g0Row_pair, g0I, g0W] using hI45
  exact g0_of_branch g0BranchB11C1 g0BranchB11C1_ok o g hhyps

/-- If `q3` is true, one of the 17 carry-ripple branches applies. -/
theorem g0_q3_one (o : Output) (g : W40) (hq : q3Bit g = true) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  by_cases h32 : g0T v 32 = false
  · exact g0CoverK32 o g hq h32
  · have h32t : g0T v 32 = true := by simpa using h32
    by_cases h33 : g0T v 33 = false
    · exact g0CoverK33 o g hq h32t h33
    · have h33t : g0T v 33 = true := by simpa using h33
      by_cases h34 : g0T v 34 = false
      · exact g0CoverK34 o g hq h32t h33t h34
      · have h34t : g0T v 34 = true := by simpa using h34
        by_cases h35 : g0T v 35 = false
        · exact g0CoverK35 o g hq h32t h33t h34t h35
        · have h35t : g0T v 35 = true := by simpa using h35
          by_cases h36 : g0T v 36 = false
          · exact g0CoverK36 o g hq h32t h33t h34t h35t h36
          · have h36t : g0T v 36 = true := by simpa using h36
            by_cases h37 : g0T v 37 = false
            · exact g0CoverK37 o g hq h32t h33t h34t h35t h36t h37
            · have h37t : g0T v 37 = true := by simpa using h37
              by_cases h38 : g0T v 38 = false
              · exact g0CoverK38 o g hq h32t h33t h34t h35t h36t h37t h38
              · have h38t : g0T v 38 = true := by simpa using h38
                by_cases h39 : g0T v 39 = false
                · exact g0CoverK39 o g hq h32t h33t h34t h35t h36t h37t h38t h39
                · have h39t : g0T v 39 = true := by simpa using h39
                  by_cases h40 : g0T v 40 = false
                  · exact g0CoverK40 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40
                  · have h40t : g0T v 40 = true := by simpa using h40
                    by_cases h41 : g0T v 41 = false
                    · exact g0CoverK41 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41
                    · have h41t : g0T v 41 = true := by simpa using h41
                      by_cases h42 : g0T v 42 = false
                      · exact g0CoverK42 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42
                      · have h42t : g0T v 42 = true := by simpa using h42
                        by_cases h43 : g0T v 43 = false
                        · exact g0CoverK43 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42t h43
                        · have h43t : g0T v 43 = true := by simpa using h43
                          by_cases h44 : g0T v 44 = false
                          · exact g0CoverK44 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42t h43t h44
                          · have h44t : g0T v 44 = true := by simpa using h44
                            cases h45 : g0T v 45 <;> cases hi45 : g0I v 45
                            · exact g0CoverB00C1 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42t h43t h44t h45 hi45
                            · exact g0CoverB01C0 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42t h43t h44t h45 hi45
                            · exact g0CoverB10C0 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42t h43t h44t h45 hi45
                            · exact g0CoverB11C1 o g hq h32t h33t h34t h35t h36t h37t h38t h39t h40t h41t h42t h43t h44t h45 hi45

end XSinV.Opt.KActivityKernel
