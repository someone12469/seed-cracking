import XSinV.Opt.KActivityKernel.G0Branch

/-!
# Atom-0 frontier identity

The no-cover closure of atom 0 fixes the differences of `S2_lo[33]`,
`S2_hi[33]`, `S2_lo[50]`, `S2_cb[49]`, `S2_lo[34]`, `S2_lo[51]` and
`S1_lo[6]`.  Together with the two majority derivative conditions at gates 62
and 206 this gives the single state-wire identity

  `d(S1_hi[6]) = q3 xor true`.

This is the negative direction of `G0 = q3`: if `q3 = false`, a state wire
changes, so flipping atom 0 cannot preserve the recovered state.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem g0_v'_eq_xor {v v' : Valuation} {w : Wire} {b : Bool}
    (h : diffVal v v' w = b) : v' w = (v w ^^ b) := by
  unfold diffVal at h
  rw [← h]
  simp [Bool.xor_assoc]

theorem g0_diff_xor2_of_gate {v v' : Valuation} {lhs a b : Wire}
    (h : v lhs = GateOp.eval v (.xor [a, b]))
    (h' : v' lhs = GateOp.eval v' (.xor [a, b])) :
    diffVal v v' lhs = (diffVal v v' a ^^ diffVal v v' b) := by
  simp only [GateOp.eval, List.foldl_cons, List.foldl_nil, g0_bne_eq_xor,
    Bool.false_xor] at h h'
  unfold diffVal
  rw [h, h']
  cases v a <;> cases v b <;> cases v' a <;> cases v' b <;> rfl

theorem g0_diff_xor3_of_gate {v v' : Valuation} {lhs a b c : Wire}
    (h : v lhs = GateOp.eval v (.xor [a, b, c]))
    (h' : v' lhs = GateOp.eval v' (.xor [a, b, c])) :
    diffVal v v' lhs = (diffVal v v' a ^^ diffVal v v' b ^^ diffVal v v' c) := by
  simp only [GateOp.eval, List.foldl_cons, List.foldl_nil, g0_bne_eq_xor,
    Bool.false_xor] at h h'
  unfold diffVal
  rw [h, h']
  cases v a <;> cases v b <;> cases v c <;>
    cases v' a <;> cases v' b <;> cases v' c <;> rfl

theorem g0_xor3_eval_eq {v : Valuation} {lhs a b c : Wire}
    (h : v lhs = GateOp.eval v (.xor [a, b, c])) :
    v lhs = (v a ^^ v b ^^ v c) := by
  simpa [GateOp.eval, List.foldl_cons, List.foldl_nil, g0_bne_eq_xor,
    Bool.false_xor] using h

theorem g0_xor2_eval_eq {v : Valuation} {lhs a b : Wire}
    (h : v lhs = GateOp.eval v (.xor [a, b])) :
    v lhs = (v a ^^ v b) := by
  simpa [GateOp.eval, List.foldl_cons, List.foldl_nil, g0_bne_eq_xor,
    Bool.false_xor] using h

/-- The frontier identity `d(S1_hi[6]) = q3 xor true`. -/
theorem g0_S1_hi6_diff (o : Output) (g : W40) :
    diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom 0))
      (wire .S1_hi ⟨6, by decide⟩) = (q3Bit g ^^ true) := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 0)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 0)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 0).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ atom 0)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 0)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 0)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 0)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 0)] at h2
    exact h1.symm.trans h2
  have hfree := g0Free_five_zeros v v' g hv hv' hp hp' ho1 ho2
  obtain ⟨hlo6, hlo34, hlo51, hlo33, hhi33⟩ := hfree
  have hd_pin : ∀ p ∈ guessPins, diffVal v v' p.wire = (atom 0).getLsbD p.bit.val := by
    intro p hp0
    unfold diffVal
    rw [hp p hp0, hp' p hp0, BitVec.getLsbD_xor]
    cases g.getLsbD p.bit.val <;> cases (atom 0).getLsbD p.bit.val <;> rfl
  -- specific pins
  have hpin33 : (⟨⟨33, by decide⟩, wire .S2_ca ⟨32, by decide⟩⟩ : GuessPin) ∈ guessPins := by decide
  have hpin37 : (⟨⟨37, by decide⟩, wire .S2_cb ⟨49, by decide⟩⟩ : GuessPin) ∈ guessPins := by decide
  have hpin6 : (⟨⟨6, by decide⟩, wire .S2_lo ⟨50, by decide⟩⟩ : GuessPin) ∈ guessPins := by decide
  have hp6 : v (wire .S2_lo ⟨50, by decide⟩) = g.getLsbD 6 := by
    simpa using hp _ hpin6
  have hp37 : v (wire .S2_cb ⟨49, by decide⟩) = g.getLsbD 37 := by
    simpa using hp _ hpin37
  have hp33 : v (wire .S2_ca ⟨32, by decide⟩) = g.getLsbD 33 := by
    simpa using hp _ hpin33
  have hd_ca32 : diffVal v v' (wire .S2_ca ⟨32, by decide⟩) = true := by
    have h := hd_pin _ hpin33
    have hb : (atom 0).getLsbD 33 = true := by decide
    rw [hb] at h
    exact h
  have hd_cb49 : diffVal v v' (wire .S2_cb ⟨49, by decide⟩) = true := by
    have h := hd_pin _ hpin37
    have hb : (atom 0).getLsbD 37 = true := by decide
    rw [hb] at h
    exact h
  have hd_lo50 : diffVal v v' (wire .S2_lo ⟨50, by decide⟩) = false := by
    have h := hd_pin _ hpin6
    have hb : (atom 0).getLsbD 6 = false := by decide
    rw [hb] at h
    exact h
  have hd_out50 : diffVal v v' (wire .S2_out ⟨50, by decide⟩) = false := by
    unfold diffVal
    rw [ho2 ⟨50, by decide⟩]
    simp
  -- gate 16: S2_is[33] = S2_lo[50] ^ S2_cb[49] ^ S2_out[50]
  have h16mem : (⟨wire .S2_is ⟨33, by decide⟩,
      .xor [wire .S2_lo ⟨50, by decide⟩, wire .S2_cb ⟨49, by decide⟩,
        wire .S2_out ⟨50, by decide⟩]⟩ : Gate) ∈ CutsetCircuit := by decide
  have h16 := g0_xor3_eval_eq (hv _ h16mem)
  have h16d := g0_diff_xor3_of_gate (hv _ h16mem) (hv' _ h16mem)
  have hd_is33 : diffVal v v' (wire .S2_is ⟨33, by decide⟩) = true := by
    change diffVal v v' (wire .S2_is ⟨33, by decide⟩) = true
    rw [h16d, hd_lo50, hd_cb49, hd_out50]
    simp
  -- baseline value of S2_is[33]
  have hbase_is33 : v (wire .S2_is ⟨33, by decide⟩) =
      (g.getLsbD 6 ^^ g.getLsbD 37 ^^ o.2.getLsbD 50) := by
    rw [h16, hp6, hp37]
    have hout : v (wire .S2_out ⟨50, by decide⟩) = o.2.getLsbD 50 := by
      have h := wireWord_getLsbD (evalCircuit o g) .S2_out ⟨50, by decide⟩
      rw [evalCircuit_out2 o g] at h
      exact h.symm
    rw [hout]
  -- gate 17: S2_hi[33] = S2_lo[33] ^ S2_ca[32] ^ S2_is[33]
  have h17mem : (⟨wire .S2_hi ⟨33, by decide⟩,
      .xor [wire .S2_lo ⟨33, by decide⟩, wire .S2_ca ⟨32, by decide⟩,
        wire .S2_is ⟨33, by decide⟩]⟩ : Gate) ∈ CutsetCircuit := by decide
  have h17 := g0_xor3_eval_eq (hv _ h17mem)
  have hbase_lohi : (v (wire .S2_lo ⟨33, by decide⟩) ^^
      v (wire .S2_hi ⟨33, by decide⟩)) =
      (q3Bit g ^^ (g.getLsbD 6 ^^ o.2.getLsbD 50)) := by
    rw [h17, hbase_is33, hp33]
    have hq : q3Bit g = (g.getLsbD 33 ^^ g.getLsbD 37) := by
      simp [q3Bit, bitParity]
    rw [hq]
    cases v (wire .S2_lo ⟨33, by decide⟩) <;>
      cases g.getLsbD 33 <;> cases g.getLsbD 37 <;> cases g.getLsbD 6 <;>
      cases o.2.getLsbD 50 <;> rfl
  -- gate 62: S2_ca[33] = maj(S2_ca[32], S2_lo[33], S2_hi[33])
  have h62mem : (⟨wire .S2_ca ⟨33, by decide⟩,
      .maj (wire .S2_ca ⟨32, by decide⟩) (wire .S2_hi ⟨33, by decide⟩)
        (wire .S2_lo ⟨33, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by decide
  have h62 := hv _ h62mem
  have h62' := hv' _ h62mem
  simp only [GateOp.eval, maj3] at h62 h62'
  have hd_ca33 : diffVal v v' (wire .S2_ca ⟨33, by decide⟩) =
      (v (wire .S2_lo ⟨33, by decide⟩) ^^ v (wire .S2_hi ⟨33, by decide⟩)) := by
    have hd1 := g0_v'_eq_xor hd_ca32
    have hd2 := g0_v'_eq_xor hlo33
    have hd3 := g0_v'_eq_xor hhi33
    unfold diffVal
    rw [h62, h62', hd1, hd2, hd3]
    cases v (wire .S2_ca ⟨32, by decide⟩) <;>
      cases v (wire .S2_lo ⟨33, by decide⟩) <;>
      cases v (wire .S2_hi ⟨33, by decide⟩) <;> simp [maj3]
  -- gate 206: S2_cb[50] = maj(S2_cb[49], S2_is[33], S2_lo[50])
  have h206mem : (⟨wire .S2_cb ⟨50, by decide⟩,
      .maj (wire .S2_cb ⟨49, by decide⟩) (wire .S2_is ⟨33, by decide⟩)
        (wire .S2_lo ⟨50, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by decide
  have h206 := hv _ h206mem
  have h206' := hv' _ h206mem
  simp only [GateOp.eval, maj3] at h206 h206'
  have hd_cb50 : diffVal v v' (wire .S2_cb ⟨50, by decide⟩) =
      (v (wire .S2_cb ⟨49, by decide⟩) ^^ v (wire .S2_is ⟨33, by decide⟩) ^^ true) := by
    have hd1 := g0_v'_eq_xor hd_cb49
    have hd2 := g0_v'_eq_xor hd_is33
    have hd3 := g0_v'_eq_xor hd_lo50
    unfold diffVal
    rw [h206, h206', hd1, hd2, hd3]
    cases v (wire .S2_cb ⟨49, by decide⟩) <;>
      cases v (wire .S2_is ⟨33, by decide⟩) <;>
      cases v (wire .S2_lo ⟨50, by decide⟩) <;> simp [maj3]
  -- gate 207: S2_is[34] = S2_lo[51] ^ S2_cb[50] ^ S2_out[51]
  have h207mem : (⟨wire .S2_is ⟨34, by decide⟩,
      .xor [wire .S2_lo ⟨51, by decide⟩, wire .S2_cb ⟨50, by decide⟩,
        wire .S2_out ⟨51, by decide⟩]⟩ : Gate) ∈ CutsetCircuit := by decide
  have h207d := g0_diff_xor3_of_gate (hv _ h207mem) (hv' _ h207mem)
  have hd_out51 : diffVal v v' (wire .S2_out ⟨51, by decide⟩) = false := by
    unfold diffVal
    rw [ho2 ⟨51, by decide⟩]
    simp
  have hd_is34 : diffVal v v' (wire .S2_is ⟨34, by decide⟩) = diffVal v v' (wire .S2_cb ⟨50, by decide⟩) := by
    change diffVal v v' (wire .S2_is ⟨34, by decide⟩) =
      diffVal v v' (wire .S2_cb ⟨50, by decide⟩)
    rw [h207d, hlo51, hd_out51]
    simp
  -- gate 208: S2_hi[34] = S2_lo[34] ^ S2_ca[33] ^ S2_is[34]
  have h208mem : (⟨wire .S2_hi ⟨34, by decide⟩,
      .xor [wire .S2_lo ⟨34, by decide⟩, wire .S2_ca ⟨33, by decide⟩,
        wire .S2_is ⟨34, by decide⟩]⟩ : Gate) ∈ CutsetCircuit := by decide
  have h208d := g0_diff_xor3_of_gate (hv _ h208mem) (hv' _ h208mem)
  -- gate 209: S1_hi[6] = S1_lo[6] ^ S2_hi[34]
  have h209mem : (⟨wire .S1_hi ⟨6, by decide⟩,
      .xor [wire .S1_lo ⟨6, by decide⟩, wire .S2_hi ⟨34, by decide⟩]⟩ : Gate) ∈ CutsetCircuit := by decide
  have h209d := g0_diff_xor2_of_gate (hv _ h209mem) (hv' _ h209mem)
  -- combine all differences
  have hsum : diffVal v v' (wire .S1_hi ⟨6, by decide⟩) =
      (diffVal v v' (wire .S2_ca ⟨33, by decide⟩) ^^ diffVal v v' (wire .S2_cb ⟨50, by decide⟩)) := by
    change diffVal v v' (wire .S1_hi ⟨6, by decide⟩) =
      (diffVal v v' (wire .S2_ca ⟨33, by decide⟩) ^^
        diffVal v v' (wire .S2_cb ⟨50, by decide⟩))
    rw [h209d, h208d, h207d, hlo6, hlo34, hlo51, hd_out51]
    simp
  rw [hsum, hd_ca33, hd_cb50, hbase_lohi, hbase_is33, hp37]
  cases g.getLsbD 33 <;> cases g.getLsbD 37 <;> cases g.getLsbD 6 <;>
    cases o.2.getLsbD 50 <;> simp [q3Bit, bitParity]

end XSinV.Opt.KActivityKernel



