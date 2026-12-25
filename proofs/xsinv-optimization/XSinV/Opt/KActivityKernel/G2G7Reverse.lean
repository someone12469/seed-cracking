import XSinV.Opt.KActivityKernel.G2G7RevData
import XSinV.Circuit.S2Kernel
import XSinV.Opt.KActivityKernel.G6ClosureSem

/-!
# Reverse direction for atoms 2 and 7: `G2` or `G7` implies `q4 = true`

The reverse GF(2) certificate is in `G2G7RevData`.  Under the state-equality
hypothesis of `G`, its supports give seven differences around the first S2
carry stage.  The two majority gates 61 and 64 then give two affine derivative
equations; their equality plus the linear identity at gate 19 cancel and leave
`S2_ca[14] ^ S2_cb[31] = true`, i.e. `q4Bit g = true`.
-/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000

theorem g2g7_rev_ass_holds (a : Fin 10) (o : Output) (g : W40)
    (hG : G o g a = true) :
    ∀ j (hj : j < (g2g7RevAss a).length),
      wireParity (diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a)))
        (g2g7RevAss a)[j].row = (g2g7RevAss a)[j].cons := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom a)
  let d := diffVal v v'
  have hG' := hG
  rw [G_eq_and_beq] at hG'
  simp only [Bool.and_eq_true, beq_iff_eq] at hG'
  obtain ⟨hloEq, hhiEq⟩ := hG'
  have hstate_lo : ∀ i : Fin 64, d (wire .S1_lo i) = false := by
    intro i
    have h := congrArg (fun x : W64 => x.getLsbD i.val) hloEq
    rw [wireWord_getLsbD_nat v' .S1_lo i.val i.isLt,
      wireWord_getLsbD_nat v .S1_lo i.val i.isLt] at h
    change (v' (wire .S1_lo i) = v (wire .S1_lo i)) at h
    unfold d diffVal
    rw [h]
    simp
  have hstate_hi : ∀ i : Fin 64, d (wire .S1_hi i) = false := by
    intro i
    have h := congrArg (fun x : W64 => x.getLsbD i.val) hhiEq
    rw [wireWord_getLsbD_nat v' .S1_hi i.val i.isLt,
      wireWord_getLsbD_nat v .S1_hi i.val i.isLt] at h
    change (v' (wire .S1_hi i) = v (wire .S1_hi i)) at h
    unfold d diffVal
    rw [h]
    simp
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD v .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD v' .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom a)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD v .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD v' .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom a)] at h2
    exact h1.symm.trans h2
  have hpin : ∀ p ∈ guessPins, d p.wire = (atom a).getLsbD p.bit.val := by
    intro p hp
    have hp1 := pin_values_of_pinMatch o g p hp
    have hp2 := pin_values_of_pinMatch o (g ^^^ atom a) p hp
    unfold d diffVal
    change (evalCircuit o g p.wire ^^ evalCircuit o (g ^^^ atom a) p.wire) =
      (atom a).getLsbD p.bit.val
    rw [hp1, hp2, BitVec.getLsbD_xor]
    simp [Bool.xor_assoc]
  have hstateAss : ∀ e ∈ g2g7RevStateAss, wireParity d e.row = e.cons := by
    intro e he
    unfold g2g7RevStateAss at he
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      simp [wireParity_bitOfWire, hstate_lo i]
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      simp [wireParity_bitOfWire, hstate_hi i]
  have houtAss : ∀ e ∈ g2g7RevOutAss, wireParity d e.row = e.cons := by
    intro e he
    unfold g2g7RevOutAss at he
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      have hz : d (wire .S1_out i) = false := by
        unfold d diffVal
        rw [ho1 i]
        simp
      simp [wireParity_bitOfWire, hz]
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      have hz : d (wire .S2_out i) = false := by
        unfold d diffVal
        rw [ho2 i]
        simp
      simp [wireParity_bitOfWire, hz]
  have hpinAss : ∀ e ∈ g2g7RevPinAss a, wireParity d e.row = e.cons := by
    intro e he
    unfold g2g7RevPinAss at he
    rw [List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    have hpz := hpin p hp
    simp [wireParity_bitOfWire, hpz]
  intro j hj
  have hmem : (g2g7RevAss a)[j] ∈ g2g7RevAss a :=
    List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩
  unfold g2g7RevAss at hmem
  rw [List.mem_append] at hmem
  rw [List.mem_append] at hmem
  rcases hmem with (hmem | hmem) | hmem
  · exact hstateAss _ hmem
  · exact houtAss _ hmem
  · exact hpinAss _ hmem

theorem g2g7_val'_eq_xor {v v' : Valuation} {w : Wire} {b : Bool}
    (h : diffVal v v' w = b) : v' w = (v w ^^ b) := by
  unfold diffVal at h
  rw [← h]
  simp [Bool.xor_assoc]

theorem g2g7_gate61_mem :
    (⟨wire .S2_ca 15,
        .maj (wire .S2_ca 14) (wire .S2_hi 15) (wire .S2_lo 15)⟩ : Gate) ∈
      CutsetCircuit := by decide

theorem g2g7_gate64_mem :
    (⟨wire .S2_cb 32,
        .maj (wire .S2_cb 31) (wire .S2_is 15) (wire .S2_lo 32)⟩ : Gate) ∈
      CutsetCircuit := by decide

theorem g2g7_gate19_mem :
    (⟨wire .S2_hi 15,
        .xor [wire .S2_lo 15, wire .S2_ca 14, wire .S2_is 15]⟩ : Gate) ∈
      CutsetCircuit := by decide

/-- The seven reverse difference facts imply `q4Bit g = true`. -/
theorem g2g7_q4_of_reverse_facts (o : Output) (g : W40) (a : Fin 10)
    (hca14 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_ca 14) = true)
    (his15 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_is 15) = true)
    (hcb31 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_cb 31) = true)
    (hlo15 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_lo 15) = false)
    (hhi15 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_hi 15) = false)
    (hlo32 : diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_lo 32) = false)
    (hca15cb32 : (diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
      (wire .S2_ca 15) ^^
      diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom a))
        (wire .S2_cb 32)) = false) : q4Bit g = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom a)
  let d := diffVal v v'
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom a)
  have e14 := g2g7_val'_eq_xor (v := v) (v' := v') (w := wire .S2_ca 14) hca14
  have ehi := g2g7_val'_eq_xor (v := v) (v' := v') (w := wire .S2_hi 15) hhi15
  have elo := g2g7_val'_eq_xor (v := v) (v' := v') (w := wire .S2_lo 15) hlo15
  have ecb := g2g7_val'_eq_xor (v := v) (v' := v') (w := wire .S2_cb 31) hcb31
  have eis := g2g7_val'_eq_xor (v := v) (v' := v') (w := wire .S2_is 15) his15
  have elo32 := g2g7_val'_eq_xor (v := v) (v' := v') (w := wire .S2_lo 32) hlo32
  have h61v : v (wire .S2_ca 15) =
      maj3 (v (wire .S2_ca 14)) (v (wire .S2_hi 15)) (v (wire .S2_lo 15)) := by
    simpa [GateOp.eval] using hv _ g2g7_gate61_mem
  have h61v' : v' (wire .S2_ca 15) =
      maj3 (v' (wire .S2_ca 14)) (v' (wire .S2_hi 15)) (v' (wire .S2_lo 15)) := by
    simpa [GateOp.eval] using hv' _ g2g7_gate61_mem
  have h64v : v (wire .S2_cb 32) =
      maj3 (v (wire .S2_cb 31)) (v (wire .S2_is 15)) (v (wire .S2_lo 32)) := by
    simpa [GateOp.eval] using hv _ g2g7_gate64_mem
  have h64v' : v' (wire .S2_cb 32) =
      maj3 (v' (wire .S2_cb 31)) (v' (wire .S2_is 15)) (v' (wire .S2_lo 32)) := by
    simpa [GateOp.eval] using hv' _ g2g7_gate64_mem
  have hca15_der : d (wire .S2_ca 15) =
      (v (wire .S2_hi 15) ^^ v (wire .S2_lo 15)) := by
    unfold d diffVal
    rw [h61v, h61v', e14, ehi, elo]
    cases v (wire .S2_ca 14) <;> cases v (wire .S2_hi 15) <;>
      cases v (wire .S2_lo 15) <;> simp [maj3]
  have hcb32_der : d (wire .S2_cb 32) =
      (true ^^ v (wire .S2_cb 31) ^^ v (wire .S2_is 15)) := by
    unfold d diffVal
    rw [h64v, h64v', ecb, eis, elo32]
    cases v (wire .S2_cb 31) <;> cases v (wire .S2_is 15) <;>
      cases v (wire .S2_lo 32) <;> simp [maj3]
  have hdEq : d (wire .S2_ca 15) = d (wire .S2_cb 32) := by
    simpa using hca15cb32
  have hmajEq : (v (wire .S2_hi 15) ^^ v (wire .S2_lo 15)) =
      (true ^^ v (wire .S2_cb 31) ^^ v (wire .S2_is 15)) := by
    rw [← hca15_der, hdEq, hcb32_der]
  have h19 := hv _ g2g7_gate19_mem
  simp only [GateOp.eval, List.foldl_cons, List.foldl_nil] at h19
  rw [bool_bne_eq_xor] at h19
  have h19' : v (wire .S2_hi 15) =
      (v (wire .S2_lo 15) ^^ v (wire .S2_ca 14) ^^ v (wire .S2_is 15)) := by
    simpa only [Bool.false_xor, Bool.xor_assoc] using h19
  have hqwire : (v (wire .S2_ca 14) ^^ v (wire .S2_cb 31)) = true := by
    rw [h19'] at hmajEq
    cases hlo : v (wire .S2_lo 15) <;> cases hca : v (wire .S2_ca 14) <;>
      cases hcb : v (wire .S2_cb 31) <;> cases his : v (wire .S2_is 15) <;>
      simp_all [bool_bne_eq_xor, Bool.xor_assoc]
  have hp34 : (⟨⟨34, by decide⟩, wire .S2_ca 14⟩ : GuessPin) ∈ guessPins := by decide
  have hp38 : (⟨⟨38, by decide⟩, wire .S2_cb 31⟩ : GuessPin) ∈ guessPins := by decide
  have h34 := evalCircuit_guessPin o g _ hp34
  have h38 := evalCircuit_guessPin o g _ hp38
  have hqbits : (g.getLsbD 34 ^^ g.getLsbD 38) = true := by
    rw [← h34, ← h38]
    exact hqwire
  simpa [q4Bit, bitParity] using hqbits

theorem G2_implies_q4 (o : Output) (g : W40)
    (hG2 : G o g (2 : Fin 10) = true) : q4Bit g = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom (2 : Fin 10))
  let d := diffVal v v'
  have hassRev := g2g7_rev_ass_holds (2 : Fin 10) o g hG2
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom (2 : Fin 10))
  have hgates : ∀ (ii : Nat) (gg : Gate) (rr : BitVec 768),
      CutsetCircuit[ii]? = some gg → linearRow? gg = some rr →
      wireParity d rr = false := by
    intro ii gg rr hg hr
    have hmem := List.mem_of_getElem? hg
    rw [wireParity_diff, wireParity_linearRow_of_sat (hv gg hmem) hr,
      wireParity_linearRow_of_sat (hv' gg hmem) hr]
    simp
  have h1 : d (wire .S2_ca 14) = true := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_ca14_1
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h2 : d (wire .S2_is 15) = true := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_is15_1
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h3 : d (wire .S2_cb 31) = true := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_cb31_1
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h4 : d (wire .S2_lo 15) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_lo15_0
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h5 : d (wire .S2_hi 15) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_hi15_0
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h6 : d (wire .S2_lo 32) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_lo32_0
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h7 : (d (wire .S2_ca 15) ^^ d (wire .S2_cb 32)) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 2) hgates hassRev _ _ _ g2Rev_ca15_eq_cb32
    simpa [wireParity_xor, wireParity_bitOfWire, d, v, v'] using h
  exact g2g7_q4_of_reverse_facts o g 2 h1 h2 h3 h4 h5 h6 h7

theorem G7_implies_q4 (o : Output) (g : W40)
    (hG7 : G o g (7 : Fin 10) = true) : q4Bit g = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom (7 : Fin 10))
  let d := diffVal v v'
  have hassRev := g2g7_rev_ass_holds (7 : Fin 10) o g hG7
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom (7 : Fin 10))
  have hgates : ∀ (ii : Nat) (gg : Gate) (rr : BitVec 768),
      CutsetCircuit[ii]? = some gg → linearRow? gg = some rr →
      wireParity d rr = false := by
    intro ii gg rr hg hr
    have hmem := List.mem_of_getElem? hg
    rw [wireParity_diff, wireParity_linearRow_of_sat (hv gg hmem) hr,
      wireParity_linearRow_of_sat (hv' gg hmem) hr]
    simp
  have h1 : d (wire .S2_ca 14) = true := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_ca14_1
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h2 : d (wire .S2_is 15) = true := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_is15_1
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h3 : d (wire .S2_cb 31) = true := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_cb31_1
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h4 : d (wire .S2_lo 15) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_lo15_0
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h5 : d (wire .S2_hi 15) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_hi15_0
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h6 : d (wire .S2_lo 32) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_lo32_0
    simpa [wireParity_bitOfWire, d, v, v'] using h
  have h7 : (d (wire .S2_ca 15) ^^ d (wire .S2_cb 32)) = false := by
    have h := refsOK_sound d CutsetCircuit (g2g7RevAss 7) hgates hassRev _ _ _ g7Rev_ca15_eq_cb32
    simpa [wireParity_xor, wireParity_bitOfWire, d, v, v'] using h
  exact g2g7_q4_of_reverse_facts o g 7 h1 h2 h3 h4 h5 h6 h7

end XSinV.Opt.KActivityKernel.G2G7
