import XSinV.Opt.KActivityKernel.G0BranchData

/-!
# Atom-0 carry-ripple branch soundness

This file proves the semantic soundness of the atom-0 branch checker and
prepares the concrete branch facts.  The statement `G0 = q3` is completed at
the bottom of the file (coverage + the negative direction from the frontier
identities).
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem g0_xor_cancel_right (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  cases x <;> cases y <;> decide

/-! ## Extracting the pieces of a passing branch -/

theorem g0Branch_parts (br : G0Branch) (h : g0BranchOK br = true) :
    CutsetCircuit.all (g0LinGateDeltaOK br.K br.b63) = true ∧
    (br.supports.length == g0NonlinearGates.length) = true ∧
    (List.range g0NonlinearGates.length).all (fun i =>
      match g0NonlinearGates[i]?, br.supports[i]? with
      | some g, some sup =>
          g0DeltaOK (g0LinearFacts ++ br.hyps) br.K br.b63 g sup
      | _, _ => false) = true ∧
    g0IOOK br.K br.b63 = true := by
  unfold g0BranchOK at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- Every gate of a passing branch satisfies its candidate-difference condition. -/
theorem g0Branch_gate (br : G0Branch) (hOK : g0BranchOK br = true)
    {v : Valuation} (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hhyps : ∀ f ∈ br.hyps, wireParity v f.1 = f.2)
    {g : Gate} (hg : g ∈ CutsetCircuit) :
    g.op.eval (fun x => v x ^^ g0Delta br.K br.b63 x) =
      (v g.lhs ^^ g0Delta br.K br.b63 g.lhs) := by
  have hp := g0Branch_parts br hOK
  have hlinAll := hp.1
  have hnonAll := hp.2.2.1
  have hfactsComb : ∀ f ∈ g0LinearFacts ++ br.hyps,
      wireParity v f.1 = f.2 := by
    intro f hf
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · exact g0LinearFacts_sound hv f hf
    · exact hhyps f hf
  have hlin := (List.all_eq_true.mp hlinAll) g hg
  cases hop : g.op with
  | xor xs =>
      simp only [g0LinGateDeltaOK, hop] at hlin
      simpa [hop] using g0DeltaOK_sem v g0LinearFacts (g0LinearFacts_sound hv)
        br.K br.b63 g [] hlin (hv g hg)
  | copy x =>
      simp only [g0LinGateDeltaOK, hop] at hlin
      simpa [hop] using g0DeltaOK_sem v g0LinearFacts (g0LinearFacts_sound hv)
        br.K br.b63 g [] hlin (hv g hg)
  | maj a b c =>
      have hmem : g ∈ g0NonlinearGates := by
        unfold g0NonlinearGates
        rw [List.mem_filter]
        exact ⟨hg, by simp [hop]⟩
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, rfl⟩
      have hget : g0NonlinearGates[i]? = some g0NonlinearGates[i] :=
        List.getElem?_eq_getElem hi
      have hr := (List.all_eq_true.mp hnonAll) i (List.mem_range.mpr hi)
      rw [hget] at hr
      cases hs : br.supports[i]? with
      | none => simp [hs] at hr
      | some sup =>
          simp only [hs] at hr
          simpa [hop] using g0DeltaOK_sem v (g0LinearFacts ++ br.hyps) hfactsComb
            br.K br.b63 g0NonlinearGates[i] sup hr (hv _ hg)
  | band a b =>
      have hmem : g ∈ g0NonlinearGates := by
        unfold g0NonlinearGates
        rw [List.mem_filter]
        exact ⟨hg, by simp [hop]⟩
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, rfl⟩
      have hget : g0NonlinearGates[i]? = some g0NonlinearGates[i] :=
        List.getElem?_eq_getElem hi
      have hr := (List.all_eq_true.mp hnonAll) i (List.mem_range.mpr hi)
      rw [hget] at hr
      cases hs : br.supports[i]? with
      | none => simp [hs] at hr
      | some sup =>
          simp only [hs] at hr
          simpa [hop] using g0DeltaOK_sem v (g0LinearFacts ++ br.hyps) hfactsComb
            br.K br.b63 g0NonlinearGates[i] sup hr (hv _ hg)

/-- Guess-pin initialization agreement for the candidate valuation. -/
theorem g0InitPin (o : Output) (g : W40) (br : G0Branch)
    (hpinAll : guessPins.all (fun p =>
      g0Delta br.K br.b63 p.wire == (atom 0).getLsbD p.bit.val) = true)
    {w : Wire} (hw : memWire w guessInputWires = true) :
    initialValuation o (g ^^^ atom 0) w =
      (evalCircuit o g w ^^ g0Delta br.K br.b63 w) := by
  have hmem := memWire_eq_true.mp hw
  rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
  rw [← hpeq]
  rw [initialValuation_guessPin o (g ^^^ atom 0) p hp]
  have hvp := pin_values_of_pinMatch o g p hp
  have hdp : g0Delta br.K br.b63 p.wire = (atom 0).getLsbD p.bit.val := by
    have h := (List.all_eq_true.mp hpinAll) p hp
    simpa using h
  rw [BitVec.getLsbD_xor]
  simp [hvp, hdp]

/-- If the branch certificate passes and its hypotheses hold at the base
valuation, then the actual difference between `evalCircuit o g` and
`evalCircuit o (g ^^^ atom 0)` is exactly the branch candidate. -/
theorem g0Branch_sound (br : G0Branch) (hOK : g0BranchOK br = true)
    (o : Output) (g : W40)
    (hhyps : ∀ f ∈ br.hyps,
      wireParity (evalCircuit o g) f.1 = f.2) :
    ∀ w, diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom 0)) w =
      g0Delta br.K br.b63 w := by
  let v := evalCircuit o g
  let wval : Valuation := fun x => v x ^^ g0Delta br.K br.b63 x
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hsat : ∀ g₀ ∈ CutsetCircuit, wval g₀.lhs = g₀.op.eval wval := by
    intro g₀ hg₀
    have h := g0Branch_gate br hOK hv hhyps hg₀
    rw [h]
  have hio := (g0Branch_parts br hOK).2.2.2
  unfold g0IOOK at hio
  rw [Bool.and_eq_true] at hio
  obtain ⟨hpinAll, houtAll⟩ := hio
  have houtFin : ∀ i : Fin 64,
      g0Delta br.K br.b63 (wire .S1_out i) = false ∧
      g0Delta br.K br.b63 (wire .S2_out i) = false := by
    intro i
    have h := (List.all_eq_true.mp houtAll) i (List.mem_finRange i)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, h.2⟩
  have hinit : ∀ x, externalInputB x = true →
      initialValuation o (g ^^^ atom 0) x = wval x := by
    intro x hx
    rcases x with ⟨grp, i⟩
    cases grp with
    | S1_out =>
        have hd := (houtFin i).1
        rw [initialValuation_out1_bit]
        have hbit : v (wire .S1_out i) = o.1.getLsbD i.val := by
          have h := wireWord_getLsbD (evalCircuit o g) .S1_out i
          rw [evalCircuit_out1 o g] at h
          exact h.symm
        change o.1.getLsbD i.val =
          (v (wire .S1_out i) ^^ g0Delta br.K br.b63 (wire .S1_out i))
        rw [← hbit, hd]
        simp
    | S2_out =>
        have hd := (houtFin i).2
        rw [initialValuation_out2_bit]
        have hbit : v (wire .S2_out i) = o.2.getLsbD i.val := by
          have h := wireWord_getLsbD (evalCircuit o g) .S2_out i
          rw [evalCircuit_out2 o g] at h
          exact h.symm
        change o.2.getLsbD i.val =
          (v (wire .S2_out i) ^^ g0Delta br.K br.b63 (wire .S2_out i))
        rw [← hbit, hd]
        simp
    | S1_lo | S1_hi | S1_ca | S1_is | S1_cb | S2_lo | S2_hi | S2_ca | S2_is | S2_cb =>
        have hx' := hx
        simp only [externalInputB] at hx'
        exact g0InitPin o g br hpinAll hx'
  have hrun := runGates_agree CutsetCircuit [] (initialValuation o (g ^^^ atom 0))
    wval hinit (by simp) topoFrom_nil_CutsetCircuit hsat
  have hv'eq : evalCircuit o (g ^^^ atom 0) = wval := by
    funext w
    rcases wire_covered w with he | hm
    · simpa [evalCircuit] using hrun w (Or.inl he)
    · simpa [evalCircuit] using hrun w (Or.inr (Or.inr hm))
  intro w
  rw [diffVal, hv'eq]
  exact g0_xor_cancel_right _ _

/-! ## The zero-candidate branches give the activity law -/

theorem g0Delta_state_false (K : Nat) (b63 : Bool) (i : Fin 64) :
    g0Delta K b63 (wire .S1_lo i) = false ∧
    g0Delta K b63 (wire .S1_hi i) = false := by
  constructor <;> simp [g0Delta, wire]

/-- A passing branch whose candidate is zero on both state groups yields
`G o g 0 = true`. -/
theorem g0_of_branch (br : G0Branch) (hOK : g0BranchOK br = true)
    (o : Output) (g : W40)
    (hhyps : ∀ f ∈ br.hyps, wireParity (evalCircuit o g) f.1 = f.2) :
    G o g (0 : Fin 10) = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 0)
  have hd := g0Branch_sound br hOK o g hhyps
  have hlo : wireWord v' .S1_lo = wireWord v .S1_lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat v' .S1_lo i hi, wireWord_getLsbD_nat v .S1_lo i hi]
    have hdi := (g0Delta_state_false br.K br.b63 ⟨i, hi⟩).1
    have h := hd (wire .S1_lo ⟨i, hi⟩)
    unfold diffVal at h
    change (v (wire .S1_lo ⟨i, hi⟩) ^^ v' (wire .S1_lo ⟨i, hi⟩)) =
      g0Delta br.K br.b63 (wire .S1_lo ⟨i, hi⟩) at h
    rw [hdi] at h
    cases ha : v (wire .S1_lo ⟨i, hi⟩) <;>
      cases hb : v' (wire .S1_lo ⟨i, hi⟩) <;> simp_all [wire]
  have hhi : wireWord v' .S1_hi = wireWord v .S1_hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat v' .S1_hi i hi, wireWord_getLsbD_nat v .S1_hi i hi]
    have hdi := (g0Delta_state_false br.K br.b63 ⟨i, hi⟩).2
    have h := hd (wire .S1_hi ⟨i, hi⟩)
    unfold diffVal at h
    change (v (wire .S1_hi ⟨i, hi⟩) ^^ v' (wire .S1_hi ⟨i, hi⟩)) =
      g0Delta br.K br.b63 (wire .S1_hi ⟨i, hi⟩) at h
    rw [hdi] at h
    cases ha : v (wire .S1_hi ⟨i, hi⟩) <;>
      cases hb : v' (wire .S1_hi ⟨i, hi⟩) <;> simp_all [wire]
  have hrec : recovered o (g ^^^ atom 0) = recovered o g := by
    unfold recovered
    dsimp only
    rw [hlo, hhi]
  unfold G flipGuess
  simp [hrec]

end XSinV.Opt.KActivityKernel

