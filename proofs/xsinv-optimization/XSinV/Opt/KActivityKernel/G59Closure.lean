import XSinV.Opt.KActivityKernel.G59BasicData
import XSinV.Opt.KActivityKernel.G6ClosureSem

/-!
# Soundness of the compact difference closures for atoms 5 and 9

This file validates the small no-cover GF(2)+zero-propagation certificates in
`G59BasicData.lean`.  It only proves the handful of fixed difference values
needed by the hand structural argument for `G5` and `G9`.  Every literal check
is a kernel `decide`; no native axiom is used.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

/-- Pin-fact validator specialized to an arbitrary atom. -/
def pinFactOKG59 (atom : W40) (f : ClosureFact) : Bool :=
  match guessPins[f.aux]? with
  | none => false
  | some p =>
      (f.cons == (atom.getLsbD p.bit.val)) && (f.row == bitOfWire p.wire)

theorem pinFactOKG59_sem {atom : W40} {v v' : Valuation} {g : W40}
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom).getLsbD p.bit.val)
    {f : ClosureFact} (hf : pinFactOKG59 atom f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold pinFactOKG59 at hf
  cases hg : guessPins[f.aux]? with
  | none => simp [hg] at hf
  | some p =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨hcons, hrow⟩ := hf
      have hmem : p ∈ guessPins := List.mem_of_getElem? hg
      have hxor : (g ^^^ atom).getLsbD p.bit.val =
          (g.getLsbD p.bit.val ^^ atom.getLsbD p.bit.val) :=
        BitVec.getLsbD_xor ..
      rw [hrow, wireParity_bitOfWire]
      unfold diffVal
      rw [hp p hmem, hp' p hmem, hxor, hcons]
      cases g.getLsbD p.bit.val <;> cases atom.getLsbD p.bit.val <;> rfl

/-- Validator for the basic (cover-free) closure facts. -/
def validBasic (atom : W40) (facts : List ClosureFact) (f : ClosureFact) : Bool :=
  if f.tag = 0 then gateFactOK f
  else if f.tag = 1 then outFactOK f
  else if f.tag = 2 then pinFactOKG59 atom f
  else if f.tag = 4 then propFactOK facts f
  else false

/-- Order check for the basic closure facts. -/
def basicOrderCheck (facts : List ClosureFact) : Bool :=
  (List.range facts.length).all (fun i =>
    match facts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

/-- A chunked kernel `decide` predicate over one atom's basic facts. -/
def basicChunkOK (atom : W40) (facts : List ClosureFact) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun j =>
    match facts[lo + j]? with
    | some f => validBasic atom facts f
    | none => false)

set_option maxRecDepth 1000000 in
theorem g5BasicChunk0 : basicChunkOK (atom 5) g5BasicFacts 0 32 = true := by decide
set_option maxRecDepth 1000000 in
theorem g5BasicChunk1 : basicChunkOK (atom 5) g5BasicFacts 32 64 = true := by decide
set_option maxRecDepth 1000000 in
theorem g5BasicChunk2 : basicChunkOK (atom 5) g5BasicFacts 64 93 = true := by decide
set_option maxRecDepth 1000000 in
theorem g9BasicChunk0 : basicChunkOK (atom 9) g9BasicFacts 0 32 = true := by decide
set_option maxRecDepth 1000000 in
theorem g9BasicChunk1 : basicChunkOK (atom 9) g9BasicFacts 32 64 = true := by decide
set_option maxRecDepth 1000000 in
theorem g9BasicChunk2 : basicChunkOK (atom 9) g9BasicFacts 64 93 = true := by decide

theorem basicValid_of_chunkOK {atom : W40} {facts : List ClosureFact}
    {lo hi i : Nat}
    (hc : basicChunkOK atom facts lo hi = true) (hlo : lo ≤ i) (hhi : i < hi)
    (hN : i < facts.length) :
    validBasic atom facts facts[i] = true := by
  unfold basicChunkOK at hc
  rw [List.all_eq_true] at hc
  have h := hc (i - lo) (List.mem_range.mpr (by omega))
  have h1 : lo + (i - lo) = i := by omega
  rw [h1] at h
  rw [List.getElem?_eq_getElem hN] at h
  simpa using h

theorem g5BasicAll_valid : g5BasicFacts.all (validBasic (atom 5) g5BasicFacts) = true := by
  rw [List.all_eq_true]
  intro f hf
  rw [List.mem_iff_getElem] at hf
  rcases hf with ⟨i, hi, rfl⟩
  have hlen : g5BasicFacts.length = 93 := by decide
  have hi93 : i < 93 := by rw [← hlen]; exact hi
  by_cases h1 : i < 32
  · exact basicValid_of_chunkOK g5BasicChunk0 (by omega) h1 hi
  · by_cases h2 : i < 64
    · exact basicValid_of_chunkOK g5BasicChunk1 (by omega) h2 hi
    · exact basicValid_of_chunkOK g5BasicChunk2 (by omega) hi93 hi

theorem g9BasicAll_valid : g9BasicFacts.all (validBasic (atom 9) g9BasicFacts) = true := by
  rw [List.all_eq_true]
  intro f hf
  rw [List.mem_iff_getElem] at hf
  rcases hf with ⟨i, hi, rfl⟩
  have hlen : g9BasicFacts.length = 93 := by decide
  have hi93 : i < 93 := by rw [← hlen]; exact hi
  by_cases h1 : i < 32
  · exact basicValid_of_chunkOK g9BasicChunk0 (by omega) h1 hi
  · by_cases h2 : i < 64
    · exact basicValid_of_chunkOK g9BasicChunk1 (by omega) h2 hi
    · exact basicValid_of_chunkOK g9BasicChunk2 (by omega) hi93 hi

set_option maxRecDepth 1000000 in
theorem g5BasicOrderOK : basicOrderCheck g5BasicFacts = true := by decide
set_option maxRecDepth 1000000 in
theorem g9BasicOrderOK : basicOrderCheck g9BasicFacts = true := by decide

/-- Strong-induction semantics of all facts in a basic certificate. -/
theorem basic_facts_hold (atom : W40) (facts : List ClosureFact)
    (hvalid : facts.all (validBasic atom facts) = true)
    (horder : basicOrderCheck facts = true)
    (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i)) :
    ∀ i (hi : i < facts.length),
      wireParity (diffVal v v') facts[i].row = facts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := facts[i]
    have hfi : validBasic atom facts f = true := by
      have h := (List.all_eq_true.mp hvalid) (facts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : validBasic atom facts f = true := hfi
    unfold validBasic at hfival
    by_cases h0 : f.tag = 0
    · have hg : gateFactOK f = true := by simpa [h0] using hfival
      exact gateFact_sem hv hv' hg
    · by_cases h1 : f.tag = 1
      · have hg : outFactOK f = true := by simpa [h0, h1] using hfival
        exact outFact_sem ho1 ho2 hg
      · by_cases h2 : f.tag = 2
        · have hg : pinFactOKG59 atom f = true := by
            simpa [h0, h1, h2] using hfival
          exact pinFactOKG59_sem hp hp' hg
        · by_cases h4 : f.tag = 4
          · have hprop : propFactOK facts f = true := by
              simpa [h0, h1, h2, h4] using hfival
            unfold propFactOK at hprop
            cases hconsf : f.cons with
            | true => simp [hconsf] at hprop
            | false =>
              simp only [hconsf, Bool.false_eq_true, if_false] at hprop
              cases hget : CutsetCircuit[f.aux]? with
              | none => simp [hget] at hprop
              | some gt =>
                  simp only [hget] at hprop
                  have hord := horder
                  unfold basicOrderCheck at hord
                  rw [List.all_eq_true] at hord
                  have hordi := hord i (List.mem_range.mpr hi)
                  have hgeti : facts[i]? = some f := List.getElem?_eq_getElem hi
                  rw [hgeti] at hordi
                  simp only [Bool.and_eq_true] at hordi
                  obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                  have hb0 : ∀ j ∈ f.s0, j < i :=
                    fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                  have hb1 : ∀ j ∈ f.s1, j < i :=
                    fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                  have hb2 : ∀ j ∈ f.s2, j < i :=
                    fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                  have hr0 : ∀ j (hj : j < facts.length), j ∈ f.s0 →
                      wireParity (diffVal v v') facts[j].row = facts[j].cons := by
                    intro j hj hmem
                    exact ih j (hb0 j hmem) (by omega)
                  have hr1 : ∀ j (hj : j < facts.length), j ∈ f.s1 →
                      wireParity (diffVal v v') facts[j].row = facts[j].cons := by
                    intro j hj hmem
                    exact ih j (hb1 j hmem) (by omega)
                  have hr2 : ∀ j (hj : j < facts.length), j ∈ f.s2 →
                      wireParity (diffVal v v') facts[j].row = facts[j].cons := by
                    intro j hj hmem
                    exact ih j (hb2 j hmem) (by omega)
                  have hgh : gt ∈ CutsetCircuit := List.mem_of_getElem? hget
                  cases hop : gt.op with
                  | xor xs => simp [hop] at hprop
                  | copy x => simp [hop] at hprop
                  | maj a b c =>
                      rw [hop] at hprop
                      rw [Bool.and_eq_true] at hprop
                      obtain ⟨hrow, hrest⟩ := hprop
                      rw [beq_iff_eq] at hrow
                      rw [Bool.and_eq_true] at hrest
                      obtain ⟨hAB, hC⟩ := hrest
                      rw [Bool.and_eq_true] at hAB
                      obtain ⟨hA, hB⟩ := hAB
                      have hda := supAny_sound (diffVal v v') facts f.s0 f.s1 f.s2
                        (bitOfWire a) hA hr0 hr1 hr2
                      have hdb := supAny_sound (diffVal v v') facts f.s0 f.s1 f.s2
                        (bitOfWire b) hB hr0 hr1 hr2
                      have hdc := supAny_sound (diffVal v v') facts f.s0 f.s1 f.s2
                        (bitOfWire c) hC hr0 hr1 hr2
                      have hva : v a = v' a := eq_of_wireParity_bitOfWire_false hda
                      have hvb : v b = v' b := eq_of_wireParity_bitOfWire_false hdb
                      have hvc : v c = v' c := eq_of_wireParity_bitOfWire_false hdc
                      have hvgl : v gt.lhs = v' gt.lhs := by
                        rw [hv gt hgh, hv' gt hgh, hop]
                        simp [GateOp.eval, hva, hvb, hvc]
                      rw [hrow]
                      rw [wireParity_bitOfWire]
                      unfold diffVal
                      rw [hvgl]
                      simp
                  | band a b =>
                      rw [hop] at hprop
                      rw [Bool.and_eq_true] at hprop
                      obtain ⟨hrow, hrest⟩ := hprop
                      rw [beq_iff_eq] at hrow
                      rw [Bool.and_eq_true] at hrest
                      obtain ⟨hA, hB⟩ := hrest
                      have hda := supAny_sound (diffVal v v') facts f.s0 f.s1 f.s2
                        (bitOfWire a) hA hr0 hr1 hr2
                      have hdb := supAny_sound (diffVal v v') facts f.s0 f.s1 f.s2
                        (bitOfWire b) hB hr0 hr1 hr2
                      have hva : v a = v' a := eq_of_wireParity_bitOfWire_false hda
                      have hvb : v b = v' b := eq_of_wireParity_bitOfWire_false hdb
                      have hvgl : v gt.lhs = v' gt.lhs := by
                        rw [hv gt hgh, hv' gt hgh, hop]
                        simp [GateOp.eval, hva, hvb]
                      rw [hrow]
                      rw [wireParity_bitOfWire]
                      unfold diffVal
                      rw [hvgl]
                      simp
          · simp [h0, h1, h2, h4] at hfival

end XSinV.Opt.KActivityKernel
