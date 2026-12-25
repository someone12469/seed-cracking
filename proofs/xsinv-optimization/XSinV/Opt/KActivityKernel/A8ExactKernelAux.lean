import XSinV.Opt.KActivityKernel.A8CoverSem
import XSinV.Opt.KActivityKernel.G6ExactKernel

/-!
# Auxiliary lemmas for the kernel-only atom-8 proof

Linear (XOR) gate identities are checked with `Circuit.GF2.checkGates`
(gate-index linear-combination certificates).  The majority-gate membership
facts and the two baseline identities are proved here; the main argument is
in `A8ExactKernel.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem a8_val'_eq_xor {v v' : Valuation} {w : Wire} {b : Bool}
    (h : diffVal v v' w = b) : v' w = (v w ^^ b) := by
  unfold diffVal at h
  rw [← h]
  simp

theorem a8_bool_eq_of_xor_eq_false' {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The XOR of the `bitOfWire` rows of a wire list. -/
def a8BitList (ws : List Wire) : BitVec 768 :=
  ws.foldl (fun m w => m ^^^ bitOfWire w) 0#768

theorem wireParity_a8BitList (v : Valuation) (ws : List Wire) :
    wireParity v (a8BitList ws) = XSinV.GF2.xorFold (fun w => v w) ws := by
  unfold a8BitList
  rw [wireParity_bitsRow]
  rw [XSinV.GF2.foldl_xor]
  simp

theorem a8_eq_of_xorFold_cons_false {α : Type} {f : α → Bool} {a : α} {l : List α}
    (h : XSinV.GF2.xorFold f (a :: l) = false) : f a = XSinV.GF2.xorFold f l := by
  rw [XSinV.GF2.xorFold_cons] at h
  exact a8_bool_eq_of_xor_eq_false' h

theorem checkGates_wireParity {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    {target : BitVec 768} {idxs : List Nat}
    (hc : checkGates CutsetCircuit target idxs = true) :
    wireParity v target = false := by
  apply checkGates_sound hc
  intro i g r hg hr _
  exact wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr

/-! ### Gate membership facts -/

theorem a8_gate38_mem :
    (⟨wire .S1_cb ⟨30, by decide⟩,
        .maj (wire .S1_cb ⟨29, by decide⟩) (wire .S1_is ⟨13, by decide⟩)
          (wire .S1_lo ⟨30, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem a8_gate43_mem :
    (⟨wire .S1_cb ⟨31, by decide⟩,
        .maj (wire .S1_cb ⟨30, by decide⟩) (wire .S1_is ⟨14, by decide⟩)
          (wire .S1_lo ⟨31, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem a8_gate48_mem :
    (⟨wire .S1_cb ⟨32, by decide⟩,
        .maj (wire .S1_cb ⟨31, by decide⟩) (wire .S1_is ⟨15, by decide⟩)
          (wire .S1_lo ⟨32, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by decide

theorem a8_gate76_mem :
    (⟨wire .S1_ca ⟨15, by decide⟩,
        .maj (wire .S1_ca ⟨14, by decide⟩) (wire .S1_hi ⟨15, by decide⟩)
          (wire .S1_lo ⟨15, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by decide

/-! ### Baseline linear identities via gate-index GF(2) certificates -/

theorem a8_base_lo31 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_lo 31) =
      (v (wire .S1_is 14) ^^ (v (wire .S1_out 31) ^^ v (wire .S1_cb 30))) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_lo 31, wire .S1_is 14, wire .S1_out 31, wire .S1_cb 30])
      [39] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_base_hi32 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_hi 32) =
      (v (wire .S1_cb 31) ^^
        (v (wire .S2_hi 60) ^^
          (v (wire .S2_hi 43) ^^ (v (wire .S1_out 32) ^^ v (wire .S1_ca 14))))) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_hi 32, wire .S1_cb 31, wire .S2_hi 60, wire .S2_hi 43,
        wire .S1_out 32, wire .S1_ca 14])
      [9, 44, 45] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_base_lo32 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_lo 32) =
      (v (wire .S1_cb 31) ^^
        (v (wire .S1_out 32) ^^ (v (wire .S2_hi 43) ^^ v (wire .S1_ca 14)))) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_lo 32, wire .S1_cb 31, wire .S1_out 32,
        wire .S2_hi 43, wire .S1_ca 14])
      [9, 44] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_base_lo15 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_lo 15) =
      (v (wire .S2_hi 43) ^^
        (v (wire .S2_hi 45) ^^
          (v (wire .S2_out 17) ^^
            (v (wire .S1_ca 14) ^^
              (v (wire .S1_cb 31) ^^
                (v (wire .S2_hi 0) ^^
                  (v (wire .S2_cb 16) ^^
                    (v (wire .S1_out 32) ^^ v (wire .S1_is 0))))))))) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_lo 15, wire .S2_hi 43, wire .S2_hi 45, wire .S2_out 17,
        wire .S1_ca 14, wire .S1_cb 31, wire .S2_hi 0, wire .S2_cb 16,
        wire .S1_out 32, wire .S1_is 0])
      [0, 9, 44, 46, 71, 72, 73] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_base_hi15 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_hi 15) =
      (v (wire .S2_out 17) ^^
        (v (wire .S2_hi 45) ^^
          (v (wire .S1_ca 14) ^^
            (v (wire .S1_cb 31) ^^
              (v (wire .S2_hi 0) ^^
                (v (wire .S2_cb 16) ^^
                  (v (wire .S1_out 32) ^^ v (wire .S1_is 0)))))))) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_hi 15, wire .S2_out 17, wire .S2_hi 45, wire .S1_ca 14,
        wire .S1_cb 31, wire .S2_hi 0, wire .S2_cb 16, wire .S1_out 32,
        wire .S1_is 0])
      [0, 9, 44, 46, 71, 72, 73, 74] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_base_lo33 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_lo 33) =
      (v (wire .S1_is 14) ^^
        (v (wire .S2_hi 16) ^^
          (v (wire .S1_ca 15) ^^
            (v (wire .S2_out 33) ^^
              (v (wire .S1_cb 30) ^^
                (v (wire .S2_ca 15) ^^
                  (v (wire .S1_cb 32) ^^
                    (v (wire .S1_out 33) ^^
                      (v (wire .S2_lo 33) ^^
                        (v (wire .S2_cb 32) ^^ v (wire .S1_out 31))))))))))) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_lo 33, wire .S1_is 14, wire .S2_hi 16, wire .S1_ca 15,
        wire .S2_out 33, wire .S1_cb 30, wire .S2_ca 15, wire .S1_cb 32,
        wire .S1_out 33, wire .S2_lo 33, wire .S2_cb 32, wire .S1_out 31])
      [39, 65, 66, 67, 77, 78] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_base_is13 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_is 13) =
      (v (wire .S1_ca 12) ^^ v (wire .S2_hi 41)) := by
  have hc : checkGates CutsetCircuit
      (a8BitList [wire .S1_is 13, wire .S1_ca 12, wire .S2_hi 41])
      [10] = true := by decide
  have h := checkGates_wireParity hv hc
  rw [wireParity_a8BitList] at h
  have e := a8_eq_of_xorFold_cons_false h
  simpa [XSinV.GF2.xorFold_cons] using e

theorem a8_xor_cancel_tail (A B C U : Bool) :
    ((A ^^ (B ^^ (C ^^ U))) ^^ (C ^^ (B ^^ U))) = A := by
  cases A <;> cases B <;> cases C <;> cases U <;> rfl

theorem a8_base_lo15_hi15 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 15) ^^ v (wire .S1_hi 15)) = v (wire .S2_hi 43) := by
  rw [a8_base_lo15 v hv, a8_base_hi15 v hv]
  let U : Bool := v (wire .S1_ca 14) ^^
    (v (wire .S1_cb 31) ^^
      (v (wire .S2_hi 0) ^^
        (v (wire .S2_cb 16) ^^ (v (wire .S1_out 32) ^^ v (wire .S1_is 0)))))
  change ((v (wire .S2_hi 43) ^^
      (v (wire .S2_hi 45) ^^ (v (wire .S2_out 17) ^^ U))) ^^
      (v (wire .S2_out 17) ^^ (v (wire .S2_hi 45) ^^ U))) = (v (wire .S2_hi 43))
  exact a8_xor_cancel_tail _ _ _ U

theorem a8_base_cb31_lo32 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_cb 31) ^^ v (wire .S1_lo 32)) =
      (v (wire .S1_out 32) ^^ (v (wire .S2_hi 43) ^^ v (wire .S1_ca 14))) := by
  rw [a8_base_lo32 v hv]
  cases v (wire .S1_cb 31) <;> cases v (wire .S1_out 32) <;>
    cases v (wire .S2_hi 43) <;> cases v (wire .S1_ca 14) <;> rfl

/-! ### Guess-pin membership facts for the C=0 branch -/

theorem a8_pin16_mem :
    (⟨⟨16, by decide⟩, wire .S2_hi 41⟩ : GuessPin) ∈ guessPins := by decide
theorem a8_pin24_mem :
    (⟨⟨24, by decide⟩, wire .S1_ca 12⟩ : GuessPin) ∈ guessPins := by decide
theorem a8_pin31_mem :
    (⟨⟨31, by decide⟩, wire .S1_is 14⟩ : GuessPin) ∈ guessPins := by decide

end XSinV.Opt.KActivityKernel
