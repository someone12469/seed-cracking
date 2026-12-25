import XSinV.Opt.KActivityKernel.G2G7C2
import XSinV.Opt.KActivityKernel.G2G7Lockstep

/-!
# Coverage of the 18 C2 branches

The first zero of the S2 carry-advance sequence selects one of the
certificates in `G2G7BranchData`.  The S2 locked-pair lemmas propagate
the invariant needed for the atom-7 prefix.  This yields the C2
sufficiency statement `q4 = 1 → G2 ∨ G7`.
-/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000
set_option linter.unusedSimpArgs false

/-- `q4` is the baseline parity `S2_ca[14] ^ S2_cb[31]`. -/
theorem q4_to_I14 (o : Output) (g : W40) (hq4 : q4Bit g = true) :
    ((evalCircuit o g (wire .S2_ca 14) ^^
      evalCircuit o g (wire .S2_cb 31)) = true) := by
  have hp34 : (⟨⟨34, by decide⟩, wire .S2_ca 14⟩ : GuessPin) ∈ guessPins := by decide
  have hp38 : (⟨⟨38, by decide⟩, wire .S2_cb 31⟩ : GuessPin) ∈ guessPins := by decide
  have h34 := evalCircuit_guessPin o g _ hp34
  have h38 := evalCircuit_guessPin o g _ hp38
  have hq : (g.getLsbD 34 ^^ g.getLsbD 38) = true := by
    simpa [q4Bit, bitParity] using hq4
  rw [← h34, ← h38] at hq
  exact hq

theorem G2_or_G7_of_q4 (o : Output) (g : W40) (hq4 : q4Bit g = true) :
    G o g (2 : Fin 10) = true ∨ G o g (7 : Fin 10) = true := by
  let v := evalCircuit o g
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hI14 : (v (wire .S2_ca 14) ^^ v (wire .S2_cb 31)) = true := by
    simpa [v] using q4_to_I14 o g hq4

  cases hT14 : (v (wire .S2_ca 14) ^^ v (wire .S2_is 15)) with
  | false =>
    have hG : G o g (2 : Fin 10) = true := by
      exact G_of_branch o g (2 : Fin 10) g2Branch14
        (g2g7BranchOK_of_mem (by decide))
        (c2ExternalOK_of_mem (by decide))
        (by decide)
        (by
          intro j hj
          have hjlen : j < 3 := by simpa [g2Branch14] using hj
          have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hcase with rfl | rfl | rfl
          all_goals simp [g2Branch14, wireParity_xor, wireParity_bitOfWire, v, hI14, hT14])
    exact Or.inl hG
  | true =>
    have hI15 : (v (wire .S2_ca 15) ^^ v (wire .S2_cb 32)) = true :=
      s2Lockstep14 v hv hI14 hT14
    cases hT15 : (v (wire .S2_ca 15) ^^ v (wire .S2_is 16)) with
    | false =>
      have hG : G o g (2 : Fin 10) = true := by
        exact G_of_branch o g (2 : Fin 10) g2Branch15
          (g2g7BranchOK_of_mem (by decide))
          (c2ExternalOK_of_mem (by decide))
          (by decide)
          (by
            intro j hj
            have hjlen : j < 5 := by simpa [g2Branch15] using hj
            have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hcase with rfl | rfl | rfl | rfl | rfl
            all_goals simp [g2Branch15, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hT14, hT15])
      exact Or.inl hG
    | true =>
      have hI16 : (v (wire .S2_ca 16) ^^ v (wire .S2_cb 33)) = true :=
        s2Lockstep15 v hv hI15 hT15
      cases hT16 : (v (wire .S2_ca 16) ^^ v (wire .S2_is 17)) with
      | false =>
        have hG : G o g (2 : Fin 10) = true := by
          exact G_of_branch o g (2 : Fin 10) g2Branch16
            (g2g7BranchOK_of_mem (by decide))
            (c2ExternalOK_of_mem (by decide))
            (by decide)
            (by
              intro j hj
              have hjlen : j < 7 := by simpa [g2Branch16] using hj
              have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
              rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals simp [g2Branch16, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hT14, hT15, hT16])
        exact Or.inl hG
      | true =>
        have hI17 : (v (wire .S2_ca 17) ^^ v (wire .S2_cb 34)) = true :=
          s2Lockstep16 v hv hI16 hT16
        cases hT17 : (v (wire .S2_ca 17) ^^ v (wire .S2_is 18)) with
        | false =>
          have hG : G o g (7 : Fin 10) = true := by
            exact G_of_branch o g (7 : Fin 10) g7Branch17
              (g2g7BranchOK_of_mem (by decide))
              (c2ExternalOK_of_mem (by decide))
              (by decide)
              (by
                intro j hj
                have hjlen : j < 9 := by simpa [g7Branch17] using hj
                have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
                rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals simp [g7Branch17, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hT14, hT15, hT16, hT17])
          exact Or.inr hG
        | true =>
          have hI18 : (v (wire .S2_ca 18) ^^ v (wire .S2_cb 35)) = true :=
            s2Lockstep17 v hv hI17 hT17
          cases hT18 : (v (wire .S2_ca 18) ^^ v (wire .S2_is 19)) with
          | false =>
            have hG : G o g (7 : Fin 10) = true := by
              exact G_of_branch o g (7 : Fin 10) g7Branch18
                (g2g7BranchOK_of_mem (by decide))
                (c2ExternalOK_of_mem (by decide))
                (by decide)
                (by
                  intro j hj
                  have hjlen : j < 11 := by simpa [g7Branch18] using hj
                  have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
                  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals simp [g7Branch18, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hT14, hT15, hT16, hT17, hT18])
            exact Or.inr hG
          | true =>
            have hI19 : (v (wire .S2_ca 19) ^^ v (wire .S2_cb 36)) = true :=
              s2Lockstep18 v hv hI18 hT18
            cases hT19 : (v (wire .S2_ca 19) ^^ v (wire .S2_is 20)) with
            | false =>
              have hG : G o g (7 : Fin 10) = true := by
                exact G_of_branch o g (7 : Fin 10) g7Branch19
                  (g2g7BranchOK_of_mem (by decide))
                  (c2ExternalOK_of_mem (by decide))
                  (by decide)
                  (by
                    intro j hj
                    have hjlen : j < 13 := by simpa [g7Branch19] using hj
                    have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
                    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals simp [g7Branch19, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hT14, hT15, hT16, hT17, hT18, hT19])
              exact Or.inr hG
            | true =>
              have hI20 : (v (wire .S2_ca 20) ^^ v (wire .S2_cb 37)) = true :=
                s2Lockstep19 v hv hI19 hT19
              cases hT20 : (v (wire .S2_ca 20) ^^ v (wire .S2_is 21)) with
              | false =>
                have hG : G o g (7 : Fin 10) = true := by
                  exact G_of_branch o g (7 : Fin 10) g7Branch20
                    (g2g7BranchOK_of_mem (by decide))
                    (c2ExternalOK_of_mem (by decide))
                    (by decide)
                    (by
                      intro j hj
                      have hjlen : j < 15 := by simpa [g7Branch20] using hj
                      have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
                      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      all_goals simp [g7Branch20, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hT14, hT15, hT16, hT17, hT18, hT19, hT20])
                exact Or.inr hG
              | true =>
                have hI21 : (v (wire .S2_ca 21) ^^ v (wire .S2_cb 38)) = true :=
                  s2Lockstep20 v hv hI20 hT20
                cases hT21 : (v (wire .S2_ca 21) ^^ v (wire .S2_is 22)) with
                | false =>
                  have hG : G o g (7 : Fin 10) = true := by
                    exact G_of_branch o g (7 : Fin 10) g7Branch21
                      (g2g7BranchOK_of_mem (by decide))
                      (c2ExternalOK_of_mem (by decide))
                      (by decide)
                      (by
                        intro j hj
                        have hjlen : j < 17 := by simpa [g7Branch21] using hj
                        have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
                        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        all_goals simp [g7Branch21, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21])
                  exact Or.inr hG
                | true =>
                  have hI22 : (v (wire .S2_ca 22) ^^ v (wire .S2_cb 39)) = true :=
                    s2Lockstep21 v hv hI21 hT21
                  cases hT22 : (v (wire .S2_ca 22) ^^ v (wire .S2_is 23)) with
                  | false =>
                    have hG : G o g (7 : Fin 10) = true := by
                      exact G_of_branch o g (7 : Fin 10) g7Branch22
                        (g2g7BranchOK_of_mem (by decide))
                        (c2ExternalOK_of_mem (by decide))
                        (by decide)
                        (by
                          intro j hj
                          have hjlen : j < 19 := by simpa [g7Branch22] using hj
                          have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
                          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          all_goals simp [g7Branch22, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22])
                    exact Or.inr hG
                  | true =>
                    have hI23 : (v (wire .S2_ca 23) ^^ v (wire .S2_cb 40)) = true :=
                      s2Lockstep22 v hv hI22 hT22
                    cases hT23 : (v (wire .S2_ca 23) ^^ v (wire .S2_is 24)) with
                    | false =>
                      have hG : G o g (7 : Fin 10) = true := by
                        exact G_of_branch o g (7 : Fin 10) g7Branch23
                          (g2g7BranchOK_of_mem (by decide))
                          (c2ExternalOK_of_mem (by decide))
                          (by decide)
                          (by
                            intro j hj
                            have hjlen : j < 21 := by simpa [g7Branch23] using hj
                            have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by omega
                            rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            all_goals simp [g7Branch23, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23])
                      exact Or.inr hG
                    | true =>
                      cases hT24 : (v (wire .S2_ca 24) ^^ v (wire .S2_is 25)) with
                      | false =>
                        have hG : G o g (7 : Fin 10) = true := by
                          exact G_of_branch o g (7 : Fin 10) g7Branch24
                            (g2g7BranchOK_of_mem (by decide))
                            (c2ExternalOK_of_mem (by decide))
                            (by decide)
                            (by
                              intro j hj
                              have hjlen : j < 22 := by simpa [g7Branch24] using hj
                              have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
                              rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              all_goals simp [g7Branch24, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24])
                        exact Or.inr hG
                      | true =>
                        cases hT25 : (v (wire .S2_ca 25) ^^ v (wire .S2_is 26)) with
                        | false =>
                          have hG : G o g (7 : Fin 10) = true := by
                            exact G_of_branch o g (7 : Fin 10) g7Branch25
                              (g2g7BranchOK_of_mem (by decide))
                              (c2ExternalOK_of_mem (by decide))
                              (by decide)
                              (by
                                intro j hj
                                have hjlen : j < 23 := by simpa [g7Branch25] using hj
                                have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by omega
                                rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                all_goals simp [g7Branch25, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25])
                          exact Or.inr hG
                        | true =>
                          cases hT26 : (v (wire .S2_ca 26) ^^ v (wire .S2_is 27)) with
                          | false =>
                            have hG : G o g (7 : Fin 10) = true := by
                              exact G_of_branch o g (7 : Fin 10) g7Branch26
                                (g2g7BranchOK_of_mem (by decide))
                                (c2ExternalOK_of_mem (by decide))
                                (by decide)
                                (by
                                  intro j hj
                                  have hjlen : j < 24 := by simpa [g7Branch26] using hj
                                  have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
                                  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  all_goals simp [g7Branch26, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25, hT26])
                            exact Or.inr hG
                          | true =>
                            cases hT27 : (v (wire .S2_ca 27) ^^ v (wire .S2_is 28)) with
                            | false =>
                              have hG : G o g (7 : Fin 10) = true := by
                                exact G_of_branch o g (7 : Fin 10) g7Branch27
                                  (g2g7BranchOK_of_mem (by decide))
                                  (c2ExternalOK_of_mem (by decide))
                                  (by decide)
                                  (by
                                    intro j hj
                                    have hjlen : j < 25 := by simpa [g7Branch27] using hj
                                    have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
                                    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                    all_goals simp [g7Branch27, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25, hT26, hT27])
                              exact Or.inr hG
                            | true =>
                              cases hT28 : (v (wire .S2_ca 28) ^^ v (wire .S2_is 29)) with
                              | false =>
                                have hG : G o g (7 : Fin 10) = true := by
                                  exact G_of_branch o g (7 : Fin 10) g7Branch28
                                    (g2g7BranchOK_of_mem (by decide))
                                    (c2ExternalOK_of_mem (by decide))
                                    (by decide)
                                    (by
                                      intro j hj
                                      have hjlen : j < 26 := by simpa [g7Branch28] using hj
                                      have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 := by omega
                                      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                      all_goals simp [g7Branch28, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25, hT26, hT27, hT28])
                                exact Or.inr hG
                              | true =>
                                cases hT29 : (v (wire .S2_ca 29) ^^ v (wire .S2_is 30)) with
                                | false =>
                                  have hG : G o g (7 : Fin 10) = true := by
                                    exact G_of_branch o g (7 : Fin 10) g7Branch29
                                      (g2g7BranchOK_of_mem (by decide))
                                      (c2ExternalOK_of_mem (by decide))
                                      (by decide)
                                      (by
                                        intro j hj
                                        have hjlen : j < 27 := by simpa [g7Branch29] using hj
                                        have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
                                        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                        all_goals simp [g7Branch29, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25, hT26, hT27, hT28, hT29])
                                  exact Or.inr hG
                                | true =>
                                  cases hT30 : (v (wire .S2_ca 30) ^^ v (wire .S2_is 31)) with
                                  | false =>
                                    have hG : G o g (7 : Fin 10) = true := by
                                      exact G_of_branch o g (7 : Fin 10) g7Branch30
                                        (g2g7BranchOK_of_mem (by decide))
                                        (c2ExternalOK_of_mem (by decide))
                                        (by decide)
                                        (by
                                          intro j hj
                                          have hjlen : j < 28 := by simpa [g7Branch30] using hj
                                          have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 := by omega
                                          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          all_goals simp [g7Branch30, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25, hT26, hT27, hT28, hT29, hT30])
                                    exact Or.inr hG
                                  | true =>
                                    have hG : G o g (7 : Fin 10) = true := by
                                      exact G_of_branch o g (7 : Fin 10) g7Branch31
                                        (g2g7BranchOK_of_mem (by decide))
                                        (c2ExternalOK_of_mem (by decide))
                                        (by decide)
                                        (by
                                          intro j hj
                                          have hjlen : j < 28 := by simpa [g7Branch31] using hj
                                          have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 := by omega
                                          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          all_goals simp [g7Branch31, wireParity_xor, wireParity_bitOfWire, v, hI14, hI15, hI16, hI17, hI18, hI19, hI20, hI21, hI22, hI23, hT14, hT15, hT16, hT17, hT18, hT19, hT20, hT21, hT22, hT23, hT24, hT25, hT26, hT27, hT28, hT29, hT30])
                                    exact Or.inr hG

end XSinV.Opt.KActivityKernel.G2G7
