import XSinV.Opt.KActivityKernel.G1BranchData
import XSinV.Opt.KActivityKernel.G1BranchSem

/-! # Atom-1 branch assumption holders

These theorems turn the semantically derived branch hypotheses into the
individual entries of each generated assumption list. -/

namespace XSinV.Opt.KActivityKernel

open XSinV

theorem g1Cert14_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = false)
    : ∀ j (hj : j < g1Cert14.ass.length),
        wireParity v (g1Cert14.ass[j].row) = g1Cert14.ass[j].cons := by
  intro j hj
  simp only [g1Cert14] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert14] using h0
  · simpa [g1Cert14] using h1
  · simpa [g1Cert14] using h2
  · simpa [g1Cert14] using h3
  · simpa [g1Cert14] using h4
  · simpa [g1Cert14] using h5
  · simpa [g1Cert14] using h6

theorem g1Cert15_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = false)
    : ∀ j (hj : j < g1Cert15.ass.length),
        wireParity v (g1Cert15.ass[j].row) = g1Cert15.ass[j].cons := by
  intro j hj
  simp only [g1Cert15] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert15] using h0
  · simpa [g1Cert15] using h1
  · simpa [g1Cert15] using h2
  · simpa [g1Cert15] using h3
  · simpa [g1Cert15] using h4
  · simpa [g1Cert15] using h5
  · simpa [g1Cert15] using h6
  · simpa [g1Cert15] using h7
  · simpa [g1Cert15] using h8

theorem g1Cert16_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = false)
    : ∀ j (hj : j < g1Cert16.ass.length),
        wireParity v (g1Cert16.ass[j].row) = g1Cert16.ass[j].cons := by
  intro j hj
  simp only [g1Cert16] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert16] using h0
  · simpa [g1Cert16] using h1
  · simpa [g1Cert16] using h2
  · simpa [g1Cert16] using h3
  · simpa [g1Cert16] using h4
  · simpa [g1Cert16] using h5
  · simpa [g1Cert16] using h6
  · simpa [g1Cert16] using h7
  · simpa [g1Cert16] using h8
  · simpa [g1Cert16] using h9
  · simpa [g1Cert16] using h10

theorem g1Cert17_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = false)
    : ∀ j (hj : j < g1Cert17.ass.length),
        wireParity v (g1Cert17.ass[j].row) = g1Cert17.ass[j].cons := by
  intro j hj
  simp only [g1Cert17] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert17] using h0
  · simpa [g1Cert17] using h1
  · simpa [g1Cert17] using h2
  · simpa [g1Cert17] using h3
  · simpa [g1Cert17] using h4
  · simpa [g1Cert17] using h5
  · simpa [g1Cert17] using h6
  · simpa [g1Cert17] using h7
  · simpa [g1Cert17] using h8
  · simpa [g1Cert17] using h9
  · simpa [g1Cert17] using h10
  · simpa [g1Cert17] using h11
  · simpa [g1Cert17] using h12

theorem g1Cert18_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = false)
    : ∀ j (hj : j < g1Cert18.ass.length),
        wireParity v (g1Cert18.ass[j].row) = g1Cert18.ass[j].cons := by
  intro j hj
  simp only [g1Cert18] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert18] using h0
  · simpa [g1Cert18] using h1
  · simpa [g1Cert18] using h2
  · simpa [g1Cert18] using h3
  · simpa [g1Cert18] using h4
  · simpa [g1Cert18] using h5
  · simpa [g1Cert18] using h6
  · simpa [g1Cert18] using h7
  · simpa [g1Cert18] using h8
  · simpa [g1Cert18] using h9
  · simpa [g1Cert18] using h10
  · simpa [g1Cert18] using h11
  · simpa [g1Cert18] using h12
  · simpa [g1Cert18] using h13
  · simpa [g1Cert18] using h14

theorem g1Cert19_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = false)
    : ∀ j (hj : j < g1Cert19.ass.length),
        wireParity v (g1Cert19.ass[j].row) = g1Cert19.ass[j].cons := by
  intro j hj
  simp only [g1Cert19] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert19] using h0
  · simpa [g1Cert19] using h1
  · simpa [g1Cert19] using h2
  · simpa [g1Cert19] using h3
  · simpa [g1Cert19] using h4
  · simpa [g1Cert19] using h5
  · simpa [g1Cert19] using h6
  · simpa [g1Cert19] using h7
  · simpa [g1Cert19] using h8
  · simpa [g1Cert19] using h9
  · simpa [g1Cert19] using h10
  · simpa [g1Cert19] using h11
  · simpa [g1Cert19] using h12
  · simpa [g1Cert19] using h13
  · simpa [g1Cert19] using h14
  · simpa [g1Cert19] using h15
  · simpa [g1Cert19] using h16

theorem g1Cert20_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = false)
    : ∀ j (hj : j < g1Cert20.ass.length),
        wireParity v (g1Cert20.ass[j].row) = g1Cert20.ass[j].cons := by
  intro j hj
  simp only [g1Cert20] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert20] using h0
  · simpa [g1Cert20] using h1
  · simpa [g1Cert20] using h2
  · simpa [g1Cert20] using h3
  · simpa [g1Cert20] using h4
  · simpa [g1Cert20] using h5
  · simpa [g1Cert20] using h6
  · simpa [g1Cert20] using h7
  · simpa [g1Cert20] using h8
  · simpa [g1Cert20] using h9
  · simpa [g1Cert20] using h10
  · simpa [g1Cert20] using h11
  · simpa [g1Cert20] using h12
  · simpa [g1Cert20] using h13
  · simpa [g1Cert20] using h14
  · simpa [g1Cert20] using h15
  · simpa [g1Cert20] using h16
  · simpa [g1Cert20] using h17
  · simpa [g1Cert20] using h18

theorem g1Cert21_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = false)
    : ∀ j (hj : j < g1Cert21.ass.length),
        wireParity v (g1Cert21.ass[j].row) = g1Cert21.ass[j].cons := by
  intro j hj
  simp only [g1Cert21] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert21] using h0
  · simpa [g1Cert21] using h1
  · simpa [g1Cert21] using h2
  · simpa [g1Cert21] using h3
  · simpa [g1Cert21] using h4
  · simpa [g1Cert21] using h5
  · simpa [g1Cert21] using h6
  · simpa [g1Cert21] using h7
  · simpa [g1Cert21] using h8
  · simpa [g1Cert21] using h9
  · simpa [g1Cert21] using h10
  · simpa [g1Cert21] using h11
  · simpa [g1Cert21] using h12
  · simpa [g1Cert21] using h13
  · simpa [g1Cert21] using h14
  · simpa [g1Cert21] using h15
  · simpa [g1Cert21] using h16
  · simpa [g1Cert21] using h17
  · simpa [g1Cert21] using h18
  · simpa [g1Cert21] using h19
  · simpa [g1Cert21] using h20

theorem g1Cert22_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = false)
    : ∀ j (hj : j < g1Cert22.ass.length),
        wireParity v (g1Cert22.ass[j].row) = g1Cert22.ass[j].cons := by
  intro j hj
  simp only [g1Cert22] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert22] using h0
  · simpa [g1Cert22] using h1
  · simpa [g1Cert22] using h2
  · simpa [g1Cert22] using h3
  · simpa [g1Cert22] using h4
  · simpa [g1Cert22] using h5
  · simpa [g1Cert22] using h6
  · simpa [g1Cert22] using h7
  · simpa [g1Cert22] using h8
  · simpa [g1Cert22] using h9
  · simpa [g1Cert22] using h10
  · simpa [g1Cert22] using h11
  · simpa [g1Cert22] using h12
  · simpa [g1Cert22] using h13
  · simpa [g1Cert22] using h14
  · simpa [g1Cert22] using h15
  · simpa [g1Cert22] using h16
  · simpa [g1Cert22] using h17
  · simpa [g1Cert22] using h18
  · simpa [g1Cert22] using h19
  · simpa [g1Cert22] using h20
  · simpa [g1Cert22] using h21
  · simpa [g1Cert22] using h22

theorem g1Cert23_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_cb 40))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h23 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = true)
    (h24 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_is 24))) = false)
    : ∀ j (hj : j < g1Cert23.ass.length),
        wireParity v (g1Cert23.ass[j].row) = g1Cert23.ass[j].cons := by
  intro j hj
  simp only [g1Cert23] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert23] using h0
  · simpa [g1Cert23] using h1
  · simpa [g1Cert23] using h2
  · simpa [g1Cert23] using h3
  · simpa [g1Cert23] using h4
  · simpa [g1Cert23] using h5
  · simpa [g1Cert23] using h6
  · simpa [g1Cert23] using h7
  · simpa [g1Cert23] using h8
  · simpa [g1Cert23] using h9
  · simpa [g1Cert23] using h10
  · simpa [g1Cert23] using h11
  · simpa [g1Cert23] using h12
  · simpa [g1Cert23] using h13
  · simpa [g1Cert23] using h14
  · simpa [g1Cert23] using h15
  · simpa [g1Cert23] using h16
  · simpa [g1Cert23] using h17
  · simpa [g1Cert23] using h18
  · simpa [g1Cert23] using h19
  · simpa [g1Cert23] using h20
  · simpa [g1Cert23] using h21
  · simpa [g1Cert23] using h22
  · simpa [g1Cert23] using h23
  · simpa [g1Cert23] using h24

theorem g1Cert24_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_cb 40))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_cb 41))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h23 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h24 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = true)
    (h25 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_is 24))) = true)
    (h26 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_is 25))) = false)
    : ∀ j (hj : j < g1Cert24.ass.length),
        wireParity v (g1Cert24.ass[j].row) = g1Cert24.ass[j].cons := by
  intro j hj
  simp only [g1Cert24] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert24] using h0
  · simpa [g1Cert24] using h1
  · simpa [g1Cert24] using h2
  · simpa [g1Cert24] using h3
  · simpa [g1Cert24] using h4
  · simpa [g1Cert24] using h5
  · simpa [g1Cert24] using h6
  · simpa [g1Cert24] using h7
  · simpa [g1Cert24] using h8
  · simpa [g1Cert24] using h9
  · simpa [g1Cert24] using h10
  · simpa [g1Cert24] using h11
  · simpa [g1Cert24] using h12
  · simpa [g1Cert24] using h13
  · simpa [g1Cert24] using h14
  · simpa [g1Cert24] using h15
  · simpa [g1Cert24] using h16
  · simpa [g1Cert24] using h17
  · simpa [g1Cert24] using h18
  · simpa [g1Cert24] using h19
  · simpa [g1Cert24] using h20
  · simpa [g1Cert24] using h21
  · simpa [g1Cert24] using h22
  · simpa [g1Cert24] using h23
  · simpa [g1Cert24] using h24
  · simpa [g1Cert24] using h25
  · simpa [g1Cert24] using h26

theorem g1Cert25_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_cb 40))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_cb 41))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_cb 42))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h23 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h24 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h25 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = true)
    (h26 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_is 24))) = true)
    (h27 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_is 25))) = true)
    (h28 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_is 26))) = false)
    : ∀ j (hj : j < g1Cert25.ass.length),
        wireParity v (g1Cert25.ass[j].row) = g1Cert25.ass[j].cons := by
  intro j hj
  simp only [g1Cert25] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert25] using h0
  · simpa [g1Cert25] using h1
  · simpa [g1Cert25] using h2
  · simpa [g1Cert25] using h3
  · simpa [g1Cert25] using h4
  · simpa [g1Cert25] using h5
  · simpa [g1Cert25] using h6
  · simpa [g1Cert25] using h7
  · simpa [g1Cert25] using h8
  · simpa [g1Cert25] using h9
  · simpa [g1Cert25] using h10
  · simpa [g1Cert25] using h11
  · simpa [g1Cert25] using h12
  · simpa [g1Cert25] using h13
  · simpa [g1Cert25] using h14
  · simpa [g1Cert25] using h15
  · simpa [g1Cert25] using h16
  · simpa [g1Cert25] using h17
  · simpa [g1Cert25] using h18
  · simpa [g1Cert25] using h19
  · simpa [g1Cert25] using h20
  · simpa [g1Cert25] using h21
  · simpa [g1Cert25] using h22
  · simpa [g1Cert25] using h23
  · simpa [g1Cert25] using h24
  · simpa [g1Cert25] using h25
  · simpa [g1Cert25] using h26
  · simpa [g1Cert25] using h27
  · simpa [g1Cert25] using h28

theorem g1Cert26_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_cb 40))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_cb 41))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_cb 42))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 26)) ^^^ (bitOfWire (wire .S1_cb 43))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h23 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h24 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h25 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h26 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = true)
    (h27 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_is 24))) = true)
    (h28 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_is 25))) = true)
    (h29 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_is 26))) = true)
    (h30 : wireParity v ((bitOfWire (wire .S1_ca 26)) ^^^ (bitOfWire (wire .S1_is 27))) = false)
    : ∀ j (hj : j < g1Cert26.ass.length),
        wireParity v (g1Cert26.ass[j].row) = g1Cert26.ass[j].cons := by
  intro j hj
  simp only [g1Cert26] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert26] using h0
  · simpa [g1Cert26] using h1
  · simpa [g1Cert26] using h2
  · simpa [g1Cert26] using h3
  · simpa [g1Cert26] using h4
  · simpa [g1Cert26] using h5
  · simpa [g1Cert26] using h6
  · simpa [g1Cert26] using h7
  · simpa [g1Cert26] using h8
  · simpa [g1Cert26] using h9
  · simpa [g1Cert26] using h10
  · simpa [g1Cert26] using h11
  · simpa [g1Cert26] using h12
  · simpa [g1Cert26] using h13
  · simpa [g1Cert26] using h14
  · simpa [g1Cert26] using h15
  · simpa [g1Cert26] using h16
  · simpa [g1Cert26] using h17
  · simpa [g1Cert26] using h18
  · simpa [g1Cert26] using h19
  · simpa [g1Cert26] using h20
  · simpa [g1Cert26] using h21
  · simpa [g1Cert26] using h22
  · simpa [g1Cert26] using h23
  · simpa [g1Cert26] using h24
  · simpa [g1Cert26] using h25
  · simpa [g1Cert26] using h26
  · simpa [g1Cert26] using h27
  · simpa [g1Cert26] using h28
  · simpa [g1Cert26] using h29
  · simpa [g1Cert26] using h30

theorem g1Cert27_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_cb 40))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_cb 41))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_cb 42))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 26)) ^^^ (bitOfWire (wire .S1_cb 43))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 27)) ^^^ (bitOfWire (wire .S1_cb 44))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h23 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h24 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h25 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h26 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h27 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = true)
    (h28 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_is 24))) = true)
    (h29 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_is 25))) = true)
    (h30 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_is 26))) = true)
    (h31 : wireParity v ((bitOfWire (wire .S1_ca 26)) ^^^ (bitOfWire (wire .S1_is 27))) = true)
    (h32 : wireParity v ((bitOfWire (wire .S1_ca 27)) ^^^ (bitOfWire (wire .S1_is 28))) = false)
    : ∀ j (hj : j < g1Cert27.ass.length),
        wireParity v (g1Cert27.ass[j].row) = g1Cert27.ass[j].cons := by
  intro j hj
  simp only [g1Cert27] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert27] using h0
  · simpa [g1Cert27] using h1
  · simpa [g1Cert27] using h2
  · simpa [g1Cert27] using h3
  · simpa [g1Cert27] using h4
  · simpa [g1Cert27] using h5
  · simpa [g1Cert27] using h6
  · simpa [g1Cert27] using h7
  · simpa [g1Cert27] using h8
  · simpa [g1Cert27] using h9
  · simpa [g1Cert27] using h10
  · simpa [g1Cert27] using h11
  · simpa [g1Cert27] using h12
  · simpa [g1Cert27] using h13
  · simpa [g1Cert27] using h14
  · simpa [g1Cert27] using h15
  · simpa [g1Cert27] using h16
  · simpa [g1Cert27] using h17
  · simpa [g1Cert27] using h18
  · simpa [g1Cert27] using h19
  · simpa [g1Cert27] using h20
  · simpa [g1Cert27] using h21
  · simpa [g1Cert27] using h22
  · simpa [g1Cert27] using h23
  · simpa [g1Cert27] using h24
  · simpa [g1Cert27] using h25
  · simpa [g1Cert27] using h26
  · simpa [g1Cert27] using h27
  · simpa [g1Cert27] using h28
  · simpa [g1Cert27] using h29
  · simpa [g1Cert27] using h30
  · simpa [g1Cert27] using h31
  · simpa [g1Cert27] using h32

theorem g1Cert28_ass_holds (v : Valuation)
    (h0 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true)
    (h1 : wireParity v ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^ (bitOfWire (wire .S2_hi 41))) = false)
    (h2 : wireParity v ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false)
    (h3 : wireParity v ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false)
    (h4 : wireParity v ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false)
    (h5 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_cb 31))) = true)
    (h6 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) = true)
    (h7 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_cb 33))) = true)
    (h8 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_cb 34))) = true)
    (h9 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_cb 35))) = true)
    (h10 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_cb 36))) = true)
    (h11 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_cb 37))) = true)
    (h12 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_cb 38))) = true)
    (h13 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_cb 39))) = true)
    (h14 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_cb 40))) = true)
    (h15 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_cb 41))) = true)
    (h16 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_cb 42))) = true)
    (h17 : wireParity v ((bitOfWire (wire .S1_ca 26)) ^^^ (bitOfWire (wire .S1_cb 43))) = true)
    (h18 : wireParity v ((bitOfWire (wire .S1_ca 27)) ^^^ (bitOfWire (wire .S1_cb 44))) = true)
    (h19 : wireParity v ((bitOfWire (wire .S1_ca 28)) ^^^ (bitOfWire (wire .S1_cb 45))) = true)
    (h20 : wireParity v ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15))) = true)
    (h21 : wireParity v ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_is 16))) = true)
    (h22 : wireParity v ((bitOfWire (wire .S1_ca 16)) ^^^ (bitOfWire (wire .S1_is 17))) = true)
    (h23 : wireParity v ((bitOfWire (wire .S1_ca 17)) ^^^ (bitOfWire (wire .S1_is 18))) = true)
    (h24 : wireParity v ((bitOfWire (wire .S1_ca 18)) ^^^ (bitOfWire (wire .S1_is 19))) = true)
    (h25 : wireParity v ((bitOfWire (wire .S1_ca 19)) ^^^ (bitOfWire (wire .S1_is 20))) = true)
    (h26 : wireParity v ((bitOfWire (wire .S1_ca 20)) ^^^ (bitOfWire (wire .S1_is 21))) = true)
    (h27 : wireParity v ((bitOfWire (wire .S1_ca 21)) ^^^ (bitOfWire (wire .S1_is 22))) = true)
    (h28 : wireParity v ((bitOfWire (wire .S1_ca 22)) ^^^ (bitOfWire (wire .S1_is 23))) = true)
    (h29 : wireParity v ((bitOfWire (wire .S1_ca 23)) ^^^ (bitOfWire (wire .S1_is 24))) = true)
    (h30 : wireParity v ((bitOfWire (wire .S1_ca 24)) ^^^ (bitOfWire (wire .S1_is 25))) = true)
    (h31 : wireParity v ((bitOfWire (wire .S1_ca 25)) ^^^ (bitOfWire (wire .S1_is 26))) = true)
    (h32 : wireParity v ((bitOfWire (wire .S1_ca 26)) ^^^ (bitOfWire (wire .S1_is 27))) = true)
    (h33 : wireParity v ((bitOfWire (wire .S1_ca 27)) ^^^ (bitOfWire (wire .S1_is 28))) = true)
    : ∀ j (hj : j < g1Cert28.ass.length),
        wireParity v (g1Cert28.ass[j].row) = g1Cert28.ass[j].cons := by
  intro j hj
  simp only [g1Cert28] at hj ⊢
  simp only [List.length_cons, List.length_nil] at hj
  have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [g1Cert28] using h0
  · simpa [g1Cert28] using h1
  · simpa [g1Cert28] using h2
  · simpa [g1Cert28] using h3
  · simpa [g1Cert28] using h4
  · simpa [g1Cert28] using h5
  · simpa [g1Cert28] using h6
  · simpa [g1Cert28] using h7
  · simpa [g1Cert28] using h8
  · simpa [g1Cert28] using h9
  · simpa [g1Cert28] using h10
  · simpa [g1Cert28] using h11
  · simpa [g1Cert28] using h12
  · simpa [g1Cert28] using h13
  · simpa [g1Cert28] using h14
  · simpa [g1Cert28] using h15
  · simpa [g1Cert28] using h16
  · simpa [g1Cert28] using h17
  · simpa [g1Cert28] using h18
  · simpa [g1Cert28] using h19
  · simpa [g1Cert28] using h20
  · simpa [g1Cert28] using h21
  · simpa [g1Cert28] using h22
  · simpa [g1Cert28] using h23
  · simpa [g1Cert28] using h24
  · simpa [g1Cert28] using h25
  · simpa [g1Cert28] using h26
  · simpa [g1Cert28] using h27
  · simpa [g1Cert28] using h28
  · simpa [g1Cert28] using h29
  · simpa [g1Cert28] using h30
  · simpa [g1Cert28] using h31
  · simpa [g1Cert28] using h32
  · simpa [g1Cert28] using h33

end XSinV.Opt.KActivityKernel
