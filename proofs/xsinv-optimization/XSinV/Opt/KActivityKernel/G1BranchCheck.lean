import XSinV.Opt.KActivityKernel.G1BranchSem

/-! # Kernel checks of the atom-1 branch certificates

Each branch is split into per-condition, range and external checks so that no
single kernel `decide` has to normalise the entire certificate at once. -/

namespace XSinV.Opt.KActivityKernel

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g1Cert14_cond_0 :
    condOK g1Cert14.delta g1Cert14.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert14_cond_1 :
    condOK g1Cert14.delta g1Cert14.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert14_cond_2 :
    condOK g1Cert14.delta g1Cert14.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 6] } = true := by decide
theorem g1Cert14_cond_3 :
    condOK g1Cert14.delta g1Cert14.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 6] } = true := by decide

theorem g1Cert14_condsOK : branchCondsOK g1Cert14 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert14] at hgc
  rcases hgc with rfl | rfl | rfl | rfl
  · exact g1Cert14_cond_0
  · exact g1Cert14_cond_1
  · exact g1Cert14_cond_2
  · exact g1Cert14_cond_3

theorem g1Cert14_rangeOK : branchRangeOK g1Cert14 = true := by decide
theorem g1Cert14_stateOK : stateDeltaOK g1Cert14.delta = true := by decide
theorem g1Cert14_externalOK : g1ExternalOK g1Cert14 = true := by decide
theorem g1Cert14_branchOK : branchOK g1Cert14 = true := by
  unfold branchOK
  rw [g1Cert14_condsOK, g1Cert14_rangeOK, g1Cert14_stateOK]
  rfl

theorem g1Cert15_cond_0 :
    condOK g1Cert15.delta g1Cert15.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert15_cond_1 :
    condOK g1Cert15.delta g1Cert15.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert15_cond_2 :
    condOK g1Cert15.delta g1Cert15.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 7] } = true := by decide
theorem g1Cert15_cond_3 :
    condOK g1Cert15.delta g1Cert15.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 7] } = true := by decide
theorem g1Cert15_cond_4 :
    condOK g1Cert15.delta g1Cert15.ass { gate := 95, refs := [.ass 6, .ass 8] } = true := by decide
theorem g1Cert15_cond_5 :
    condOK g1Cert15.delta g1Cert15.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 8] } = true := by decide

theorem g1Cert15_condsOK : branchCondsOK g1Cert15 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert15] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert15_cond_0
  · exact g1Cert15_cond_1
  · exact g1Cert15_cond_2
  · exact g1Cert15_cond_3
  · exact g1Cert15_cond_4
  · exact g1Cert15_cond_5

theorem g1Cert15_rangeOK : branchRangeOK g1Cert15 = true := by decide
theorem g1Cert15_stateOK : stateDeltaOK g1Cert15.delta = true := by decide
theorem g1Cert15_externalOK : g1ExternalOK g1Cert15 = true := by decide
theorem g1Cert15_branchOK : branchOK g1Cert15 = true := by
  unfold branchOK
  rw [g1Cert15_condsOK, g1Cert15_rangeOK, g1Cert15_stateOK]
  rfl

theorem g1Cert16_cond_0 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert16_cond_1 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert16_cond_2 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 8] } = true := by decide
theorem g1Cert16_cond_3 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 8] } = true := by decide
theorem g1Cert16_cond_4 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 95, refs := [.ass 6, .ass 9] } = true := by decide
theorem g1Cert16_cond_5 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 9] } = true := by decide
theorem g1Cert16_cond_6 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 10] } = true := by decide
theorem g1Cert16_cond_7 :
    condOK g1Cert16.delta g1Cert16.ass { gate := 130, refs := [.ass 7, .ass 10] } = true := by decide

theorem g1Cert16_condsOK : branchCondsOK g1Cert16 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert16] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert16_cond_0
  · exact g1Cert16_cond_1
  · exact g1Cert16_cond_2
  · exact g1Cert16_cond_3
  · exact g1Cert16_cond_4
  · exact g1Cert16_cond_5
  · exact g1Cert16_cond_6
  · exact g1Cert16_cond_7

theorem g1Cert16_rangeOK : branchRangeOK g1Cert16 = true := by decide
theorem g1Cert16_stateOK : stateDeltaOK g1Cert16.delta = true := by decide
theorem g1Cert16_externalOK : g1ExternalOK g1Cert16 = true := by decide
theorem g1Cert16_branchOK : branchOK g1Cert16 = true := by
  unfold branchOK
  rw [g1Cert16_condsOK, g1Cert16_rangeOK, g1Cert16_stateOK]
  rfl

theorem g1Cert17_cond_0 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert17_cond_1 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert17_cond_2 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 9] } = true := by decide
theorem g1Cert17_cond_3 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 9] } = true := by decide
theorem g1Cert17_cond_4 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 95, refs := [.ass 6, .ass 10] } = true := by decide
theorem g1Cert17_cond_5 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 10] } = true := by decide
theorem g1Cert17_cond_6 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 11] } = true := by decide
theorem g1Cert17_cond_7 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 130, refs := [.ass 7, .ass 11] } = true := by decide
theorem g1Cert17_cond_8 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 12] } = true := by decide
theorem g1Cert17_cond_9 :
    condOK g1Cert17.delta g1Cert17.ass { gate := 163, refs := [.ass 8, .ass 12] } = true := by decide

theorem g1Cert17_condsOK : branchCondsOK g1Cert17 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert17] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert17_cond_0
  · exact g1Cert17_cond_1
  · exact g1Cert17_cond_2
  · exact g1Cert17_cond_3
  · exact g1Cert17_cond_4
  · exact g1Cert17_cond_5
  · exact g1Cert17_cond_6
  · exact g1Cert17_cond_7
  · exact g1Cert17_cond_8
  · exact g1Cert17_cond_9

theorem g1Cert17_rangeOK : branchRangeOK g1Cert17 = true := by decide
theorem g1Cert17_stateOK : stateDeltaOK g1Cert17.delta = true := by decide
theorem g1Cert17_externalOK : g1ExternalOK g1Cert17 = true := by decide
theorem g1Cert17_branchOK : branchOK g1Cert17 = true := by
  unfold branchOK
  rw [g1Cert17_condsOK, g1Cert17_rangeOK, g1Cert17_stateOK]
  rfl

theorem g1Cert18_cond_0 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert18_cond_1 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert18_cond_2 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 10] } = true := by decide
theorem g1Cert18_cond_3 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 10] } = true := by decide
theorem g1Cert18_cond_4 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 95, refs := [.ass 6, .ass 11] } = true := by decide
theorem g1Cert18_cond_5 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 11] } = true := by decide
theorem g1Cert18_cond_6 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 12] } = true := by decide
theorem g1Cert18_cond_7 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 130, refs := [.ass 7, .ass 12] } = true := by decide
theorem g1Cert18_cond_8 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 13] } = true := by decide
theorem g1Cert18_cond_9 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 163, refs := [.ass 8, .ass 13] } = true := by decide
theorem g1Cert18_cond_10 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 14] } = true := by decide
theorem g1Cert18_cond_11 :
    condOK g1Cert18.delta g1Cert18.ass { gate := 169, refs := [.ass 9, .ass 14] } = true := by decide

theorem g1Cert18_condsOK : branchCondsOK g1Cert18 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert18] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert18_cond_0
  · exact g1Cert18_cond_1
  · exact g1Cert18_cond_2
  · exact g1Cert18_cond_3
  · exact g1Cert18_cond_4
  · exact g1Cert18_cond_5
  · exact g1Cert18_cond_6
  · exact g1Cert18_cond_7
  · exact g1Cert18_cond_8
  · exact g1Cert18_cond_9
  · exact g1Cert18_cond_10
  · exact g1Cert18_cond_11

theorem g1Cert18_rangeOK : branchRangeOK g1Cert18 = true := by decide
theorem g1Cert18_stateOK : stateDeltaOK g1Cert18.delta = true := by decide
theorem g1Cert18_externalOK : g1ExternalOK g1Cert18 = true := by decide
theorem g1Cert18_branchOK : branchOK g1Cert18 = true := by
  unfold branchOK
  rw [g1Cert18_condsOK, g1Cert18_rangeOK, g1Cert18_stateOK]
  rfl

theorem g1Cert19_cond_0 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert19_cond_1 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert19_cond_2 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 11] } = true := by decide
theorem g1Cert19_cond_3 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 11] } = true := by decide
theorem g1Cert19_cond_4 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 95, refs := [.ass 6, .ass 12] } = true := by decide
theorem g1Cert19_cond_5 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 12] } = true := by decide
theorem g1Cert19_cond_6 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 13] } = true := by decide
theorem g1Cert19_cond_7 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 130, refs := [.ass 7, .ass 13] } = true := by decide
theorem g1Cert19_cond_8 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 14] } = true := by decide
theorem g1Cert19_cond_9 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 163, refs := [.ass 8, .ass 14] } = true := by decide
theorem g1Cert19_cond_10 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 15] } = true := by decide
theorem g1Cert19_cond_11 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 169, refs := [.ass 9, .ass 15] } = true := by decide
theorem g1Cert19_cond_12 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 16] } = true := by decide
theorem g1Cert19_cond_13 :
    condOK g1Cert19.delta g1Cert19.ass { gate := 262, refs := [.ass 10, .ass 16] } = true := by decide

theorem g1Cert19_condsOK : branchCondsOK g1Cert19 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert19] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert19_cond_0
  · exact g1Cert19_cond_1
  · exact g1Cert19_cond_2
  · exact g1Cert19_cond_3
  · exact g1Cert19_cond_4
  · exact g1Cert19_cond_5
  · exact g1Cert19_cond_6
  · exact g1Cert19_cond_7
  · exact g1Cert19_cond_8
  · exact g1Cert19_cond_9
  · exact g1Cert19_cond_10
  · exact g1Cert19_cond_11
  · exact g1Cert19_cond_12
  · exact g1Cert19_cond_13

theorem g1Cert19_rangeOK : branchRangeOK g1Cert19 = true := by decide
theorem g1Cert19_stateOK : stateDeltaOK g1Cert19.delta = true := by decide
theorem g1Cert19_externalOK : g1ExternalOK g1Cert19 = true := by decide
theorem g1Cert19_branchOK : branchOK g1Cert19 = true := by
  unfold branchOK
  rw [g1Cert19_condsOK, g1Cert19_rangeOK, g1Cert19_stateOK]
  rfl

theorem g1Cert20_cond_0 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert20_cond_1 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert20_cond_2 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 12] } = true := by decide
theorem g1Cert20_cond_3 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 12] } = true := by decide
theorem g1Cert20_cond_4 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 95, refs := [.ass 6, .ass 13] } = true := by decide
theorem g1Cert20_cond_5 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 13] } = true := by decide
theorem g1Cert20_cond_6 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 14] } = true := by decide
theorem g1Cert20_cond_7 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 130, refs := [.ass 7, .ass 14] } = true := by decide
theorem g1Cert20_cond_8 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 15] } = true := by decide
theorem g1Cert20_cond_9 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 163, refs := [.ass 8, .ass 15] } = true := by decide
theorem g1Cert20_cond_10 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 16] } = true := by decide
theorem g1Cert20_cond_11 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 169, refs := [.ass 9, .ass 16] } = true := by decide
theorem g1Cert20_cond_12 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 17] } = true := by decide
theorem g1Cert20_cond_13 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 262, refs := [.ass 10, .ass 17] } = true := by decide
theorem g1Cert20_cond_14 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 18] } = true := by decide
theorem g1Cert20_cond_15 :
    condOK g1Cert20.delta g1Cert20.ass { gate := 331, refs := [.ass 11, .ass 18] } = true := by decide

theorem g1Cert20_condsOK : branchCondsOK g1Cert20 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert20] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert20_cond_0
  · exact g1Cert20_cond_1
  · exact g1Cert20_cond_2
  · exact g1Cert20_cond_3
  · exact g1Cert20_cond_4
  · exact g1Cert20_cond_5
  · exact g1Cert20_cond_6
  · exact g1Cert20_cond_7
  · exact g1Cert20_cond_8
  · exact g1Cert20_cond_9
  · exact g1Cert20_cond_10
  · exact g1Cert20_cond_11
  · exact g1Cert20_cond_12
  · exact g1Cert20_cond_13
  · exact g1Cert20_cond_14
  · exact g1Cert20_cond_15

theorem g1Cert20_rangeOK : branchRangeOK g1Cert20 = true := by decide
theorem g1Cert20_stateOK : stateDeltaOK g1Cert20.delta = true := by decide
theorem g1Cert20_externalOK : g1ExternalOK g1Cert20 = true := by decide
theorem g1Cert20_branchOK : branchOK g1Cert20 = true := by
  unfold branchOK
  rw [g1Cert20_condsOK, g1Cert20_rangeOK, g1Cert20_stateOK]
  rfl

theorem g1Cert21_cond_0 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert21_cond_1 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert21_cond_2 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 13] } = true := by decide
theorem g1Cert21_cond_3 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 13] } = true := by decide
theorem g1Cert21_cond_4 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 95, refs := [.ass 6, .ass 14] } = true := by decide
theorem g1Cert21_cond_5 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 14] } = true := by decide
theorem g1Cert21_cond_6 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 15] } = true := by decide
theorem g1Cert21_cond_7 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 130, refs := [.ass 7, .ass 15] } = true := by decide
theorem g1Cert21_cond_8 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 16] } = true := by decide
theorem g1Cert21_cond_9 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 163, refs := [.ass 8, .ass 16] } = true := by decide
theorem g1Cert21_cond_10 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 17] } = true := by decide
theorem g1Cert21_cond_11 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 169, refs := [.ass 9, .ass 17] } = true := by decide
theorem g1Cert21_cond_12 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 18] } = true := by decide
theorem g1Cert21_cond_13 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 262, refs := [.ass 10, .ass 18] } = true := by decide
theorem g1Cert21_cond_14 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 19] } = true := by decide
theorem g1Cert21_cond_15 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 331, refs := [.ass 11, .ass 19] } = true := by decide
theorem g1Cert21_cond_16 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 20] } = true := by decide
theorem g1Cert21_cond_17 :
    condOK g1Cert21.delta g1Cert21.ass { gate := 375, refs := [.ass 12, .ass 20] } = true := by decide

theorem g1Cert21_condsOK : branchCondsOK g1Cert21 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert21] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert21_cond_0
  · exact g1Cert21_cond_1
  · exact g1Cert21_cond_2
  · exact g1Cert21_cond_3
  · exact g1Cert21_cond_4
  · exact g1Cert21_cond_5
  · exact g1Cert21_cond_6
  · exact g1Cert21_cond_7
  · exact g1Cert21_cond_8
  · exact g1Cert21_cond_9
  · exact g1Cert21_cond_10
  · exact g1Cert21_cond_11
  · exact g1Cert21_cond_12
  · exact g1Cert21_cond_13
  · exact g1Cert21_cond_14
  · exact g1Cert21_cond_15
  · exact g1Cert21_cond_16
  · exact g1Cert21_cond_17

theorem g1Cert21_rangeOK : branchRangeOK g1Cert21 = true := by decide
theorem g1Cert21_stateOK : stateDeltaOK g1Cert21.delta = true := by decide
theorem g1Cert21_externalOK : g1ExternalOK g1Cert21 = true := by decide
theorem g1Cert21_branchOK : branchOK g1Cert21 = true := by
  unfold branchOK
  rw [g1Cert21_condsOK, g1Cert21_rangeOK, g1Cert21_stateOK]
  rfl

theorem g1Cert22_cond_0 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert22_cond_1 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert22_cond_2 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 14] } = true := by decide
theorem g1Cert22_cond_3 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 14] } = true := by decide
theorem g1Cert22_cond_4 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 95, refs := [.ass 6, .ass 15] } = true := by decide
theorem g1Cert22_cond_5 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 15] } = true := by decide
theorem g1Cert22_cond_6 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 16] } = true := by decide
theorem g1Cert22_cond_7 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 130, refs := [.ass 7, .ass 16] } = true := by decide
theorem g1Cert22_cond_8 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 17] } = true := by decide
theorem g1Cert22_cond_9 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 163, refs := [.ass 8, .ass 17] } = true := by decide
theorem g1Cert22_cond_10 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 18] } = true := by decide
theorem g1Cert22_cond_11 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 169, refs := [.ass 9, .ass 18] } = true := by decide
theorem g1Cert22_cond_12 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 19] } = true := by decide
theorem g1Cert22_cond_13 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 262, refs := [.ass 10, .ass 19] } = true := by decide
theorem g1Cert22_cond_14 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 20] } = true := by decide
theorem g1Cert22_cond_15 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 331, refs := [.ass 11, .ass 20] } = true := by decide
theorem g1Cert22_cond_16 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 21] } = true := by decide
theorem g1Cert22_cond_17 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 375, refs := [.ass 12, .ass 21] } = true := by decide
theorem g1Cert22_cond_18 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 22] } = true := by decide
theorem g1Cert22_cond_19 :
    condOK g1Cert22.delta g1Cert22.ass { gate := 389, refs := [.ass 13, .ass 22] } = true := by decide

theorem g1Cert22_condsOK : branchCondsOK g1Cert22 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert22] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert22_cond_0
  · exact g1Cert22_cond_1
  · exact g1Cert22_cond_2
  · exact g1Cert22_cond_3
  · exact g1Cert22_cond_4
  · exact g1Cert22_cond_5
  · exact g1Cert22_cond_6
  · exact g1Cert22_cond_7
  · exact g1Cert22_cond_8
  · exact g1Cert22_cond_9
  · exact g1Cert22_cond_10
  · exact g1Cert22_cond_11
  · exact g1Cert22_cond_12
  · exact g1Cert22_cond_13
  · exact g1Cert22_cond_14
  · exact g1Cert22_cond_15
  · exact g1Cert22_cond_16
  · exact g1Cert22_cond_17
  · exact g1Cert22_cond_18
  · exact g1Cert22_cond_19

theorem g1Cert22_rangeOK : branchRangeOK g1Cert22 = true := by decide
theorem g1Cert22_stateOK : stateDeltaOK g1Cert22.delta = true := by decide
theorem g1Cert22_externalOK : g1ExternalOK g1Cert22 = true := by decide
theorem g1Cert22_branchOK : branchOK g1Cert22 = true := by
  unfold branchOK
  rw [g1Cert22_condsOK, g1Cert22_rangeOK, g1Cert22_stateOK]
  rfl

theorem g1Cert23_cond_0 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert23_cond_1 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert23_cond_2 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 15] } = true := by decide
theorem g1Cert23_cond_3 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 15] } = true := by decide
theorem g1Cert23_cond_4 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 95, refs := [.ass 6, .ass 16] } = true := by decide
theorem g1Cert23_cond_5 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 16] } = true := by decide
theorem g1Cert23_cond_6 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 17] } = true := by decide
theorem g1Cert23_cond_7 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 130, refs := [.ass 7, .ass 17] } = true := by decide
theorem g1Cert23_cond_8 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 18] } = true := by decide
theorem g1Cert23_cond_9 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 163, refs := [.ass 8, .ass 18] } = true := by decide
theorem g1Cert23_cond_10 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 19] } = true := by decide
theorem g1Cert23_cond_11 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 169, refs := [.ass 9, .ass 19] } = true := by decide
theorem g1Cert23_cond_12 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 20] } = true := by decide
theorem g1Cert23_cond_13 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 262, refs := [.ass 10, .ass 20] } = true := by decide
theorem g1Cert23_cond_14 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 21] } = true := by decide
theorem g1Cert23_cond_15 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 331, refs := [.ass 11, .ass 21] } = true := by decide
theorem g1Cert23_cond_16 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 22] } = true := by decide
theorem g1Cert23_cond_17 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 375, refs := [.ass 12, .ass 22] } = true := by decide
theorem g1Cert23_cond_18 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 23] } = true := by decide
theorem g1Cert23_cond_19 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 389, refs := [.ass 13, .ass 23] } = true := by decide
theorem g1Cert23_cond_20 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 397, refs := [.gate 393, .gate 394, .ass 24] } = true := by decide
theorem g1Cert23_cond_21 :
    condOK g1Cert23.delta g1Cert23.ass { gate := 398, refs := [.ass 14, .ass 24] } = true := by decide

theorem g1Cert23_condsOK : branchCondsOK g1Cert23 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert23] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert23_cond_0
  · exact g1Cert23_cond_1
  · exact g1Cert23_cond_2
  · exact g1Cert23_cond_3
  · exact g1Cert23_cond_4
  · exact g1Cert23_cond_5
  · exact g1Cert23_cond_6
  · exact g1Cert23_cond_7
  · exact g1Cert23_cond_8
  · exact g1Cert23_cond_9
  · exact g1Cert23_cond_10
  · exact g1Cert23_cond_11
  · exact g1Cert23_cond_12
  · exact g1Cert23_cond_13
  · exact g1Cert23_cond_14
  · exact g1Cert23_cond_15
  · exact g1Cert23_cond_16
  · exact g1Cert23_cond_17
  · exact g1Cert23_cond_18
  · exact g1Cert23_cond_19
  · exact g1Cert23_cond_20
  · exact g1Cert23_cond_21

theorem g1Cert23_rangeOK : branchRangeOK g1Cert23 = true := by decide
theorem g1Cert23_stateOK : stateDeltaOK g1Cert23.delta = true := by decide
theorem g1Cert23_externalOK : g1ExternalOK g1Cert23 = true := by decide
theorem g1Cert23_branchOK : branchOK g1Cert23 = true := by
  unfold branchOK
  rw [g1Cert23_condsOK, g1Cert23_rangeOK, g1Cert23_stateOK]
  rfl

theorem g1Cert24_cond_0 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert24_cond_1 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert24_cond_2 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 16] } = true := by decide
theorem g1Cert24_cond_3 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 16] } = true := by decide
theorem g1Cert24_cond_4 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 95, refs := [.ass 6, .ass 17] } = true := by decide
theorem g1Cert24_cond_5 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 17] } = true := by decide
theorem g1Cert24_cond_6 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 18] } = true := by decide
theorem g1Cert24_cond_7 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 130, refs := [.ass 7, .ass 18] } = true := by decide
theorem g1Cert24_cond_8 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 19] } = true := by decide
theorem g1Cert24_cond_9 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 163, refs := [.ass 8, .ass 19] } = true := by decide
theorem g1Cert24_cond_10 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 20] } = true := by decide
theorem g1Cert24_cond_11 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 169, refs := [.ass 9, .ass 20] } = true := by decide
theorem g1Cert24_cond_12 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 21] } = true := by decide
theorem g1Cert24_cond_13 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 262, refs := [.ass 10, .ass 21] } = true := by decide
theorem g1Cert24_cond_14 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 22] } = true := by decide
theorem g1Cert24_cond_15 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 331, refs := [.ass 11, .ass 22] } = true := by decide
theorem g1Cert24_cond_16 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 23] } = true := by decide
theorem g1Cert24_cond_17 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 375, refs := [.ass 12, .ass 23] } = true := by decide
theorem g1Cert24_cond_18 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 24] } = true := by decide
theorem g1Cert24_cond_19 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 389, refs := [.ass 13, .ass 24] } = true := by decide
theorem g1Cert24_cond_20 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 397, refs := [.gate 393, .gate 394, .ass 25] } = true := by decide
theorem g1Cert24_cond_21 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 398, refs := [.ass 14, .ass 25] } = true := by decide
theorem g1Cert24_cond_22 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 405, refs := [.gate 401, .gate 402, .ass 26] } = true := by decide
theorem g1Cert24_cond_23 :
    condOK g1Cert24.delta g1Cert24.ass { gate := 406, refs := [.ass 15, .ass 26] } = true := by decide

theorem g1Cert24_condsOK : branchCondsOK g1Cert24 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert24] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert24_cond_0
  · exact g1Cert24_cond_1
  · exact g1Cert24_cond_2
  · exact g1Cert24_cond_3
  · exact g1Cert24_cond_4
  · exact g1Cert24_cond_5
  · exact g1Cert24_cond_6
  · exact g1Cert24_cond_7
  · exact g1Cert24_cond_8
  · exact g1Cert24_cond_9
  · exact g1Cert24_cond_10
  · exact g1Cert24_cond_11
  · exact g1Cert24_cond_12
  · exact g1Cert24_cond_13
  · exact g1Cert24_cond_14
  · exact g1Cert24_cond_15
  · exact g1Cert24_cond_16
  · exact g1Cert24_cond_17
  · exact g1Cert24_cond_18
  · exact g1Cert24_cond_19
  · exact g1Cert24_cond_20
  · exact g1Cert24_cond_21
  · exact g1Cert24_cond_22
  · exact g1Cert24_cond_23

theorem g1Cert24_rangeOK : branchRangeOK g1Cert24 = true := by decide
theorem g1Cert24_stateOK : stateDeltaOK g1Cert24.delta = true := by decide
theorem g1Cert24_externalOK : g1ExternalOK g1Cert24 = true := by decide
theorem g1Cert24_branchOK : branchOK g1Cert24 = true := by
  unfold branchOK
  rw [g1Cert24_condsOK, g1Cert24_rangeOK, g1Cert24_stateOK]
  rfl

theorem g1Cert25_cond_0 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert25_cond_1 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert25_cond_2 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 17] } = true := by decide
theorem g1Cert25_cond_3 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 17] } = true := by decide
theorem g1Cert25_cond_4 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 95, refs := [.ass 6, .ass 18] } = true := by decide
theorem g1Cert25_cond_5 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 18] } = true := by decide
theorem g1Cert25_cond_6 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 19] } = true := by decide
theorem g1Cert25_cond_7 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 130, refs := [.ass 7, .ass 19] } = true := by decide
theorem g1Cert25_cond_8 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 20] } = true := by decide
theorem g1Cert25_cond_9 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 163, refs := [.ass 8, .ass 20] } = true := by decide
theorem g1Cert25_cond_10 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 21] } = true := by decide
theorem g1Cert25_cond_11 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 169, refs := [.ass 9, .ass 21] } = true := by decide
theorem g1Cert25_cond_12 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 22] } = true := by decide
theorem g1Cert25_cond_13 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 262, refs := [.ass 10, .ass 22] } = true := by decide
theorem g1Cert25_cond_14 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 23] } = true := by decide
theorem g1Cert25_cond_15 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 331, refs := [.ass 11, .ass 23] } = true := by decide
theorem g1Cert25_cond_16 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 24] } = true := by decide
theorem g1Cert25_cond_17 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 375, refs := [.ass 12, .ass 24] } = true := by decide
theorem g1Cert25_cond_18 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 25] } = true := by decide
theorem g1Cert25_cond_19 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 389, refs := [.ass 13, .ass 25] } = true := by decide
theorem g1Cert25_cond_20 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 397, refs := [.gate 393, .gate 394, .ass 26] } = true := by decide
theorem g1Cert25_cond_21 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 398, refs := [.ass 14, .ass 26] } = true := by decide
theorem g1Cert25_cond_22 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 405, refs := [.gate 401, .gate 402, .ass 27] } = true := by decide
theorem g1Cert25_cond_23 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 406, refs := [.ass 15, .ass 27] } = true := by decide
theorem g1Cert25_cond_24 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 413, refs := [.gate 409, .gate 410, .ass 28] } = true := by decide
theorem g1Cert25_cond_25 :
    condOK g1Cert25.delta g1Cert25.ass { gate := 414, refs := [.ass 16, .ass 28] } = true := by decide

theorem g1Cert25_condsOK : branchCondsOK g1Cert25 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert25] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert25_cond_0
  · exact g1Cert25_cond_1
  · exact g1Cert25_cond_2
  · exact g1Cert25_cond_3
  · exact g1Cert25_cond_4
  · exact g1Cert25_cond_5
  · exact g1Cert25_cond_6
  · exact g1Cert25_cond_7
  · exact g1Cert25_cond_8
  · exact g1Cert25_cond_9
  · exact g1Cert25_cond_10
  · exact g1Cert25_cond_11
  · exact g1Cert25_cond_12
  · exact g1Cert25_cond_13
  · exact g1Cert25_cond_14
  · exact g1Cert25_cond_15
  · exact g1Cert25_cond_16
  · exact g1Cert25_cond_17
  · exact g1Cert25_cond_18
  · exact g1Cert25_cond_19
  · exact g1Cert25_cond_20
  · exact g1Cert25_cond_21
  · exact g1Cert25_cond_22
  · exact g1Cert25_cond_23
  · exact g1Cert25_cond_24
  · exact g1Cert25_cond_25

theorem g1Cert25_rangeOK : branchRangeOK g1Cert25 = true := by decide
theorem g1Cert25_stateOK : stateDeltaOK g1Cert25.delta = true := by decide
theorem g1Cert25_externalOK : g1ExternalOK g1Cert25 = true := by decide
theorem g1Cert25_branchOK : branchOK g1Cert25 = true := by
  unfold branchOK
  rw [g1Cert25_condsOK, g1Cert25_rangeOK, g1Cert25_stateOK]
  rfl

theorem g1Cert26_cond_0 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert26_cond_1 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert26_cond_2 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 18] } = true := by decide
theorem g1Cert26_cond_3 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 18] } = true := by decide
theorem g1Cert26_cond_4 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 95, refs := [.ass 6, .ass 19] } = true := by decide
theorem g1Cert26_cond_5 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 19] } = true := by decide
theorem g1Cert26_cond_6 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 20] } = true := by decide
theorem g1Cert26_cond_7 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 130, refs := [.ass 7, .ass 20] } = true := by decide
theorem g1Cert26_cond_8 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 21] } = true := by decide
theorem g1Cert26_cond_9 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 163, refs := [.ass 8, .ass 21] } = true := by decide
theorem g1Cert26_cond_10 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 22] } = true := by decide
theorem g1Cert26_cond_11 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 169, refs := [.ass 9, .ass 22] } = true := by decide
theorem g1Cert26_cond_12 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 23] } = true := by decide
theorem g1Cert26_cond_13 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 262, refs := [.ass 10, .ass 23] } = true := by decide
theorem g1Cert26_cond_14 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 24] } = true := by decide
theorem g1Cert26_cond_15 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 331, refs := [.ass 11, .ass 24] } = true := by decide
theorem g1Cert26_cond_16 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 25] } = true := by decide
theorem g1Cert26_cond_17 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 375, refs := [.ass 12, .ass 25] } = true := by decide
theorem g1Cert26_cond_18 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 26] } = true := by decide
theorem g1Cert26_cond_19 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 389, refs := [.ass 13, .ass 26] } = true := by decide
theorem g1Cert26_cond_20 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 397, refs := [.gate 393, .gate 394, .ass 27] } = true := by decide
theorem g1Cert26_cond_21 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 398, refs := [.ass 14, .ass 27] } = true := by decide
theorem g1Cert26_cond_22 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 405, refs := [.gate 401, .gate 402, .ass 28] } = true := by decide
theorem g1Cert26_cond_23 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 406, refs := [.ass 15, .ass 28] } = true := by decide
theorem g1Cert26_cond_24 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 413, refs := [.gate 409, .gate 410, .ass 29] } = true := by decide
theorem g1Cert26_cond_25 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 414, refs := [.ass 16, .ass 29] } = true := by decide
theorem g1Cert26_cond_26 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 422, refs := [.gate 417, .gate 418, .ass 30] } = true := by decide
theorem g1Cert26_cond_27 :
    condOK g1Cert26.delta g1Cert26.ass { gate := 423, refs := [.ass 17, .ass 30] } = true := by decide

theorem g1Cert26_condsOK : branchCondsOK g1Cert26 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert26] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert26_cond_0
  · exact g1Cert26_cond_1
  · exact g1Cert26_cond_2
  · exact g1Cert26_cond_3
  · exact g1Cert26_cond_4
  · exact g1Cert26_cond_5
  · exact g1Cert26_cond_6
  · exact g1Cert26_cond_7
  · exact g1Cert26_cond_8
  · exact g1Cert26_cond_9
  · exact g1Cert26_cond_10
  · exact g1Cert26_cond_11
  · exact g1Cert26_cond_12
  · exact g1Cert26_cond_13
  · exact g1Cert26_cond_14
  · exact g1Cert26_cond_15
  · exact g1Cert26_cond_16
  · exact g1Cert26_cond_17
  · exact g1Cert26_cond_18
  · exact g1Cert26_cond_19
  · exact g1Cert26_cond_20
  · exact g1Cert26_cond_21
  · exact g1Cert26_cond_22
  · exact g1Cert26_cond_23
  · exact g1Cert26_cond_24
  · exact g1Cert26_cond_25
  · exact g1Cert26_cond_26
  · exact g1Cert26_cond_27

theorem g1Cert26_rangeOK : branchRangeOK g1Cert26 = true := by decide
theorem g1Cert26_stateOK : stateDeltaOK g1Cert26.delta = true := by decide
theorem g1Cert26_externalOK : g1ExternalOK g1Cert26 = true := by decide
theorem g1Cert26_branchOK : branchOK g1Cert26 = true := by
  unfold branchOK
  rw [g1Cert26_condsOK, g1Cert26_rangeOK, g1Cert26_stateOK]
  rfl

theorem g1Cert27_cond_0 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert27_cond_1 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert27_cond_2 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 19] } = true := by decide
theorem g1Cert27_cond_3 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 19] } = true := by decide
theorem g1Cert27_cond_4 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 95, refs := [.ass 6, .ass 20] } = true := by decide
theorem g1Cert27_cond_5 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 20] } = true := by decide
theorem g1Cert27_cond_6 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 21] } = true := by decide
theorem g1Cert27_cond_7 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 130, refs := [.ass 7, .ass 21] } = true := by decide
theorem g1Cert27_cond_8 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 22] } = true := by decide
theorem g1Cert27_cond_9 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 163, refs := [.ass 8, .ass 22] } = true := by decide
theorem g1Cert27_cond_10 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 23] } = true := by decide
theorem g1Cert27_cond_11 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 169, refs := [.ass 9, .ass 23] } = true := by decide
theorem g1Cert27_cond_12 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 24] } = true := by decide
theorem g1Cert27_cond_13 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 262, refs := [.ass 10, .ass 24] } = true := by decide
theorem g1Cert27_cond_14 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 25] } = true := by decide
theorem g1Cert27_cond_15 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 331, refs := [.ass 11, .ass 25] } = true := by decide
theorem g1Cert27_cond_16 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 26] } = true := by decide
theorem g1Cert27_cond_17 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 375, refs := [.ass 12, .ass 26] } = true := by decide
theorem g1Cert27_cond_18 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 27] } = true := by decide
theorem g1Cert27_cond_19 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 389, refs := [.ass 13, .ass 27] } = true := by decide
theorem g1Cert27_cond_20 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 397, refs := [.gate 393, .gate 394, .ass 28] } = true := by decide
theorem g1Cert27_cond_21 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 398, refs := [.ass 14, .ass 28] } = true := by decide
theorem g1Cert27_cond_22 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 405, refs := [.gate 401, .gate 402, .ass 29] } = true := by decide
theorem g1Cert27_cond_23 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 406, refs := [.ass 15, .ass 29] } = true := by decide
theorem g1Cert27_cond_24 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 413, refs := [.gate 409, .gate 410, .ass 30] } = true := by decide
theorem g1Cert27_cond_25 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 414, refs := [.ass 16, .ass 30] } = true := by decide
theorem g1Cert27_cond_26 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 422, refs := [.gate 417, .gate 418, .ass 31] } = true := by decide
theorem g1Cert27_cond_27 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 423, refs := [.ass 17, .ass 31] } = true := by decide
theorem g1Cert27_cond_28 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 433, refs := [.gate 426, .gate 427, .ass 32] } = true := by decide
theorem g1Cert27_cond_29 :
    condOK g1Cert27.delta g1Cert27.ass { gate := 435, refs := [.ass 18, .ass 32] } = true := by decide

theorem g1Cert27_condsOK : branchCondsOK g1Cert27 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert27] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert27_cond_0
  · exact g1Cert27_cond_1
  · exact g1Cert27_cond_2
  · exact g1Cert27_cond_3
  · exact g1Cert27_cond_4
  · exact g1Cert27_cond_5
  · exact g1Cert27_cond_6
  · exact g1Cert27_cond_7
  · exact g1Cert27_cond_8
  · exact g1Cert27_cond_9
  · exact g1Cert27_cond_10
  · exact g1Cert27_cond_11
  · exact g1Cert27_cond_12
  · exact g1Cert27_cond_13
  · exact g1Cert27_cond_14
  · exact g1Cert27_cond_15
  · exact g1Cert27_cond_16
  · exact g1Cert27_cond_17
  · exact g1Cert27_cond_18
  · exact g1Cert27_cond_19
  · exact g1Cert27_cond_20
  · exact g1Cert27_cond_21
  · exact g1Cert27_cond_22
  · exact g1Cert27_cond_23
  · exact g1Cert27_cond_24
  · exact g1Cert27_cond_25
  · exact g1Cert27_cond_26
  · exact g1Cert27_cond_27
  · exact g1Cert27_cond_28
  · exact g1Cert27_cond_29

theorem g1Cert27_rangeOK : branchRangeOK g1Cert27 = true := by decide
theorem g1Cert27_stateOK : stateDeltaOK g1Cert27.delta = true := by decide
theorem g1Cert27_externalOK : g1ExternalOK g1Cert27 = true := by decide
theorem g1Cert27_branchOK : branchOK g1Cert27 = true := by
  unfold branchOK
  rw [g1Cert27_condsOK, g1Cert27_rangeOK, g1Cert27_stateOK]
  rfl

theorem g1Cert28_cond_0 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 38, refs := [.ass 2] } = true := by decide
theorem g1Cert28_cond_1 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 43, refs := [.gate 10, .ass 1, .ass 2, .ass 3] } = true := by decide
theorem g1Cert28_cond_2 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 48, refs := [.gate 10, .ass 0, .ass 1, .ass 2, .ass 3, .ass 4, .ass 20] } = true := by decide
theorem g1Cert28_cond_3 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 76, refs := [.gate 9, .gate 74, .ass 20] } = true := by decide
theorem g1Cert28_cond_4 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 95, refs := [.ass 6, .ass 21] } = true := by decide
theorem g1Cert28_cond_5 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 111, refs := [.gate 77, .gate 109, .ass 21] } = true := by decide
theorem g1Cert28_cond_6 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 120, refs := [.gate 112, .gate 119, .ass 22] } = true := by decide
theorem g1Cert28_cond_7 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 130, refs := [.ass 7, .ass 22] } = true := by decide
theorem g1Cert28_cond_8 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 152, refs := [.gate 145, .gate 146, .ass 23] } = true := by decide
theorem g1Cert28_cond_9 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 163, refs := [.ass 8, .ass 23] } = true := by decide
theorem g1Cert28_cond_10 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 168, refs := [.gate 165, .gate 166, .ass 24] } = true := by decide
theorem g1Cert28_cond_11 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 169, refs := [.ass 9, .ass 24] } = true := by decide
theorem g1Cert28_cond_12 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 250, refs := [.gate 238, .gate 240, .ass 25] } = true := by decide
theorem g1Cert28_cond_13 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 262, refs := [.ass 10, .ass 25] } = true := by decide
theorem g1Cert28_cond_14 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 297, refs := [.gate 274, .gate 276, .ass 26] } = true := by decide
theorem g1Cert28_cond_15 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 331, refs := [.ass 11, .ass 26] } = true := by decide
theorem g1Cert28_cond_16 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 360, refs := [.gate 355, .gate 356, .ass 27] } = true := by decide
theorem g1Cert28_cond_17 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 375, refs := [.ass 12, .ass 27] } = true := by decide
theorem g1Cert28_cond_18 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 387, refs := [.gate 380, .gate 381, .ass 28] } = true := by decide
theorem g1Cert28_cond_19 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 389, refs := [.ass 13, .ass 28] } = true := by decide
theorem g1Cert28_cond_20 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 397, refs := [.gate 393, .gate 394, .ass 29] } = true := by decide
theorem g1Cert28_cond_21 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 398, refs := [.ass 14, .ass 29] } = true := by decide
theorem g1Cert28_cond_22 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 405, refs := [.gate 401, .gate 402, .ass 30] } = true := by decide
theorem g1Cert28_cond_23 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 406, refs := [.ass 15, .ass 30] } = true := by decide
theorem g1Cert28_cond_24 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 413, refs := [.gate 409, .gate 410, .ass 31] } = true := by decide
theorem g1Cert28_cond_25 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 414, refs := [.ass 16, .ass 31] } = true := by decide
theorem g1Cert28_cond_26 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 422, refs := [.gate 417, .gate 418, .ass 32] } = true := by decide
theorem g1Cert28_cond_27 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 423, refs := [.ass 17, .ass 32] } = true := by decide
theorem g1Cert28_cond_28 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 433, refs := [.gate 426, .gate 427, .ass 33] } = true := by decide
theorem g1Cert28_cond_29 :
    condOK g1Cert28.delta g1Cert28.ass { gate := 435, refs := [.ass 18, .ass 33] } = true := by decide

theorem g1Cert28_condsOK : branchCondsOK g1Cert28 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g1Cert28] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1Cert28_cond_0
  · exact g1Cert28_cond_1
  · exact g1Cert28_cond_2
  · exact g1Cert28_cond_3
  · exact g1Cert28_cond_4
  · exact g1Cert28_cond_5
  · exact g1Cert28_cond_6
  · exact g1Cert28_cond_7
  · exact g1Cert28_cond_8
  · exact g1Cert28_cond_9
  · exact g1Cert28_cond_10
  · exact g1Cert28_cond_11
  · exact g1Cert28_cond_12
  · exact g1Cert28_cond_13
  · exact g1Cert28_cond_14
  · exact g1Cert28_cond_15
  · exact g1Cert28_cond_16
  · exact g1Cert28_cond_17
  · exact g1Cert28_cond_18
  · exact g1Cert28_cond_19
  · exact g1Cert28_cond_20
  · exact g1Cert28_cond_21
  · exact g1Cert28_cond_22
  · exact g1Cert28_cond_23
  · exact g1Cert28_cond_24
  · exact g1Cert28_cond_25
  · exact g1Cert28_cond_26
  · exact g1Cert28_cond_27
  · exact g1Cert28_cond_28
  · exact g1Cert28_cond_29

theorem g1Cert28_rangeOK : branchRangeOK g1Cert28 = true := by decide
theorem g1Cert28_stateOK : stateDeltaOK g1Cert28.delta = true := by decide
theorem g1Cert28_externalOK : g1ExternalOK g1Cert28 = true := by decide
theorem g1Cert28_branchOK : branchOK g1Cert28 = true := by
  unfold branchOK
  rw [g1Cert28_condsOK, g1Cert28_rangeOK, g1Cert28_stateOK]
  rfl

end XSinV.Opt.KActivityKernel
