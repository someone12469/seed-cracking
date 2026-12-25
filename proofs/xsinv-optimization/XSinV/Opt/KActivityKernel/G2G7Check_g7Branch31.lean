import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g7Branch31 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g7Branch31_cond_0 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 61, refs := [.gate 19, .ass 11] } = true := by decide
theorem g7Branch31_cond_1 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 64, refs := [.ass 0, .ass 11] } = true := by decide
theorem g7Branch31_cond_2 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 69, refs := [.gate 66, .ass 12] } = true := by decide
theorem g7Branch31_cond_3 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 135, refs := [.ass 2, .ass 12] } = true := by decide
theorem g7Branch31_cond_4 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 142, refs := [.gate 137, .ass 13] } = true := by decide
theorem g7Branch31_cond_5 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 177, refs := [.gate 143, .ass 14] } = true := by decide
theorem g7Branch31_cond_6 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 185, refs := [.ass 3, .ass 13] } = true := by decide
theorem g7Branch31_cond_7 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 189, refs := [.ass 4, .ass 14] } = true := by decide
theorem g7Branch31_cond_8 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 196, refs := [.gate 191, .ass 15] } = true := by decide
theorem g7Branch31_cond_9 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 197, refs := [.ass 5, .ass 15] } = true := by decide
theorem g7Branch31_cond_10 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 199, refs := [.ass 6, .ass 16] } = true := by decide
theorem g7Branch31_cond_11 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 201, refs := [.ass 7, .ass 17] } = true := by decide
theorem g7Branch31_cond_12 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 203, refs := [.ass 8, .ass 18] } = true := by decide
theorem g7Branch31_cond_13 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 205, refs := [.ass 9, .ass 19] } = true := by decide
theorem g7Branch31_cond_14 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 265, refs := [.gate 236, .ass 16] } = true := by decide
theorem g7Branch31_cond_15 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 334, refs := [.gate 272, .ass 17] } = true := by decide
theorem g7Branch31_cond_16 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 377, refs := [.gate 352, .gate 353, .ass 18] } = true := by decide
theorem g7Branch31_cond_17 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 390, refs := [.gate 384, .ass 19] } = true := by decide
theorem g7Branch31_cond_18 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 465, refs := [.gate 445, .gate 446, .ass 20] } = true := by decide
theorem g7Branch31_cond_19 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 473, refs := [.gate 471, .gate 472, .ass 21] } = true := by decide
theorem g7Branch31_cond_20 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 500, refs := [.gate 412, .gate 496, .ass 22] } = true := by decide
theorem g7Branch31_cond_21 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 526, refs := [.gate 421, .gate 520, .ass 23] } = true := by decide
theorem g7Branch31_cond_22 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 528, refs := [.gate 431, .gate 527, .ass 24] } = true := by decide
theorem g7Branch31_cond_23 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 530, refs := [.gate 420, .gate 529, .ass 25] } = true := by decide
theorem g7Branch31_cond_24 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 532, refs := [.gate 430, .gate 531, .ass 26] } = true := by decide
theorem g7Branch31_cond_25 :
    condOK g7Branch31.delta g7Branch31.ass { gate := 534, refs := [.gate 437, .gate 533, .ass 27] } = true := by decide

theorem g7Branch31_condsOK : branchCondsOK g7Branch31 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g7Branch31] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g7Branch31_cond_0
  · exact g7Branch31_cond_1
  · exact g7Branch31_cond_2
  · exact g7Branch31_cond_3
  · exact g7Branch31_cond_4
  · exact g7Branch31_cond_5
  · exact g7Branch31_cond_6
  · exact g7Branch31_cond_7
  · exact g7Branch31_cond_8
  · exact g7Branch31_cond_9
  · exact g7Branch31_cond_10
  · exact g7Branch31_cond_11
  · exact g7Branch31_cond_12
  · exact g7Branch31_cond_13
  · exact g7Branch31_cond_14
  · exact g7Branch31_cond_15
  · exact g7Branch31_cond_16
  · exact g7Branch31_cond_17
  · exact g7Branch31_cond_18
  · exact g7Branch31_cond_19
  · exact g7Branch31_cond_20
  · exact g7Branch31_cond_21
  · exact g7Branch31_cond_22
  · exact g7Branch31_cond_23
  · exact g7Branch31_cond_24
  · exact g7Branch31_cond_25
theorem g7Branch31_rangeOK : branchRangeOK g7Branch31 = true := by decide
theorem g7Branch31_stateOK : stateDeltaOK g7Branch31.delta = true := by decide
theorem g7Branch31_branchOK : branchOK g7Branch31 = true := by
  unfold branchOK
  rw [g7Branch31_condsOK, g7Branch31_rangeOK, g7Branch31_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
