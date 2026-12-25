import XSinV.Opt.KActivityKernel.G2G7BranchDataList
import XSinV.Opt.KActivityKernel.G2G7Check_g2Branch14
import XSinV.Opt.KActivityKernel.G2G7Check_g2Branch15
import XSinV.Opt.KActivityKernel.G2G7Check_g2Branch16
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch17
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch18
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch19
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch20
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch21
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch22
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch23
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch24
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch25
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch26
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch27
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch28
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch29
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch30
import XSinV.Opt.KActivityKernel.G2G7Check_g7Branch31

/-! All 18 C2 branch checks, imported from small per-branch modules. -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000 in
theorem g2g7BranchOK_true : g2g7Branches.all branchOK = true := by
  simp [g2g7Branches, g2Branch14_branchOK, g2Branch15_branchOK, g2Branch16_branchOK, g7Branch17_branchOK, g7Branch18_branchOK, g7Branch19_branchOK, g7Branch20_branchOK, g7Branch21_branchOK, g7Branch22_branchOK, g7Branch23_branchOK, g7Branch24_branchOK, g7Branch25_branchOK, g7Branch26_branchOK, g7Branch27_branchOK, g7Branch28_branchOK, g7Branch29_branchOK, g7Branch30_branchOK, g7Branch31_branchOK]

theorem g2g7BranchOK_of_mem {c : BranchCert} (hc : c ∈ g2g7Branches) :
    branchOK c = true := by
  exact (List.all_eq_true.mp g2g7BranchOK_true) c hc

end XSinV.Opt.KActivityKernel.G2G7
