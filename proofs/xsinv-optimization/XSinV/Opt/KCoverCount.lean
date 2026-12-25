import XSinV.Opt.KCover

set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

/-!
# Exact finite K count table, kernel-checked

`kcount t` counts the 1024 normalized coordinates accepted by `KPred t`.
`K_table_counts` proves all 64 per-type counts by kernel reduction (`decide`),
not by sampling.  The list `expected` matches the audited `K_cover_table.json`
order `(q0,q3,q4,C,A,D)`; the JSON bit masks are cross-checked separately by a
bounded workspace script and are not imported as axioms.
-/

namespace XSinV.Opt

def KType.ofNat (n : Nat) : KType :=
  { q0 := n.testBit 0
    q3 := n.testBit 1
    q4 := n.testBit 2
    C := n.testBit 3
    A := n.testBit 4
    D := n.testBit 5 }

def kcount (t : KType) : Nat :=
  (List.finRange 1024).countP (fun n => KPred t (BitVec.ofNat 10 n.val))

def kExpectedSizes : List Nat :=
  [640, 384, 320, 192, 320, 192, 160, 96,
   512, 512, 256, 256, 256, 256, 128, 128,
   320, 192, 160, 96, 160, 96, 80, 48,
   256, 256, 128, 128, 128, 128, 64, 64,
   320, 192, 160, 96, 160, 96, 80, 48,
   256, 256, 128, 128, 128, 128, 64, 64,
   640, 384, 320, 192, 320, 192, 160, 96,
   512, 512, 256, 256, 256, 256, 128, 128]

/-- Exact K count for each of the 64 types, in kernel index order. -/
theorem K_table_counts :
    (List.finRange 64).map (fun n => kcount (KType.ofNat n.val)) =
      kExpectedSizes := by
  decide

theorem K_table_sum : kExpectedSizes.sum = 13824 := by decide

theorem K_table_mean : kExpectedSizes.sum = 64 * 216 := by decide

def kHistogram : List (Nat × Nat) :=
  [48, 64, 80, 96, 128, 160, 192, 256, 320, 384, 512, 640].map
    (fun s => (s, kExpectedSizes.count s))

theorem K_table_histogram :
    kHistogram =
      [(48, 2), (64, 4), (80, 2), (96, 6), (128, 12), (160, 6),
       (192, 6), (256, 12), (320, 6), (384, 2), (512, 4), (640, 2)] := by
  decide

/-- Arithmetic for the audited global count: 13,824 type/coordinate pairs,
each occurring on `2^24` `W`-cosets among the `2^40` guesses.  The multiplicity
`2^24` is the audited rank-16 linear-algebra statement, not proved in this file. -/
theorem K_total_arithmetic :
    kExpectedSizes.sum * (2 ^ 24) = 231928233984 ∧
      231928233984 = 216 * (2 ^ 30) ∧
      231928233984 = (27 * (2 ^ 40)) / 128 := by
  decide

end XSinV.Opt
