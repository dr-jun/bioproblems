import BioProblems.Statements.HepaticYttriumAccounting

noncomputable section
namespace BioProblems.Proofs.HepaticYttriumAccounting
open BioProblems.Statements.HepaticYttriumAccounting

theorem solution_split (x y : ℝ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (m*dose x m+n*dose y n)/(m+n)=dose (x+y) (m+n) := by
  unfold dose
  field_simp

theorem solution_allocation (x y t m : ℝ) :
    dose (x+t+(y-t)) m=dose (x+y) m := by ring_nf

theorem solution_mismatch {x y a : ℝ} (hx : 1365 ≤ x) (hy : 1625 ≤ y) (ha : a ≤ 2855) :
    a < x+y := by linarith

theorem solution_corrected :
    (1370:ℝ)+1630 ≠ 2850 ∧ dose (1370+1630) 1028 ∈ Set.Ioo 145 146 ∧
    (2850:ℝ)/(1370+1630)=0.95 ∧ 1-125.3/dose 2850 1028 ∈ Set.Ioo 0.085 0.095 := by
  norm_num [dose,Set.mem_Ioo]

end BioProblems.Proofs.HepaticYttriumAccounting
