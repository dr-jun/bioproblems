import BioProblems.Statements.WishboneBranchKernel
open BioProblems.Statements.WishboneBranchKernel

namespace BioProblems.Proofs.WishboneBranchKernel

/- PMC4900897, Online Methods, Eqs. (1)–(14), lymphoid progenitor example · https://pmc.ncbi.nlm.nih.gov/articles/PMC4900897/ -/
theorem solution_same (x y : ℝ) (h : x≤y) : branchResidual x y (y-x)=0 := by
  simp [branchResidual,abs_of_nonneg (sub_nonneg.mpr h)]

theorem solution_opposite (u x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    branchResidual (u+x) (u+y) (x+y)=2*min x y := by
  unfold branchResidual
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonneg (show 0≤u+y-(u+x) by linarith),abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right h,abs_of_nonpos (show u+y-(u+x)≤0 by linarith),abs_of_nonneg (by linarith)]
    ring

theorem solution_sign_counter : (-(2:ℝ))/(-2)=1 ∧ (-(2:ℝ))/|(-2:ℝ)|= -1 := by norm_num

theorem solution_normalize (x y z : ℝ) (h : 0<x+y) :
    (x*z+y*z)/(x+y)=z := by rw [div_eq_iff h.ne']; ring

theorem solution_negative (x y : ℝ) (hx : x<0) (hy : y≠0) : x/|y|<0 :=
  div_neg_of_neg_of_pos hx (abs_pos.mpr hy)

end BioProblems.Proofs.WishboneBranchKernel
