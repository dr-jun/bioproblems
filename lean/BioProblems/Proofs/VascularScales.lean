import BioProblems.Statements.VascularScales
open BioProblems.Statements.VascularScales

namespace BioProblems.Proofs.VascularScales

/- PMC8668387 · Methods, equations 1–4, multivariable discrimination · https://pmc-oa-opendata.s3.amazonaws.com/PMC8668387.1/PMC8668387.1.xml -/
theorem solution_scale (p a b k : ℝ) (hp : 0 < p) (hk : 0 < k) :
    normalizedBranchError (k*p) (k*a) (k*b) = normalizedBranchError p a b := by
  unfold normalizedBranchError
  field_simp

theorem solution_sign_loss : |(1:ℝ)-2*(1/8)| = |1-2*(7/8)| ∧ (1:ℝ)-2*(7/8) < 0 := by
  norm_num

theorem solution_cut (x y : ℝ) (hy : 0 < y) : 1 ≤ x/y ↔ y ≤ x := by
  rw [le_div_iff₀ hy, one_mul]

theorem solution_missing (x : ℝ) (hx : 0 < x) : ¬ ∃ q : ℝ, x=q*0 := by
  simp [hx.ne']

theorem solution_box (j n K : ℝ) (hn : n ≤ K) (hj : 0 < j)
    (he : 0 < n) : Real.log n/j ≤ Real.log K/j := by
  exact div_le_div_of_nonneg_right (Real.log_le_log he hn) hj.le

theorem solution_height (u v : ℝ) :
    (1:ℝ)*0+0*1+u*v = u*v ∧ (1:ℝ)*0+0*1 = 0 := by norm_num

end BioProblems.Proofs.VascularScales
