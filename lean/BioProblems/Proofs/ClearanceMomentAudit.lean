import BioProblems.Statements.ClearanceMomentAudit
open BioProblems.Statements.ClearanceMomentAudit

namespace BioProblems.Proofs.ClearanceMomentAudit

/- PMC8635542 · Table 1 and metabolic stability half-life and intrinsic clearance formulas · https://pmc.ncbi.nlm.nih.gov/articles/PMC8635542/ -/
theorem solution_triplicate (a b c : ℝ) :
    deltaSum a b c = 3*(a^2+b^2+c^2)-(a+b+c)^2 ∧
    a*b = ((a+b)/2)^2-((a-b)/2)^2 := by
  unfold deltaSum
  constructor <;> ring

theorem solution_reciprocal (x y K : ℝ) (hx : 0 < x) (hy : 0 < y) :
    K/x-K/y = K*(y-x)/(x*y) := by field_simp

theorem solution_bound_mean (a b c u : ℝ) (h : a+b+c = 0)
    (h' : a^2+b^2+c^2 = 2*u^2) : 3*((a+b)/2)^2 ≤ u^2 ∧ ((a-b)/2)^2 ≤ u^2 := by
  have e : c = -(a+b) := by linarith
  rw [e] at h'
  constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b)]

theorem solution_rounding :
    (23.315*59.425 - 2/3*3.465*6.125 : ℝ)*3.455 >
      (23.325+0.58*3.465)^2*6.125 ∧
    ((27.345-0.58*2.155)^2-2.155^2 : ℝ)*5.635 >
      27.355*50.685*2.155 := by norm_num

end BioProblems.Proofs.ClearanceMomentAudit
