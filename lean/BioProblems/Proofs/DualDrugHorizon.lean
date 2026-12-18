import BioProblems.Statements.DualDrugHorizon

open BioProblems.Statements.DualDrugHorizon

/- Eqs. (1), (7)–(13), (21)–(23), Remark 4 and numerical comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8675840.1/PMC8675840.1.xml -/
namespace BioProblems.Proofs.DualDrugHorizon
noncomputable section

theorem solution_missing (x a y c : ℝ) (hx : 0 < x) (ha : 0 < a) (hy : 0 < y)
    (hc : 0 < c) : killDerivative x a y c < 0 := by
  exact div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by positivity)
theorem solution_adjoint (x a y c p : ℝ) (h : x+a ≠ 0) :
    -p*killDerivative x a y c*(a+x) = p*c*x*y := by
  unfold killDerivative
  have hh : a+x ≠ 0 := by rwa [add_comm]
  field_simp
theorem solution_horizon (w p x : ℝ) (hp : 0 ≤ p) (hw : 0 < w) (hx : 0 < x) :
    0 < w*x^2+p*x := by positivity
theorem solution_variance (x y w : ℝ) (h : 0 ≤ w) :
    w*((x+y)/2)^2 ≤ (w*x^2+w*y^2)/2 := by
  linarith [mul_nonneg h (sq_nonneg (x-y)),show w*(x-y)^2=w*x^2-2*w*x*y+w*y^2 by ring]

end
end BioProblems.Proofs.DualDrugHorizon
