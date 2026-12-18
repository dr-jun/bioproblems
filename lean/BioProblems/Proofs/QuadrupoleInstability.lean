import BioProblems.Statements.QuadrupoleInstability

open BioProblems.Statements.QuadrupoleInstability

/- (1.1)–(1.5), result1, result2, principle, 8 eigenvalues and d eigenvalue
   https://arxiv.org/src/2601.15647 -/
namespace BioProblems.Proofs.QuadrupoleInstability
noncomputable section

theorem solution_split (a : ℝ) (h : a ≠ 0) :
    (modeSlope a).1*(modeSlope a).2 < 0 := by
  simp only [modeSlope]
  nlinarith [sq_pos_of_ne_zero h]
theorem solution_growth (x y : ℝ) (h : x*y < 0) : 0 < -x ∨ 0 < -y := by
  by_contra! b
  exact (not_lt.mpr (mul_nonneg (by linarith [b.1] : 0 ≤ x) (by linarith [b.2] : 0 ≤ y))) h
theorem solution_biaxial (a b : ℝ) (h : b= -(a/2)) : b-a= -3*a/2 := by linarith
theorem solution_axis (a b : ℝ) (h : b= -(a/2)) : b+a=a/2 := by linarith

end
end BioProblems.Proofs.QuadrupoleInstability
