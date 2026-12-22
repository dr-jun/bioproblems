import BioProblems.Statements.ActinOrderCorrection
open BioProblems.Statements.ActinOrderCorrection

namespace BioProblems.Proofs.ActinOrderCorrection

/- PMC10347367 · Fig. 3a–e and preceding F-actin orientation order formula · https://pmc.ncbi.nlm.nih.gov/articles/PMC10347367/ -/
theorem solution_uninformative (x : ℝ) :
    Real.sqrt (Real.sin (2*x)^2 + Real.cos (2*x)^2) = 1 := by
  rw [Real.sin_sq_add_cos_sq,Real.sqrt_one]

theorem solution_perpendicular : score 0 (Real.pi/2)=0 ∧ score 0 0=1 := by
  norm_num [score,show 2*(Real.pi/2)=Real.pi by ring]

theorem solution_corrected (x y : ℝ) : score x y=Real.cos (x-y)^2 := by
  have h := Real.cos_two_mul (x-y)
  rw [mul_sub,Real.cos_sub] at h
  unfold score
  linear_combination (Real.sin_sq_add_cos_sq (2*x))/4 +
    (Real.sin_sq_add_cos_sq (2*y))/4 + h/2

theorem solution_invariant (x y : ℝ) : score (x+Real.pi) y=score x y := by
  rw [solution_corrected,solution_corrected,add_sub_right_comm,Real.cos_add_pi,neg_sq]

theorem solution_upper (x y : ℝ) : score x y ≤ 1 := by
  rw [solution_corrected]
  nlinarith [Real.sin_sq_add_cos_sq (x-y),sq_nonneg (Real.sin (x-y))]

end BioProblems.Proofs.ActinOrderCorrection
