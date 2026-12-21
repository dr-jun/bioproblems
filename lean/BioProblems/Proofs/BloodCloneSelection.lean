import BioProblems.Statements.BloodCloneSelection
open BioProblems.Statements.BloodCloneSelection

namespace BioProblems.Proofs.BloodCloneSelection

/- PMC9177428, Supplementary Information pp. 14–15, rsimpop birth–death rates and logistic law · https://doi.org/10.1038/s41586-022-04786-y -/
theorem solution_competition (u Z : ℝ → ℝ) (r m t : ℝ) (hz : 0 < Z t)
    (hu : HasDerivAt u (r*u t) t) (hd : HasDerivAt Z (m*Z t) t) :
    HasDerivAt (share u Z) ((r-m)*share u Z t) t := by
  have e : (r-m)*share u Z t = (r*u t*Z t-u t*(m*Z t))/Z t^2 := by
    unfold share
    field_simp
  rw [e]
  exact hu.div hd hz.ne'

theorem solution_annual (a s : ℝ) :
    (Real.exp (a*s))^365 = Real.exp (365*a*s) := by
  rw [← Real.exp_nat_mul]
  norm_num [mul_assoc]

theorem solution_speed (f r : ℝ) (hr : 0 < r) :
    r*f*(1-f) ≤ r/4 ∧ (r*f*(1-f) = r/4 ↔ f = 1/2) := by
  have e : r/4 - r*f*(1-f) = r*(f-1/2)^2 := by ring
  constructor
  · exact sub_nonneg.mp (e.symm ▸ mul_nonneg hr.le (sq_nonneg (f-1/2)) : 0 ≤ r/4 - r*f*(1-f))
  constructor
  · intro h
    have he : r*(f-1/2)^2 = 0 := by linarith
    have he' := (mul_eq_zero.mp he).resolve_left hr.ne'
    nlinarith
  · intro h
    rw [h]
    ring

end BioProblems.Proofs.BloodCloneSelection
