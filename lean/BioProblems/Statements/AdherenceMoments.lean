import Mathlib

namespace BioProblems.Statements.AdherenceMoments

/- 2102.05442 · Main theorem, Appendix Corollaries 1–3 and largest-concentration theorem, published p. 17 -/
noncomputable def coeff (a p : ℝ) : ℝ := 1-a+2*a^2*p*(1-p)
noncomputable def lin (a p : ℝ) : ℝ := a*(2-p-a*p)
noncomputable def gap (a p b : ℝ) : ℝ := coeff a p*b^2-2*lin a p*b
noncomputable def cycle (d e z : ℝ) : ℝ := z^2 / d - 2*z / e

theorem nonvacuous : coeff (1/2) (1/2) = 5/8 ∧ gap (1/2) (1/2) 1 < 0 := by
  norm_num [coeff,gap,lin]

end BioProblems.Statements.AdherenceMoments
