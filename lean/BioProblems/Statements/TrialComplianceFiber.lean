import Mathlib

namespace BioProblems.Statements.TrialComplianceFiber

/- PMC3631588 · §§2–3 Assumptions 1–8, Eqs. (1)–(2), Thms. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3631588/ -/
noncomputable def cells (p r s : ℝ) : ℝ × ℝ × ℝ :=
  (p*r, (1-p)*s, 1-p*r-(1-p)*s)
noncomputable def mixed (p q r s : ℝ) := cells ((p+q)/2) r s

theorem nonvacuous : cells (1/4) (3/4) (1/2) = (3/16,3/8,7/16) ∧
    (1/4:ℝ) ≠ 3/4 := by norm_num [cells]

end BioProblems.Statements.TrialComplianceFiber
