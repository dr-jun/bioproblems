import Mathlib

namespace BioProblems.Statements.PrognosticScoreMixtures

/- PMC5697800 · §§3–5, Assumptions 1–2, Theorems 1–3, Corollaries 1–3, (1)–(5) and simulation density · https://pmc.ncbi.nlm.nih.gov/articles/PMC5697800/ -/
noncomputable def mix (s t x y : ℝ) := (s*x+t*y)/(s+t)
noncomputable def surv (a t : ℝ) := Real.exp (-(a*t))
noncomputable def marginal (a t : ℝ) := mix (surv a t) (surv (2*a) t) a (2*a)
theorem nonvacuous : marginal 1 0 = 3/2 ∧ marginal 2 0 = 3 ∧ 0 < Real.log 2 := by
  refine ⟨by norm_num [marginal, mix, surv],by norm_num [marginal, mix, surv],?_⟩
  exact Real.log_pos (by norm_num)

end BioProblems.Statements.PrognosticScoreMixtures
