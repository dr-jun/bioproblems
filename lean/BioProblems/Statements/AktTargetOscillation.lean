import Mathlib

namespace BioProblems.Statements.AktTargetOscillation

/- PMC2634840 · Table 1 rates v₁₁–v₁₅, Figs. 1B, 2–5, 7 and inline equation e001 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2634840/ -/
noncomputable def hill (p : ℝ) := p^4/(16+p^4)
noncomputable def response (k g a b h : ℝ) := k*g*h/(a*b)
noncomputable def kernel (a b t : ℝ) :=
  (Real.exp (-a*t)-Real.exp (-b*t))/(b-a)

theorem nonvacuous : hill 0 = 0 ∧ hill 1 > 2*hill (1/2) := by norm_num [hill]

end BioProblems.Statements.AktTargetOscillation
