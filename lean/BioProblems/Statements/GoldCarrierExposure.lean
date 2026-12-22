import Mathlib

namespace BioProblems.Statements.GoldCarrierExposure

/- PMC4092331 · Pharmacokinetic analysis, Figs. 2–4 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4092331/ -/
noncomputable def exposure (a c l : ℝ) := a+c/l
theorem nonvacuous : ∃ a c l : ℝ, 0 < l ∧ 0 < c ∧ exposure a c l = 7 :=
  ⟨4,6,2,by norm_num [exposure]⟩

end BioProblems.Statements.GoldCarrierExposure
