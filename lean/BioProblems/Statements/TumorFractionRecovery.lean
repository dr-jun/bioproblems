import Mathlib

namespace BioProblems.Statements.TumorFractionRecovery

/- PMC10560657 · Eqs. 1–10 and 23–24, Identifiability, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10560657/ -/
noncomputable def transfer (r q a : ℝ) : ℝ := r*(1-q)*(1-a)
theorem nonvacuous : ∃ r q a : ℝ, 0 < q ∧ q < 1 ∧ 0 < a ∧ a < 1 ∧
    transfer r q a = 1 := by
  exact ⟨10,4/5,1/2,by norm_num [transfer]⟩

end BioProblems.Statements.TumorFractionRecovery
