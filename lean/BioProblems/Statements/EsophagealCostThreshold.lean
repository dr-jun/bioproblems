import Mathlib

namespace BioProblems.Statements.EsophagealCostThreshold

/- PMC10657759 · Economic analysis, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10657759/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_initial0 (w : ℝ) : Prop :=
      gain w (2645077/100) (27/20) ≤ gain w (333743/20) (89/100)

def best_initial1 (w : ℝ) : Prop :=
      gain w (333743/20) (89/100) ≤ gain w (2645077/100) (27/20)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_initial0 w :=
  ⟨(0), by norm_num [best_initial0, gain]⟩

end BioProblems.Statements.EsophagealCostThreshold
