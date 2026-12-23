import Mathlib

namespace BioProblems.Statements.PharmacistPressureCost

/- PMC10625044 · Model and cost-effectiveness outcomes, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10625044/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_discounted0 (w : ℝ) : Prop :=
      gain w (179485) (62/5) ≤ gain w (189648) (59/5)

def best_discounted1 (w : ℝ) : Prop :=
      gain w (189648) (59/5) ≤ gain w (179485) (62/5)

def best_gross0 (w : ℝ) : Prop :=
      gain w (262593) (167/10) ≤ gain w (276218) (157/10)

def best_gross1 (w : ℝ) : Prop :=
      gain w (276218) (157/10) ≤ gain w (262593) (167/10)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_discounted1 w :=
  ⟨(0), by norm_num [best_discounted1, gain]⟩

end BioProblems.Statements.PharmacistPressureCost
