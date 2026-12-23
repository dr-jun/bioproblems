import Mathlib

namespace BioProblems.Statements.ArthritisUtilitySquare

/- PMC8217482 · Mortality and quality of life equations 1–2, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217482/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_base0 (w : ℝ) : Prop :=
      gain w (95820) (613/50) ≤ gain w (69158) (961/100)

def best_base1 (w : ℝ) : Prop :=
      gain w (69158) (961/100) ≤ gain w (95820) (613/50)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_base0 w :=
  ⟨(0), by norm_num [best_base0, gain]⟩

end BioProblems.Statements.ArthritisUtilitySquare
