import Mathlib

namespace BioProblems.Statements.LiverAntibodyBenefit

/- PMC10417160 · Economic evaluation and main outcome Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10417160/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_outside0 (w : ℝ) : Prop :=
      gain w (1115882/25) (13/10) ≤ gain w (270831/10) (97/100)

def best_outside1 (w : ℝ) : Prop :=
      gain w (270831/10) (97/100) ≤ gain w (1115882/25) (13/10)

def best_covered0 (w : ℝ) : Prop :=
      gain w (4239933/100) (13/10) ≤ gain w (2432341/100) (97/100)

def best_covered1 (w : ℝ) : Prop :=
      gain w (2432341/100) (97/100) ≤ gain w (4239933/100) (13/10)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_outside0 w :=
  ⟨(0), by norm_num [best_outside0, gain]⟩

end BioProblems.Statements.LiverAntibodyBenefit
