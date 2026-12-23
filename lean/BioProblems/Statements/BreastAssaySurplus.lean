import Mathlib

namespace BioProblems.Statements.BreastAssaySurplus

/- PMC10334609 · Scope and model assumptions, Tables 1–3, Results and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC10334609/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_genome0 (w : ℝ) : Prop :=
      gain w (11071) (381/100) ≤ gain w (13446) (15/4) ∧
      gain w (12892) (379/100) ≤ gain w (13446) (15/4)

def best_genome1 (w : ℝ) : Prop :=
      gain w (13446) (15/4) ≤ gain w (11071) (381/100) ∧
      gain w (12892) (379/100) ≤ gain w (11071) (381/100)

def best_genome2 (w : ℝ) : Prop :=
      gain w (13446) (15/4) ≤ gain w (12892) (379/100) ∧
      gain w (11071) (381/100) ≤ gain w (12892) (379/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_genome1 w :=
  ⟨(0), by norm_num [best_genome1, gain]⟩

def best_yearGen0 (w : ℝ) : Prop :=
      gain w (11071) (433/100) ≤ gain w (13446) (109/25) ∧
      gain w (12892) (217/50) ≤ gain w (13446) (109/25)

def best_yearGen1 (w : ℝ) : Prop :=
      gain w (13446) (109/25) ≤ gain w (11071) (433/100) ∧
      gain w (12892) (217/50) ≤ gain w (11071) (433/100)

def best_yearGen2 (w : ℝ) : Prop :=
      gain w (13446) (109/25) ≤ gain w (12892) (217/50) ∧
      gain w (11071) (433/100) ≤ gain w (12892) (217/50)

end BioProblems.Statements.BreastAssaySurplus
