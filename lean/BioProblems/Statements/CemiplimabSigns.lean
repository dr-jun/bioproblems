import Mathlib

namespace BioProblems.Statements.CemiplimabSigns

/- PMC10409993 · Markov model, Weibull parameters, Tables 1, 3 and 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10409993/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_overall0 (w : ℝ) : Prop :=
      gain w (90558) (57/50) ≤ gain w (10891) (83/100)

def best_overall1 (w : ℝ) : Prop :=
      gain w (10891) (83/100) ≤ gain w (90558) (57/50)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_overall0 w :=
  ⟨(0), by norm_num [best_overall0, gain]⟩

def best_year0x0 (w : ℝ) : Prop :=
      gain w (90558) (249/100) ≤ gain w (10891) (183/100)

def best_year0x1 (w : ℝ) : Prop :=
      gain w (10891) (183/100) ≤ gain w (90558) (249/100)

end BioProblems.Statements.CemiplimabSigns
