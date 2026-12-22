import Mathlib

namespace BioProblems.Statements.BreastHerTwoRegions

/- PMC9619174 · Model inputs, Table 2 and supplementary eTable 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9619174/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_us0 (w : ℝ) : Prop :=
      gain w (575978) (2177/500) ≤ gain w (553669) (1341/500)

def best_us1 (w : ℝ) : Prop :=
      gain w (553669) (1341/500) ≤ gain w (575978) (2177/500)

def best_china0 (w : ℝ) : Prop :=
      gain w (578419) (2177/500) ≤ gain w (267389) (1341/500)

def best_china1 (w : ℝ) : Prop :=
      gain w (267389) (1341/500) ≤ gain w (578419) (2177/500)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_us0 w :=
  ⟨(0), by norm_num [best_us0, gain]⟩

end BioProblems.Statements.BreastHerTwoRegions
