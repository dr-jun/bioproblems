import Mathlib

namespace BioProblems.Statements.ArthritisBiosimilarSequence

/- PMC11208978 · Model inputs, QALY mapping, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11208978/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_life0 (w : ℝ) : Prop :=
      gain w (152326) (307/20) ≤ gain w (154632) (741/50) ∧
      gain w (145419) (311/20) ≤ gain w (154632) (741/50)

def best_life1 (w : ℝ) : Prop :=
      gain w (154632) (741/50) ≤ gain w (152326) (307/20) ∧
      gain w (145419) (311/20) ≤ gain w (152326) (307/20)

def best_life2 (w : ℝ) : Prop :=
      gain w (154632) (741/50) ≤ gain w (145419) (311/20) ∧
      gain w (152326) (307/20) ≤ gain w (145419) (311/20)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_life2 w :=
  ⟨(0), by norm_num [best_life2, gain]⟩

end BioProblems.Statements.ArthritisBiosimilarSequence
