import Mathlib

namespace BioProblems.Statements.NasopharynxStateTotals

/- PMC7786365 · Model structure and Base-Case Analysis, Table 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7786365/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_total0 (w : ℝ) : Prop :=
      gain w (747371/20) (283/50) ≤ gain w (838664/25) (131/25)

def best_total1 (w : ℝ) : Prop :=
      gain w (838664/25) (131/25) ≤ gain w (747371/20) (283/50)

def best_remission0 (w : ℝ) : Prop :=
      gain w (472734/25) (419/100) ≤ gain w (996517/50) (201/50)

def best_remission1 (w : ℝ) : Prop :=
      gain w (996517/50) (201/50) ≤ gain w (472734/25) (419/100)

def best_progress0 (w : ℝ) : Prop :=
      gain w (1845919/100) (147/100) ≤ gain w (680811/50) (61/50)

def best_progress1 (w : ℝ) : Prop :=
      gain w (680811/50) (61/50) ≤ gain w (1845919/100) (147/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_total0 w :=
  ⟨(0), by norm_num [best_total0, gain]⟩

end BioProblems.Statements.NasopharynxStateTotals
