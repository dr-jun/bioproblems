import Mathlib

namespace BioProblems.Statements.BreastLowWeibull

/- PMC10204055 · Model structure and survival extrapolation, Tables 1 and 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10204055/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_low0x0 (w : ℝ) : Prop :=
      gain w (149222) (47/100) ≤ gain w (0) (0)

def best_low0x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (149222) (47/100)

def best_low1x0 (w : ℝ) : Prop :=
      gain w (120327) (17/50) ≤ gain w (0) (0)

def best_low1x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (120327) (17/50)

def best_low2x0 (w : ℝ) : Prop :=
      gain w (194869) (3/4) ≤ gain w (0) (0)

def best_low2x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (194869) (3/4)

def best_low3x0 (w : ℝ) : Prop :=
      gain w (149222) (53/100) ≤ gain w (0) (0)

def best_low3x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (149222) (53/100)

def best_low4x0 (w : ℝ) : Prop :=
      gain w (149222) (63/100) ≤ gain w (0) (0)

def best_low4x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (149222) (63/100)

def best_low5x0 (w : ℝ) : Prop :=
      gain w (149222) (17/25) ≤ gain w (0) (0)

def best_low5x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (149222) (17/25)

def best_low6x0 (w : ℝ) : Prop :=
      gain w (92695) (47/100) ≤ gain w (0) (0)

def best_low6x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (92695) (47/100)

def best_low7x0 (w : ℝ) : Prop :=
      gain w (70698) (47/100) ≤ gain w (0) (0)

def best_low7x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (70698) (47/100)

def best_low8x0 (w : ℝ) : Prop :=
      gain w (36169) (47/100) ≤ gain w (0) (0)

def best_low8x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (36169) (47/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_low0x0 w :=
  ⟨(0), by norm_num [best_low0x0, gain]⟩

end BioProblems.Statements.BreastLowWeibull
