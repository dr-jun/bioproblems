import Mathlib

namespace BioProblems.Statements.SmallCellImagingShift

/- PMC12162963 · Survival distributions, adverse event disutilities, Table 1 and 3, Scenario analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC12162963/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_case0x0 (w : ℝ) : Prop :=
      gain w (23902) (101/100) ≤ gain w (15451) (37/50)

def best_case0x1 (w : ℝ) : Prop :=
      gain w (15451) (37/50) ≤ gain w (23902) (101/100)

def best_case1x0 (w : ℝ) : Prop :=
      gain w (3246687/100) (101/100) ≤ gain w (1097547/50) (37/50)

def best_case1x1 (w : ℝ) : Prop :=
      gain w (1097547/50) (37/50) ≤ gain w (3246687/100) (101/100)

def best_case2x0 (w : ℝ) : Prop :=
      gain w (2953777/100) (101/100) ≤ gain w (1067893/50) (37/50)

def best_case2x1 (w : ℝ) : Prop :=
      gain w (1067893/50) (37/50) ≤ gain w (2953777/100) (101/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_case0x0 w :=
  ⟨(0), by norm_num [best_case0x0, gain]⟩

end BioProblems.Statements.SmallCellImagingShift
