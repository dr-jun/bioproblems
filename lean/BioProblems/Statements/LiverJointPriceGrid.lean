import Mathlib

namespace BioProblems.Statements.LiverJointPriceGrid

/- PMC13418480 · INHB and INMB equations, survival transformations, Tables 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13418480/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_model0x0 (w : ℝ) : Prop :=
      gain w (5859549/100) (109/50) ≤ gain w (103031/10) (5/4)

def best_model0x1 (w : ℝ) : Prop :=
      gain w (103031/10) (5/4) ≤ gain w (5859549/100) (109/50)

def best_model1x0 (w : ℝ) : Prop :=
      gain w (1353799/25) (41/20) ≤ gain w (100791/10) (61/50)

def best_model1x1 (w : ℝ) : Prop :=
      gain w (100791/10) (61/50) ≤ gain w (1353799/25) (41/20)

def best_model2x0 (w : ℝ) : Prop :=
      gain w (5125773/100) (39/20) ≤ gain w (993159/100) (6/5)

def best_model2x1 (w : ℝ) : Prop :=
      gain w (993159/100) (6/5) ≤ gain w (5125773/100) (39/20)

def best_model3x0 (w : ℝ) : Prop :=
      gain w (424379/10) (109/50) ≤ gain w (103031/10) (5/4)

def best_model3x1 (w : ℝ) : Prop :=
      gain w (103031/10) (5/4) ≤ gain w (424379/10) (109/50)

def best_model4x0 (w : ℝ) : Prop :=
      gain w (1679893/25) (249/100) ≤ gain w (1104239/100) (67/50)

def best_model4x1 (w : ℝ) : Prop :=
      gain w (1104239/100) (67/50) ≤ gain w (1679893/25) (249/100)

def best_model5x0 (w : ℝ) : Prop :=
      gain w (4456059/100) (201/100) ≤ gain w (180561/20) (11/10)

def best_model5x1 (w : ℝ) : Prop :=
      gain w (180561/20) (11/10) ≤ gain w (4456059/100) (201/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_model0x0 w :=
  ⟨(0), by norm_num [best_model0x0, gain]⟩

end BioProblems.Statements.LiverJointPriceGrid
