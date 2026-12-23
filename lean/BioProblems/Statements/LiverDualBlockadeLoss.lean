import Mathlib

namespace BioProblems.Statements.LiverDualBlockadeLoss

/- PMC12545015 · Partitioned survival, adverse events and subgroup analysis, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12545015/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_reg0x0 (w : ℝ) : Prop :=
      gain w (10784161/20) (23/20) ≤ gain w (18172069/50) (121/100)

def best_reg0x1 (w : ℝ) : Prop :=
      gain w (18172069/50) (121/100) ≤ gain w (10784161/20) (23/20)

def best_reg1x0 (w : ℝ) : Prop :=
      gain w (8683713/50) (23/20) ≤ gain w (3049233/100) (121/100)

def best_reg1x1 (w : ℝ) : Prop :=
      gain w (3049233/100) (121/100) ≤ gain w (8683713/50) (23/20)

def best_reg2x0 (w : ℝ) : Prop :=
      gain w (13953432/25) (29/25) ≤ gain w (19335123/50) (127/100)

def best_reg2x1 (w : ℝ) : Prop :=
      gain w (19335123/50) (127/100) ≤ gain w (13953432/25) (29/25)

def best_reg3x0 (w : ℝ) : Prop :=
      gain w (4508257/25) (29/25) ≤ gain w (1641257/50) (127/100)

def best_reg3x1 (w : ℝ) : Prop :=
      gain w (1641257/50) (127/100) ≤ gain w (4508257/25) (29/25)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_reg0x0 w :=
  ⟨(0), by norm_num [best_reg0x0, gain]⟩

def best_year0x0 (w : ℝ) : Prop :=
      gain w (10784161/20) (79/50) ≤ gain w (18172069/50) (17/10)

def best_year0x1 (w : ℝ) : Prop :=
      gain w (18172069/50) (17/10) ≤ gain w (10784161/20) (79/50)

def best_year1x0 (w : ℝ) : Prop :=
      gain w (8683713/50) (79/50) ≤ gain w (3049233/100) (17/10)

def best_year1x1 (w : ℝ) : Prop :=
      gain w (3049233/100) (17/10) ≤ gain w (8683713/50) (79/50)

def best_year2x0 (w : ℝ) : Prop :=
      gain w (13953432/25) (8/5) ≤ gain w (19335123/50) (179/100)

def best_year2x1 (w : ℝ) : Prop :=
      gain w (19335123/50) (179/100) ≤ gain w (13953432/25) (8/5)

def best_year3x0 (w : ℝ) : Prop :=
      gain w (4508257/25) (8/5) ≤ gain w (1641257/50) (179/100)

def best_year3x1 (w : ℝ) : Prop :=
      gain w (1641257/50) (179/100) ≤ gain w (4508257/25) (8/5)

end BioProblems.Statements.LiverDualBlockadeLoss
