import Mathlib

namespace BioProblems.Statements.LiverDualPriceThreshold

/- PMC12078126 · Partitioned survival model and results, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12078126/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_china0 (w : ℝ) : Prop :=
      gain w (527251/20) (8/5) ≤ gain w (432009/20) (63/50)

def best_china1 (w : ℝ) : Prop :=
      gain w (432009/20) (63/50) ≤ gain w (527251/20) (8/5)

def best_us0 (w : ℝ) : Prop :=
      gain w (28978547/100) (8/5) ≤ gain w (19708499/100) (63/50)

def best_us1 (w : ℝ) : Prop :=
      gain w (19708499/100) (63/50) ≤ gain w (28978547/100) (8/5)

def best_disc0x0 (w : ℝ) : Prop :=
      gain w (1244029/25) (17/50) ≤ gain w (0) (0)

def best_disc0x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (1244029/25) (17/50)

def best_disc1x0 (w : ℝ) : Prop :=
      gain w (6407421/100) (17/50) ≤ gain w (0) (0)

def best_disc1x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (6407421/100) (17/50)

def best_disc2x0 (w : ℝ) : Prop :=
      gain w (3919369/50) (17/50) ≤ gain w (0) (0)

def best_disc2x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (3919369/50) (17/50)

def best_disc3x0 (w : ℝ) : Prop :=
      gain w (2521613/50) (17/50) ≤ gain w (0) (0)

def best_disc3x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (2521613/50) (17/50)

def best_disc4x0 (w : ℝ) : Prop :=
      gain w (2525617/50) (17/50) ≤ gain w (0) (0)

def best_disc4x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (2525617/50) (17/50)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_china0 w :=
  ⟨(0), by norm_num [best_china0, gain]⟩

end BioProblems.Statements.LiverDualPriceThreshold
