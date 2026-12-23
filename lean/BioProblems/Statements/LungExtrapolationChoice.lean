import Mathlib

namespace BioProblems.Statements.LungExtrapolationChoice

/- PMC8784520 · Survival extrapolation, Measurement of effectiveness, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8784520/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_surv0x0 (w : ℝ) : Prop :=
      gain w (341237) (81/25) ≤ gain w (159055) (54/25)

def best_surv0x1 (w : ℝ) : Prop :=
      gain w (159055) (54/25) ≤ gain w (341237) (81/25)

def best_surv1x0 (w : ℝ) : Prop :=
      gain w (363726) (97/20) ≤ gain w (163546) (51/20)

def best_surv1x1 (w : ℝ) : Prop :=
      gain w (163546) (51/20) ≤ gain w (363726) (97/20)

def best_surv2x0 (w : ℝ) : Prop :=
      gain w (342253) (313/100) ≤ gain w (172605) (13/4)

def best_surv2x1 (w : ℝ) : Prop :=
      gain w (172605) (13/4) ≤ gain w (342253) (313/100)

def best_surv3x0 (w : ℝ) : Prop :=
      gain w (153892) (19/10) ≤ gain w (150444) (42/25)

def best_surv3x1 (w : ℝ) : Prop :=
      gain w (150444) (42/25) ≤ gain w (153892) (19/10)

def best_surv4x0 (w : ℝ) : Prop :=
      gain w (157332) (11/5) ≤ gain w (152428) (37/20)

def best_surv4x1 (w : ℝ) : Prop :=
      gain w (152428) (37/20) ≤ gain w (157332) (11/5)

def best_surv5x0 (w : ℝ) : Prop :=
      gain w (167647) (317/100) ≤ gain w (166607) (329/100)

def best_surv5x1 (w : ℝ) : Prop :=
      gain w (166607) (329/100) ≤ gain w (167647) (317/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_surv0x0 w :=
  ⟨(0), by norm_num [best_surv0x0, gain]⟩

end BioProblems.Statements.LungExtrapolationChoice
