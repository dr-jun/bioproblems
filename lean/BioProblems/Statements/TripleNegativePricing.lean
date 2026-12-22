import Mathlib

namespace BioProblems.Statements.TripleNegativePricing

/- PMC10308729 · Base-case analysis, Table 2, supplementary eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10308729/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_all0 (w : ℝ) : Prop :=
      gain w (395470) (7297/10000) ≤ gain w (102433) (4957/10000)

def best_all1 (w : ℝ) : Prop :=
      gain w (102433) (4957/10000) ≤ gain w (395470) (7297/10000)

def best_noBM0 (w : ℝ) : Prop :=
      gain w (418402) (7779/10000) ≤ gain w (108453) (2573/5000)

def best_noBM1 (w : ℝ) : Prop :=
      gain w (108453) (2573/5000) ≤ gain w (418402) (7779/10000)

def best_scenario0a0 (w : ℝ) : Prop :=
      gain w (313206) (29/50) ≤ gain w (90083) (11/25)

def best_scenario0a1 (w : ℝ) : Prop :=
      gain w (90083) (11/25) ≤ gain w (313206) (29/50)

def best_scenario1a0 (w : ℝ) : Prop :=
      gain w (395933) (73/100) ≤ gain w (102030) (49/100)

def best_scenario1a1 (w : ℝ) : Prop :=
      gain w (102030) (49/100) ≤ gain w (395933) (73/100)

def best_scenario2a0 (w : ℝ) : Prop :=
      gain w (252807) (13/25) ≤ gain w (68482) (37/100)

def best_scenario2a1 (w : ℝ) : Prop :=
      gain w (68482) (37/100) ≤ gain w (252807) (13/25)

def best_scenario3a0 (w : ℝ) : Prop :=
      gain w (388153) (18/25) ≤ gain w (93339) (23/50)

def best_scenario3a1 (w : ℝ) : Prop :=
      gain w (93339) (23/50) ≤ gain w (388153) (18/25)

def best_scenario4a0 (w : ℝ) : Prop :=
      gain w (396396) (73/100) ≤ gain w (98871) (12/25)

def best_scenario4a1 (w : ℝ) : Prop :=
      gain w (98871) (12/25) ≤ gain w (396396) (73/100)

def best_scenario5a0 (w : ℝ) : Prop :=
      gain w (343591) (73/100) ≤ gain w (86466) (1/2)

def best_scenario5a1 (w : ℝ) : Prop :=
      gain w (86466) (1/2) ≤ gain w (343591) (73/100)

def best_scenario6a0 (w : ℝ) : Prop :=
      gain w (266728) (73/100) ≤ gain w (62215) (49/100)

def best_scenario6a1 (w : ℝ) : Prop :=
      gain w (62215) (49/100) ≤ gain w (266728) (73/100)

def best_scenario7a0 (w : ℝ) : Prop :=
      gain w (332035) (73/100) ≤ gain w (101978) (1/2)

def best_scenario7a1 (w : ℝ) : Prop :=
      gain w (101978) (1/2) ≤ gain w (332035) (73/100)

def best_scenario8a0 (w : ℝ) : Prop :=
      gain w (231689) (73/100) ≤ gain w (102499) (1/2)

def best_scenario8a1 (w : ℝ) : Prop :=
      gain w (102499) (1/2) ≤ gain w (231689) (73/100)

def best_scenario9a0 (w : ℝ) : Prop :=
      gain w (134557) (73/100) ≤ gain w (102410) (1/2)

def best_scenario9a1 (w : ℝ) : Prop :=
      gain w (102410) (1/2) ≤ gain w (134557) (73/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_all0 w :=
  ⟨(0), by norm_num [best_all0, gain]⟩

end BioProblems.Statements.TripleNegativePricing
