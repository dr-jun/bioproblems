import Mathlib

namespace BioProblems.Statements.ThaiRenalProgression

/- PMC11696104 · Transition probabilities, ICER equation and Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11696104/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_lifetime0 (w : ℝ) : Prop :=
      gain w (600489) (383/100) ≤ gain w (530282) (7/2) ∧
      gain w (577313) (97/25) ≤ gain w (530282) (7/2) ∧
      gain w (599537) (391/100) ≤ gain w (530282) (7/2)

def best_lifetime1 (w : ℝ) : Prop :=
      gain w (530282) (7/2) ≤ gain w (600489) (383/100) ∧
      gain w (577313) (97/25) ≤ gain w (600489) (383/100) ∧
      gain w (599537) (391/100) ≤ gain w (600489) (383/100)

def best_lifetime2 (w : ℝ) : Prop :=
      gain w (530282) (7/2) ≤ gain w (577313) (97/25) ∧
      gain w (600489) (383/100) ≤ gain w (577313) (97/25) ∧
      gain w (599537) (391/100) ≤ gain w (577313) (97/25)

def best_lifetime3 (w : ℝ) : Prop :=
      gain w (530282) (7/2) ≤ gain w (599537) (391/100) ∧
      gain w (600489) (383/100) ≤ gain w (599537) (391/100) ∧
      gain w (577313) (97/25) ≤ gain w (599537) (391/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_lifetime0 w :=
  ⟨(0), by norm_num [best_lifetime0, gain]⟩

def best_yearTotal0 (w : ℝ) : Prop :=
      gain w (600489) (97/20) ≤ gain w (530282) (443/100) ∧
      gain w (577313) (491/100) ≤ gain w (530282) (443/100) ∧
      gain w (599537) (99/20) ≤ gain w (530282) (443/100)

def best_yearTotal1 (w : ℝ) : Prop :=
      gain w (530282) (443/100) ≤ gain w (600489) (97/20) ∧
      gain w (577313) (491/100) ≤ gain w (600489) (97/20) ∧
      gain w (599537) (99/20) ≤ gain w (600489) (97/20)

def best_yearTotal2 (w : ℝ) : Prop :=
      gain w (530282) (443/100) ≤ gain w (577313) (491/100) ∧
      gain w (600489) (97/20) ≤ gain w (577313) (491/100) ∧
      gain w (599537) (99/20) ≤ gain w (577313) (491/100)

def best_yearTotal3 (w : ℝ) : Prop :=
      gain w (530282) (443/100) ≤ gain w (599537) (99/20) ∧
      gain w (600489) (97/20) ≤ gain w (599537) (99/20) ∧
      gain w (577313) (491/100) ≤ gain w (599537) (99/20)

end BioProblems.Statements.ThaiRenalProgression
