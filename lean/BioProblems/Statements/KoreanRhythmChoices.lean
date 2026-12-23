import Mathlib

namespace BioProblems.Statements.KoreanRhythmChoices

/- PMC6881713 · Effectiveness, cost-effectiveness and Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6881713/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_rate0 (w : ℝ) : Prop :=
      gain w (7208) (15) ≤ gain w (8707) (12) ∧
      gain w (8618) (14) ≤ gain w (8707) (12) ∧
      gain w (9477) (13) ≤ gain w (8707) (12) ∧
      gain w (9518) (13) ≤ gain w (8707) (12) ∧
      gain w (10023) (14) ≤ gain w (8707) (12) ∧
      gain w (13084) (10) ≤ gain w (8707) (12) ∧
      gain w (13487) (11) ≤ gain w (8707) (12) ∧
      gain w (13868) (13) ≤ gain w (8707) (12)

def best_rate1 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (7208) (15) ∧
      gain w (8618) (14) ≤ gain w (7208) (15) ∧
      gain w (9477) (13) ≤ gain w (7208) (15) ∧
      gain w (9518) (13) ≤ gain w (7208) (15) ∧
      gain w (10023) (14) ≤ gain w (7208) (15) ∧
      gain w (13084) (10) ≤ gain w (7208) (15) ∧
      gain w (13487) (11) ≤ gain w (7208) (15) ∧
      gain w (13868) (13) ≤ gain w (7208) (15)

def best_rate2 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (8618) (14) ∧
      gain w (7208) (15) ≤ gain w (8618) (14) ∧
      gain w (9477) (13) ≤ gain w (8618) (14) ∧
      gain w (9518) (13) ≤ gain w (8618) (14) ∧
      gain w (10023) (14) ≤ gain w (8618) (14) ∧
      gain w (13084) (10) ≤ gain w (8618) (14) ∧
      gain w (13487) (11) ≤ gain w (8618) (14) ∧
      gain w (13868) (13) ≤ gain w (8618) (14)

def best_rate3 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (9477) (13) ∧
      gain w (7208) (15) ≤ gain w (9477) (13) ∧
      gain w (8618) (14) ≤ gain w (9477) (13) ∧
      gain w (9518) (13) ≤ gain w (9477) (13) ∧
      gain w (10023) (14) ≤ gain w (9477) (13) ∧
      gain w (13084) (10) ≤ gain w (9477) (13) ∧
      gain w (13487) (11) ≤ gain w (9477) (13) ∧
      gain w (13868) (13) ≤ gain w (9477) (13)

def best_rate4 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (9518) (13) ∧
      gain w (7208) (15) ≤ gain w (9518) (13) ∧
      gain w (8618) (14) ≤ gain w (9518) (13) ∧
      gain w (9477) (13) ≤ gain w (9518) (13) ∧
      gain w (10023) (14) ≤ gain w (9518) (13) ∧
      gain w (13084) (10) ≤ gain w (9518) (13) ∧
      gain w (13487) (11) ≤ gain w (9518) (13) ∧
      gain w (13868) (13) ≤ gain w (9518) (13)

def best_rate5 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (10023) (14) ∧
      gain w (7208) (15) ≤ gain w (10023) (14) ∧
      gain w (8618) (14) ≤ gain w (10023) (14) ∧
      gain w (9477) (13) ≤ gain w (10023) (14) ∧
      gain w (9518) (13) ≤ gain w (10023) (14) ∧
      gain w (13084) (10) ≤ gain w (10023) (14) ∧
      gain w (13487) (11) ≤ gain w (10023) (14) ∧
      gain w (13868) (13) ≤ gain w (10023) (14)

def best_rate6 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (13084) (10) ∧
      gain w (7208) (15) ≤ gain w (13084) (10) ∧
      gain w (8618) (14) ≤ gain w (13084) (10) ∧
      gain w (9477) (13) ≤ gain w (13084) (10) ∧
      gain w (9518) (13) ≤ gain w (13084) (10) ∧
      gain w (10023) (14) ≤ gain w (13084) (10) ∧
      gain w (13487) (11) ≤ gain w (13084) (10) ∧
      gain w (13868) (13) ≤ gain w (13084) (10)

def best_rate7 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (13487) (11) ∧
      gain w (7208) (15) ≤ gain w (13487) (11) ∧
      gain w (8618) (14) ≤ gain w (13487) (11) ∧
      gain w (9477) (13) ≤ gain w (13487) (11) ∧
      gain w (9518) (13) ≤ gain w (13487) (11) ∧
      gain w (10023) (14) ≤ gain w (13487) (11) ∧
      gain w (13084) (10) ≤ gain w (13487) (11) ∧
      gain w (13868) (13) ≤ gain w (13487) (11)

def best_rate8 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (13868) (13) ∧
      gain w (7208) (15) ≤ gain w (13868) (13) ∧
      gain w (8618) (14) ≤ gain w (13868) (13) ∧
      gain w (9477) (13) ≤ gain w (13868) (13) ∧
      gain w (9518) (13) ≤ gain w (13868) (13) ∧
      gain w (10023) (14) ≤ gain w (13868) (13) ∧
      gain w (13084) (10) ≤ gain w (13868) (13) ∧
      gain w (13487) (11) ≤ gain w (13868) (13)

def best_rhythm0 (w : ℝ) : Prop :=
      gain w (9704) (15) ≤ gain w (9161) (14) ∧
      gain w (10931) (13) ≤ gain w (9161) (14) ∧
      gain w (11282) (14) ≤ gain w (9161) (14) ∧
      gain w (11457) (14) ≤ gain w (9161) (14) ∧
      gain w (11931) (12) ≤ gain w (9161) (14)

def best_rhythm1 (w : ℝ) : Prop :=
      gain w (9161) (14) ≤ gain w (9704) (15) ∧
      gain w (10931) (13) ≤ gain w (9704) (15) ∧
      gain w (11282) (14) ≤ gain w (9704) (15) ∧
      gain w (11457) (14) ≤ gain w (9704) (15) ∧
      gain w (11931) (12) ≤ gain w (9704) (15)

def best_rhythm2 (w : ℝ) : Prop :=
      gain w (9161) (14) ≤ gain w (10931) (13) ∧
      gain w (9704) (15) ≤ gain w (10931) (13) ∧
      gain w (11282) (14) ≤ gain w (10931) (13) ∧
      gain w (11457) (14) ≤ gain w (10931) (13) ∧
      gain w (11931) (12) ≤ gain w (10931) (13)

def best_rhythm3 (w : ℝ) : Prop :=
      gain w (9161) (14) ≤ gain w (11282) (14) ∧
      gain w (9704) (15) ≤ gain w (11282) (14) ∧
      gain w (10931) (13) ≤ gain w (11282) (14) ∧
      gain w (11457) (14) ≤ gain w (11282) (14) ∧
      gain w (11931) (12) ≤ gain w (11282) (14)

def best_rhythm4 (w : ℝ) : Prop :=
      gain w (9161) (14) ≤ gain w (11457) (14) ∧
      gain w (9704) (15) ≤ gain w (11457) (14) ∧
      gain w (10931) (13) ≤ gain w (11457) (14) ∧
      gain w (11282) (14) ≤ gain w (11457) (14) ∧
      gain w (11931) (12) ≤ gain w (11457) (14)

def best_rhythm5 (w : ℝ) : Prop :=
      gain w (9161) (14) ≤ gain w (11931) (12) ∧
      gain w (9704) (15) ≤ gain w (11931) (12) ∧
      gain w (10931) (13) ≤ gain w (11931) (12) ∧
      gain w (11282) (14) ≤ gain w (11931) (12) ∧
      gain w (11457) (14) ≤ gain w (11931) (12)

def best_together0 (w : ℝ) : Prop :=
      gain w (7208) (15) ≤ gain w (8707) (12) ∧
      gain w (8618) (14) ≤ gain w (8707) (12) ∧
      gain w (9477) (13) ≤ gain w (8707) (12) ∧
      gain w (9518) (13) ≤ gain w (8707) (12) ∧
      gain w (10023) (14) ≤ gain w (8707) (12) ∧
      gain w (13084) (10) ≤ gain w (8707) (12) ∧
      gain w (13487) (11) ≤ gain w (8707) (12) ∧
      gain w (13868) (13) ≤ gain w (8707) (12) ∧
      gain w (9161) (14) ≤ gain w (8707) (12) ∧
      gain w (9704) (15) ≤ gain w (8707) (12) ∧
      gain w (10931) (13) ≤ gain w (8707) (12) ∧
      gain w (11282) (14) ≤ gain w (8707) (12) ∧
      gain w (11457) (14) ≤ gain w (8707) (12) ∧
      gain w (11931) (12) ≤ gain w (8707) (12)

def best_together1 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (7208) (15) ∧
      gain w (8618) (14) ≤ gain w (7208) (15) ∧
      gain w (9477) (13) ≤ gain w (7208) (15) ∧
      gain w (9518) (13) ≤ gain w (7208) (15) ∧
      gain w (10023) (14) ≤ gain w (7208) (15) ∧
      gain w (13084) (10) ≤ gain w (7208) (15) ∧
      gain w (13487) (11) ≤ gain w (7208) (15) ∧
      gain w (13868) (13) ≤ gain w (7208) (15) ∧
      gain w (9161) (14) ≤ gain w (7208) (15) ∧
      gain w (9704) (15) ≤ gain w (7208) (15) ∧
      gain w (10931) (13) ≤ gain w (7208) (15) ∧
      gain w (11282) (14) ≤ gain w (7208) (15) ∧
      gain w (11457) (14) ≤ gain w (7208) (15) ∧
      gain w (11931) (12) ≤ gain w (7208) (15)

def best_together2 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (8618) (14) ∧
      gain w (7208) (15) ≤ gain w (8618) (14) ∧
      gain w (9477) (13) ≤ gain w (8618) (14) ∧
      gain w (9518) (13) ≤ gain w (8618) (14) ∧
      gain w (10023) (14) ≤ gain w (8618) (14) ∧
      gain w (13084) (10) ≤ gain w (8618) (14) ∧
      gain w (13487) (11) ≤ gain w (8618) (14) ∧
      gain w (13868) (13) ≤ gain w (8618) (14) ∧
      gain w (9161) (14) ≤ gain w (8618) (14) ∧
      gain w (9704) (15) ≤ gain w (8618) (14) ∧
      gain w (10931) (13) ≤ gain w (8618) (14) ∧
      gain w (11282) (14) ≤ gain w (8618) (14) ∧
      gain w (11457) (14) ≤ gain w (8618) (14) ∧
      gain w (11931) (12) ≤ gain w (8618) (14)

def best_together3 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (9477) (13) ∧
      gain w (7208) (15) ≤ gain w (9477) (13) ∧
      gain w (8618) (14) ≤ gain w (9477) (13) ∧
      gain w (9518) (13) ≤ gain w (9477) (13) ∧
      gain w (10023) (14) ≤ gain w (9477) (13) ∧
      gain w (13084) (10) ≤ gain w (9477) (13) ∧
      gain w (13487) (11) ≤ gain w (9477) (13) ∧
      gain w (13868) (13) ≤ gain w (9477) (13) ∧
      gain w (9161) (14) ≤ gain w (9477) (13) ∧
      gain w (9704) (15) ≤ gain w (9477) (13) ∧
      gain w (10931) (13) ≤ gain w (9477) (13) ∧
      gain w (11282) (14) ≤ gain w (9477) (13) ∧
      gain w (11457) (14) ≤ gain w (9477) (13) ∧
      gain w (11931) (12) ≤ gain w (9477) (13)

def best_together4 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (9518) (13) ∧
      gain w (7208) (15) ≤ gain w (9518) (13) ∧
      gain w (8618) (14) ≤ gain w (9518) (13) ∧
      gain w (9477) (13) ≤ gain w (9518) (13) ∧
      gain w (10023) (14) ≤ gain w (9518) (13) ∧
      gain w (13084) (10) ≤ gain w (9518) (13) ∧
      gain w (13487) (11) ≤ gain w (9518) (13) ∧
      gain w (13868) (13) ≤ gain w (9518) (13) ∧
      gain w (9161) (14) ≤ gain w (9518) (13) ∧
      gain w (9704) (15) ≤ gain w (9518) (13) ∧
      gain w (10931) (13) ≤ gain w (9518) (13) ∧
      gain w (11282) (14) ≤ gain w (9518) (13) ∧
      gain w (11457) (14) ≤ gain w (9518) (13) ∧
      gain w (11931) (12) ≤ gain w (9518) (13)

def best_together5 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (10023) (14) ∧
      gain w (7208) (15) ≤ gain w (10023) (14) ∧
      gain w (8618) (14) ≤ gain w (10023) (14) ∧
      gain w (9477) (13) ≤ gain w (10023) (14) ∧
      gain w (9518) (13) ≤ gain w (10023) (14) ∧
      gain w (13084) (10) ≤ gain w (10023) (14) ∧
      gain w (13487) (11) ≤ gain w (10023) (14) ∧
      gain w (13868) (13) ≤ gain w (10023) (14) ∧
      gain w (9161) (14) ≤ gain w (10023) (14) ∧
      gain w (9704) (15) ≤ gain w (10023) (14) ∧
      gain w (10931) (13) ≤ gain w (10023) (14) ∧
      gain w (11282) (14) ≤ gain w (10023) (14) ∧
      gain w (11457) (14) ≤ gain w (10023) (14) ∧
      gain w (11931) (12) ≤ gain w (10023) (14)

def best_together6 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (13084) (10) ∧
      gain w (7208) (15) ≤ gain w (13084) (10) ∧
      gain w (8618) (14) ≤ gain w (13084) (10) ∧
      gain w (9477) (13) ≤ gain w (13084) (10) ∧
      gain w (9518) (13) ≤ gain w (13084) (10) ∧
      gain w (10023) (14) ≤ gain w (13084) (10) ∧
      gain w (13487) (11) ≤ gain w (13084) (10) ∧
      gain w (13868) (13) ≤ gain w (13084) (10) ∧
      gain w (9161) (14) ≤ gain w (13084) (10) ∧
      gain w (9704) (15) ≤ gain w (13084) (10) ∧
      gain w (10931) (13) ≤ gain w (13084) (10) ∧
      gain w (11282) (14) ≤ gain w (13084) (10) ∧
      gain w (11457) (14) ≤ gain w (13084) (10) ∧
      gain w (11931) (12) ≤ gain w (13084) (10)

def best_together7 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (13487) (11) ∧
      gain w (7208) (15) ≤ gain w (13487) (11) ∧
      gain w (8618) (14) ≤ gain w (13487) (11) ∧
      gain w (9477) (13) ≤ gain w (13487) (11) ∧
      gain w (9518) (13) ≤ gain w (13487) (11) ∧
      gain w (10023) (14) ≤ gain w (13487) (11) ∧
      gain w (13084) (10) ≤ gain w (13487) (11) ∧
      gain w (13868) (13) ≤ gain w (13487) (11) ∧
      gain w (9161) (14) ≤ gain w (13487) (11) ∧
      gain w (9704) (15) ≤ gain w (13487) (11) ∧
      gain w (10931) (13) ≤ gain w (13487) (11) ∧
      gain w (11282) (14) ≤ gain w (13487) (11) ∧
      gain w (11457) (14) ≤ gain w (13487) (11) ∧
      gain w (11931) (12) ≤ gain w (13487) (11)

def best_together8 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (13868) (13) ∧
      gain w (7208) (15) ≤ gain w (13868) (13) ∧
      gain w (8618) (14) ≤ gain w (13868) (13) ∧
      gain w (9477) (13) ≤ gain w (13868) (13) ∧
      gain w (9518) (13) ≤ gain w (13868) (13) ∧
      gain w (10023) (14) ≤ gain w (13868) (13) ∧
      gain w (13084) (10) ≤ gain w (13868) (13) ∧
      gain w (13487) (11) ≤ gain w (13868) (13) ∧
      gain w (9161) (14) ≤ gain w (13868) (13) ∧
      gain w (9704) (15) ≤ gain w (13868) (13) ∧
      gain w (10931) (13) ≤ gain w (13868) (13) ∧
      gain w (11282) (14) ≤ gain w (13868) (13) ∧
      gain w (11457) (14) ≤ gain w (13868) (13) ∧
      gain w (11931) (12) ≤ gain w (13868) (13)

def best_together9 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (9161) (14) ∧
      gain w (7208) (15) ≤ gain w (9161) (14) ∧
      gain w (8618) (14) ≤ gain w (9161) (14) ∧
      gain w (9477) (13) ≤ gain w (9161) (14) ∧
      gain w (9518) (13) ≤ gain w (9161) (14) ∧
      gain w (10023) (14) ≤ gain w (9161) (14) ∧
      gain w (13084) (10) ≤ gain w (9161) (14) ∧
      gain w (13487) (11) ≤ gain w (9161) (14) ∧
      gain w (13868) (13) ≤ gain w (9161) (14) ∧
      gain w (9704) (15) ≤ gain w (9161) (14) ∧
      gain w (10931) (13) ≤ gain w (9161) (14) ∧
      gain w (11282) (14) ≤ gain w (9161) (14) ∧
      gain w (11457) (14) ≤ gain w (9161) (14) ∧
      gain w (11931) (12) ≤ gain w (9161) (14)

def best_together10 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (9704) (15) ∧
      gain w (7208) (15) ≤ gain w (9704) (15) ∧
      gain w (8618) (14) ≤ gain w (9704) (15) ∧
      gain w (9477) (13) ≤ gain w (9704) (15) ∧
      gain w (9518) (13) ≤ gain w (9704) (15) ∧
      gain w (10023) (14) ≤ gain w (9704) (15) ∧
      gain w (13084) (10) ≤ gain w (9704) (15) ∧
      gain w (13487) (11) ≤ gain w (9704) (15) ∧
      gain w (13868) (13) ≤ gain w (9704) (15) ∧
      gain w (9161) (14) ≤ gain w (9704) (15) ∧
      gain w (10931) (13) ≤ gain w (9704) (15) ∧
      gain w (11282) (14) ≤ gain w (9704) (15) ∧
      gain w (11457) (14) ≤ gain w (9704) (15) ∧
      gain w (11931) (12) ≤ gain w (9704) (15)

def best_together11 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (10931) (13) ∧
      gain w (7208) (15) ≤ gain w (10931) (13) ∧
      gain w (8618) (14) ≤ gain w (10931) (13) ∧
      gain w (9477) (13) ≤ gain w (10931) (13) ∧
      gain w (9518) (13) ≤ gain w (10931) (13) ∧
      gain w (10023) (14) ≤ gain w (10931) (13) ∧
      gain w (13084) (10) ≤ gain w (10931) (13) ∧
      gain w (13487) (11) ≤ gain w (10931) (13) ∧
      gain w (13868) (13) ≤ gain w (10931) (13) ∧
      gain w (9161) (14) ≤ gain w (10931) (13) ∧
      gain w (9704) (15) ≤ gain w (10931) (13) ∧
      gain w (11282) (14) ≤ gain w (10931) (13) ∧
      gain w (11457) (14) ≤ gain w (10931) (13) ∧
      gain w (11931) (12) ≤ gain w (10931) (13)

def best_together12 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (11282) (14) ∧
      gain w (7208) (15) ≤ gain w (11282) (14) ∧
      gain w (8618) (14) ≤ gain w (11282) (14) ∧
      gain w (9477) (13) ≤ gain w (11282) (14) ∧
      gain w (9518) (13) ≤ gain w (11282) (14) ∧
      gain w (10023) (14) ≤ gain w (11282) (14) ∧
      gain w (13084) (10) ≤ gain w (11282) (14) ∧
      gain w (13487) (11) ≤ gain w (11282) (14) ∧
      gain w (13868) (13) ≤ gain w (11282) (14) ∧
      gain w (9161) (14) ≤ gain w (11282) (14) ∧
      gain w (9704) (15) ≤ gain w (11282) (14) ∧
      gain w (10931) (13) ≤ gain w (11282) (14) ∧
      gain w (11457) (14) ≤ gain w (11282) (14) ∧
      gain w (11931) (12) ≤ gain w (11282) (14)

def best_together13 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (11457) (14) ∧
      gain w (7208) (15) ≤ gain w (11457) (14) ∧
      gain w (8618) (14) ≤ gain w (11457) (14) ∧
      gain w (9477) (13) ≤ gain w (11457) (14) ∧
      gain w (9518) (13) ≤ gain w (11457) (14) ∧
      gain w (10023) (14) ≤ gain w (11457) (14) ∧
      gain w (13084) (10) ≤ gain w (11457) (14) ∧
      gain w (13487) (11) ≤ gain w (11457) (14) ∧
      gain w (13868) (13) ≤ gain w (11457) (14) ∧
      gain w (9161) (14) ≤ gain w (11457) (14) ∧
      gain w (9704) (15) ≤ gain w (11457) (14) ∧
      gain w (10931) (13) ≤ gain w (11457) (14) ∧
      gain w (11282) (14) ≤ gain w (11457) (14) ∧
      gain w (11931) (12) ≤ gain w (11457) (14)

def best_together14 (w : ℝ) : Prop :=
      gain w (8707) (12) ≤ gain w (11931) (12) ∧
      gain w (7208) (15) ≤ gain w (11931) (12) ∧
      gain w (8618) (14) ≤ gain w (11931) (12) ∧
      gain w (9477) (13) ≤ gain w (11931) (12) ∧
      gain w (9518) (13) ≤ gain w (11931) (12) ∧
      gain w (10023) (14) ≤ gain w (11931) (12) ∧
      gain w (13084) (10) ≤ gain w (11931) (12) ∧
      gain w (13487) (11) ≤ gain w (11931) (12) ∧
      gain w (13868) (13) ≤ gain w (11931) (12) ∧
      gain w (9161) (14) ≤ gain w (11931) (12) ∧
      gain w (9704) (15) ≤ gain w (11931) (12) ∧
      gain w (10931) (13) ≤ gain w (11931) (12) ∧
      gain w (11282) (14) ≤ gain w (11931) (12) ∧
      gain w (11457) (14) ≤ gain w (11931) (12)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_rate1 w :=
  ⟨(0), by norm_num [best_rate1, gain]⟩

end BioProblems.Statements.KoreanRhythmChoices
