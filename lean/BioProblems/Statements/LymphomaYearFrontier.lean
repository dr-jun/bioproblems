import Mathlib

namespace BioProblems.Statements.LymphomaYearFrontier

/- PMC4148552 · Cost-effectiveness, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4148552/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_year0a0 (w : ℝ) : Prop :=
      gain w (76815) (57/25) ≤ gain w (61394) (54/25)

def best_year0a1 (w : ℝ) : Prop :=
      gain w (61394) (54/25) ≤ gain w (76815) (57/25)

def best_year1a0 (w : ℝ) : Prop :=
      gain w (72121) (251/100) ≤ gain w (61860) (237/100)

def best_year1a1 (w : ℝ) : Prop :=
      gain w (61860) (237/100) ≤ gain w (72121) (251/100)

def best_year2a0 (w : ℝ) : Prop :=
      gain w (82149) (51/25) ≤ gain w (62328) (99/50)

def best_year2a1 (w : ℝ) : Prop :=
      gain w (62328) (99/50) ≤ gain w (82149) (51/25)

def best_year3a0 (w : ℝ) : Prop :=
      gain w (80456) (89/50) ≤ gain w (50381) (31/20)

def best_year3a1 (w : ℝ) : Prop :=
      gain w (50381) (31/20) ≤ gain w (80456) (89/50)

def best_year4a0 (w : ℝ) : Prop :=
      gain w (85293) (86/25) ≤ gain w (68995) (159/50)

def best_year4a1 (w : ℝ) : Prop :=
      gain w (68995) (159/50) ≤ gain w (85293) (86/25)

def best_year5a0 (w : ℝ) : Prop :=
      gain w (77453) (97/25) ≤ gain w (68281) (18/5)

def best_year5a1 (w : ℝ) : Prop :=
      gain w (68281) (18/5) ≤ gain w (77453) (97/25)

def best_year6a0 (w : ℝ) : Prop :=
      gain w (90818) (151/50) ≤ gain w (72006) (279/100)

def best_year6a1 (w : ℝ) : Prop :=
      gain w (72006) (279/100) ≤ gain w (90818) (151/50)

def best_year7a0 (w : ℝ) : Prop :=
      gain w (94131) (123/50) ≤ gain w (54114) (21/10)

def best_year7a1 (w : ℝ) : Prop :=
      gain w (54114) (21/10) ≤ gain w (94131) (123/50)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_year0a0 w :=
  ⟨(0), by norm_num [best_year0a0, gain]⟩

end BioProblems.Statements.LymphomaYearFrontier
