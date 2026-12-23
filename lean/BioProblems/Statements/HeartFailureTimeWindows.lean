import Mathlib

namespace BioProblems.Statements.HeartFailureTimeWindows

/- PMC11893398 · Model construction, Costs and utilities, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11893398/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_window0x0 (w : ℝ) : Prop :=
      gain w (52207/20) (153/500) ≤ gain w (255853/100) (301/1000)

def best_window0x1 (w : ℝ) : Prop :=
      gain w (255853/100) (301/1000) ≤ gain w (52207/20) (153/500)

def best_window1x0 (w : ℝ) : Prop :=
      gain w (497711/100) (579/1000) ≤ gain w (486173/100) (567/1000)

def best_window1x1 (w : ℝ) : Prop :=
      gain w (486173/100) (567/1000) ≤ gain w (497711/100) (579/1000)

def best_window2x0 (w : ℝ) : Prop :=
      gain w (355557/50) (33/40) ≤ gain w (690621/100) (803/1000)

def best_window2x1 (w : ℝ) : Prop :=
      gain w (690621/100) (803/1000) ≤ gain w (355557/50) (33/40)

def best_window3x0 (w : ℝ) : Prop :=
      gain w (452271/50) (1047/1000) ≤ gain w (874469/100) (507/500)

def best_window3x1 (w : ℝ) : Prop :=
      gain w (874469/100) (507/500) ≤ gain w (452271/50) (1047/1000)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_window0x0 w :=
  ⟨(0), by norm_num [best_window0x0, gain]⟩

def best_year0x0 (w : ℝ) : Prop :=
      gain w (52207/20) (113/250) ≤ gain w (255853/100) (89/200)

def best_year0x1 (w : ℝ) : Prop :=
      gain w (255853/100) (89/200) ≤ gain w (52207/20) (113/250)

def best_year1x0 (w : ℝ) : Prop :=
      gain w (497711/100) (431/500) ≤ gain w (486173/100) (843/1000)

def best_year1x1 (w : ℝ) : Prop :=
      gain w (486173/100) (843/1000) ≤ gain w (497711/100) (431/500)

def best_year2x0 (w : ℝ) : Prop :=
      gain w (355557/50) (309/250) ≤ gain w (690621/100) (601/500)

def best_year2x1 (w : ℝ) : Prop :=
      gain w (690621/100) (601/500) ≤ gain w (355557/50) (309/250)

def best_year3x0 (w : ℝ) : Prop :=
      gain w (452271/50) (789/500) ≤ gain w (874469/100) (191/125)

def best_year3x1 (w : ℝ) : Prop :=
      gain w (874469/100) (191/125) ≤ gain w (452271/50) (789/500)

end BioProblems.Statements.HeartFailureTimeWindows
