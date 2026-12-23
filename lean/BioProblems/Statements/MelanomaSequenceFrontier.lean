import Mathlib

namespace BioProblems.Statements.MelanomaSequenceFrontier

/- PMC9777106 · Multistate model, area under survival curves, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9777106/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_mut0 (w : ℝ) : Prop :=
      gain w (446766) (12/5) ≤ gain w (502045) (16/5) ∧
      gain w (558168) (2) ≤ gain w (502045) (16/5) ∧
      gain w (435702) (12/5) ≤ gain w (502045) (16/5) ∧
      gain w (375736) (5/2) ≤ gain w (502045) (16/5)

def best_mut1 (w : ℝ) : Prop :=
      gain w (502045) (16/5) ≤ gain w (446766) (12/5) ∧
      gain w (558168) (2) ≤ gain w (446766) (12/5) ∧
      gain w (435702) (12/5) ≤ gain w (446766) (12/5) ∧
      gain w (375736) (5/2) ≤ gain w (446766) (12/5)

def best_mut2 (w : ℝ) : Prop :=
      gain w (502045) (16/5) ≤ gain w (558168) (2) ∧
      gain w (446766) (12/5) ≤ gain w (558168) (2) ∧
      gain w (435702) (12/5) ≤ gain w (558168) (2) ∧
      gain w (375736) (5/2) ≤ gain w (558168) (2)

def best_mut3 (w : ℝ) : Prop :=
      gain w (502045) (16/5) ≤ gain w (435702) (12/5) ∧
      gain w (446766) (12/5) ≤ gain w (435702) (12/5) ∧
      gain w (558168) (2) ≤ gain w (435702) (12/5) ∧
      gain w (375736) (5/2) ≤ gain w (435702) (12/5)

def best_mut4 (w : ℝ) : Prop :=
      gain w (502045) (16/5) ≤ gain w (375736) (5/2) ∧
      gain w (446766) (12/5) ≤ gain w (375736) (5/2) ∧
      gain w (558168) (2) ≤ gain w (375736) (5/2) ∧
      gain w (435702) (12/5) ≤ gain w (375736) (5/2)

def best_wild0 (w : ℝ) : Prop :=
      gain w (351590) (8/5) ≤ gain w (178726) (13/10) ∧
      gain w (190322) (7/5) ≤ gain w (178726) (13/10) ∧
      gain w (151475) (11/10) ≤ gain w (178726) (13/10)

def best_wild1 (w : ℝ) : Prop :=
      gain w (178726) (13/10) ≤ gain w (351590) (8/5) ∧
      gain w (190322) (7/5) ≤ gain w (351590) (8/5) ∧
      gain w (151475) (11/10) ≤ gain w (351590) (8/5)

def best_wild2 (w : ℝ) : Prop :=
      gain w (178726) (13/10) ≤ gain w (190322) (7/5) ∧
      gain w (351590) (8/5) ≤ gain w (190322) (7/5) ∧
      gain w (151475) (11/10) ≤ gain w (190322) (7/5)

def best_wild3 (w : ℝ) : Prop :=
      gain w (178726) (13/10) ≤ gain w (151475) (11/10) ∧
      gain w (351590) (8/5) ≤ gain w (151475) (11/10) ∧
      gain w (190322) (7/5) ≤ gain w (151475) (11/10)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_mut0 w :=
  ⟨(1263090/7), by norm_num [best_mut0, gain]⟩

def best_yearMut0 (w : ℝ) : Prop :=
      gain w (446766) (16/5) ≤ gain w (502045) (479/120) ∧
      gain w (558168) (59/20) ≤ gain w (502045) (479/120) ∧
      gain w (435702) (83/24) ≤ gain w (502045) (479/120) ∧
      gain w (375736) (403/120) ≤ gain w (502045) (479/120)

def best_yearMut1 (w : ℝ) : Prop :=
      gain w (502045) (479/120) ≤ gain w (446766) (16/5) ∧
      gain w (558168) (59/20) ≤ gain w (446766) (16/5) ∧
      gain w (435702) (83/24) ≤ gain w (446766) (16/5) ∧
      gain w (375736) (403/120) ≤ gain w (446766) (16/5)

def best_yearMut2 (w : ℝ) : Prop :=
      gain w (502045) (479/120) ≤ gain w (558168) (59/20) ∧
      gain w (446766) (16/5) ≤ gain w (558168) (59/20) ∧
      gain w (435702) (83/24) ≤ gain w (558168) (59/20) ∧
      gain w (375736) (403/120) ≤ gain w (558168) (59/20)

def best_yearMut3 (w : ℝ) : Prop :=
      gain w (502045) (479/120) ≤ gain w (435702) (83/24) ∧
      gain w (446766) (16/5) ≤ gain w (435702) (83/24) ∧
      gain w (558168) (59/20) ≤ gain w (435702) (83/24) ∧
      gain w (375736) (403/120) ≤ gain w (435702) (83/24)

def best_yearMut4 (w : ℝ) : Prop :=
      gain w (502045) (479/120) ≤ gain w (375736) (403/120) ∧
      gain w (446766) (16/5) ≤ gain w (375736) (403/120) ∧
      gain w (558168) (59/20) ≤ gain w (375736) (403/120) ∧
      gain w (435702) (83/24) ≤ gain w (375736) (403/120)

def best_yearWild0 (w : ℝ) : Prop :=
      gain w (351590) (133/60) ≤ gain w (178726) (227/120) ∧
      gain w (190322) (241/120) ≤ gain w (178726) (227/120) ∧
      gain w (151475) (17/10) ≤ gain w (178726) (227/120)

def best_yearWild1 (w : ℝ) : Prop :=
      gain w (178726) (227/120) ≤ gain w (351590) (133/60) ∧
      gain w (190322) (241/120) ≤ gain w (351590) (133/60) ∧
      gain w (151475) (17/10) ≤ gain w (351590) (133/60)

def best_yearWild2 (w : ℝ) : Prop :=
      gain w (178726) (227/120) ≤ gain w (190322) (241/120) ∧
      gain w (351590) (133/60) ≤ gain w (190322) (241/120) ∧
      gain w (151475) (17/10) ≤ gain w (190322) (241/120)

def best_yearWild3 (w : ℝ) : Prop :=
      gain w (178726) (227/120) ≤ gain w (151475) (17/10) ∧
      gain w (351590) (133/60) ≤ gain w (151475) (17/10) ∧
      gain w (190322) (241/120) ≤ gain w (151475) (17/10)

end BioProblems.Statements.MelanomaSequenceFrontier
