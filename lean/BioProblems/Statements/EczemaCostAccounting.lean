import Mathlib

namespace BioProblems.Statements.EczemaCostAccounting

/- PMC11557786 · Model structure, ICER definition, Tables 5–6 and scenario analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11557786/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_moderate0 (w : ℝ) : Prop :=
      gain w (758967) (393/500) ≤ gain w (747515) (193/250)

def best_moderate1 (w : ℝ) : Prop :=
      gain w (747515) (193/250) ≤ gain w (758967) (393/500)

def best_allCase0 (w : ℝ) : Prop :=
      gain w (561245) (833/1000) ≤ gain w (457410) (153/200)

def best_allCase1 (w : ℝ) : Prop :=
      gain w (457410) (153/200) ≤ gain w (561245) (833/1000)

def best_details0 (w : ℝ) : Prop :=
      gain w (550303) (833/1000) ≤ gain w (448346) (153/200)

def best_details1 (w : ℝ) : Prop :=
      gain w (448346) (153/200) ≤ gain w (550303) (833/1000)

def best_parts0 (w : ℝ) : Prop :=
      gain w (634926) (393/500) ≤ gain w (622021) (193/250)

def best_parts1 (w : ℝ) : Prop :=
      gain w (622021) (193/250) ≤ gain w (634926) (393/500)

def best_partsAll0 (w : ℝ) : Prop :=
      gain w (449800) (833/1000) ≤ gain w (329340) (153/200)

def best_partsAll1 (w : ℝ) : Prop :=
      gain w (329340) (153/200) ≤ gain w (449800) (833/1000)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_moderate0 w :=
  ⟨(0), by norm_num [best_moderate0, gain]⟩

end BioProblems.Statements.EczemaCostAccounting
