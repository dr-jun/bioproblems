import Mathlib

namespace BioProblems.Statements.TeenMedicationHorizons

/- PMC10472196 · Statistical Analysis, Table 2, eMethods in Supplement 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10472196/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_months0 (w : ℝ) : Prop :=
      gain w (20828) (359/500) ≤ gain w (5052) (357/500) ∧
      gain w (7082) (719/1000) ≤ gain w (5052) (357/500) ∧
      gain w (7212) (721/1000) ≤ gain w (5052) (357/500) ∧
      gain w (21610) (363/500) ≤ gain w (5052) (357/500)

def best_months1 (w : ℝ) : Prop :=
      gain w (5052) (357/500) ≤ gain w (20828) (359/500) ∧
      gain w (7082) (719/1000) ≤ gain w (20828) (359/500) ∧
      gain w (7212) (721/1000) ≤ gain w (20828) (359/500) ∧
      gain w (21610) (363/500) ≤ gain w (20828) (359/500)

def best_months2 (w : ℝ) : Prop :=
      gain w (5052) (357/500) ≤ gain w (7082) (719/1000) ∧
      gain w (20828) (359/500) ≤ gain w (7082) (719/1000) ∧
      gain w (7212) (721/1000) ≤ gain w (7082) (719/1000) ∧
      gain w (21610) (363/500) ≤ gain w (7082) (719/1000)

def best_months3 (w : ℝ) : Prop :=
      gain w (5052) (357/500) ≤ gain w (7212) (721/1000) ∧
      gain w (20828) (359/500) ≤ gain w (7212) (721/1000) ∧
      gain w (7082) (719/1000) ≤ gain w (7212) (721/1000) ∧
      gain w (21610) (363/500) ≤ gain w (7212) (721/1000)

def best_months4 (w : ℝ) : Prop :=
      gain w (5052) (357/500) ≤ gain w (21610) (363/500) ∧
      gain w (20828) (359/500) ≤ gain w (21610) (363/500) ∧
      gain w (7082) (719/1000) ≤ gain w (21610) (363/500) ∧
      gain w (7212) (721/1000) ≤ gain w (21610) (363/500)

def best_two0 (w : ℝ) : Prop :=
      gain w (34665) (1307/1000) ≤ gain w (9043) (649/500) ∧
      gain w (11860) (164/125) ≤ gain w (9043) (649/500) ∧
      gain w (11641) (329/250) ≤ gain w (9043) (649/500) ∧
      gain w (37287) (333/250) ≤ gain w (9043) (649/500)

def best_two1 (w : ℝ) : Prop :=
      gain w (9043) (649/500) ≤ gain w (34665) (1307/1000) ∧
      gain w (11860) (164/125) ≤ gain w (34665) (1307/1000) ∧
      gain w (11641) (329/250) ≤ gain w (34665) (1307/1000) ∧
      gain w (37287) (333/250) ≤ gain w (34665) (1307/1000)

def best_two2 (w : ℝ) : Prop :=
      gain w (9043) (649/500) ≤ gain w (11860) (164/125) ∧
      gain w (34665) (1307/1000) ≤ gain w (11860) (164/125) ∧
      gain w (11641) (329/250) ≤ gain w (11860) (164/125) ∧
      gain w (37287) (333/250) ≤ gain w (11860) (164/125)

def best_two3 (w : ℝ) : Prop :=
      gain w (9043) (649/500) ≤ gain w (11641) (329/250) ∧
      gain w (34665) (1307/1000) ≤ gain w (11641) (329/250) ∧
      gain w (11860) (164/125) ≤ gain w (11641) (329/250) ∧
      gain w (37287) (333/250) ≤ gain w (11641) (329/250)

def best_two4 (w : ℝ) : Prop :=
      gain w (9043) (649/500) ≤ gain w (37287) (333/250) ∧
      gain w (34665) (1307/1000) ≤ gain w (37287) (333/250) ∧
      gain w (11860) (164/125) ≤ gain w (37287) (333/250) ∧
      gain w (11641) (329/250) ≤ gain w (37287) (333/250)

def best_five0 (w : ℝ) : Prop :=
      gain w (74769) (31/10) ≤ gain w (21732) (767/250) ∧
      gain w (26404) (3117/1000) ≤ gain w (21732) (767/250) ∧
      gain w (25086) (3127/1000) ≤ gain w (21732) (767/250) ∧
      gain w (84064) (3181/1000) ≤ gain w (21732) (767/250)

def best_five1 (w : ℝ) : Prop :=
      gain w (21732) (767/250) ≤ gain w (74769) (31/10) ∧
      gain w (26404) (3117/1000) ≤ gain w (74769) (31/10) ∧
      gain w (25086) (3127/1000) ≤ gain w (74769) (31/10) ∧
      gain w (84064) (3181/1000) ≤ gain w (74769) (31/10)

def best_five2 (w : ℝ) : Prop :=
      gain w (21732) (767/250) ≤ gain w (26404) (3117/1000) ∧
      gain w (74769) (31/10) ≤ gain w (26404) (3117/1000) ∧
      gain w (25086) (3127/1000) ≤ gain w (26404) (3117/1000) ∧
      gain w (84064) (3181/1000) ≤ gain w (26404) (3117/1000)

def best_five3 (w : ℝ) : Prop :=
      gain w (21732) (767/250) ≤ gain w (25086) (3127/1000) ∧
      gain w (74769) (31/10) ≤ gain w (25086) (3127/1000) ∧
      gain w (26404) (3117/1000) ≤ gain w (25086) (3127/1000) ∧
      gain w (84064) (3181/1000) ≤ gain w (25086) (3127/1000)

def best_five4 (w : ℝ) : Prop :=
      gain w (21732) (767/250) ≤ gain w (84064) (3181/1000) ∧
      gain w (74769) (31/10) ≤ gain w (84064) (3181/1000) ∧
      gain w (26404) (3117/1000) ≤ gain w (84064) (3181/1000) ∧
      gain w (25086) (3127/1000) ≤ gain w (84064) (3181/1000)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_months0 w :=
  ⟨(0), by norm_num [best_months0, gain]⟩

end BioProblems.Statements.TeenMedicationHorizons
