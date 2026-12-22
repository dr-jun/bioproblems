import Mathlib

namespace BioProblems.Statements.FootUlcerThresholds

/- PMC9856772 · Economic Evaluation, Table 2, Supplement 1 eTables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9856772/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_five0 (w : ℝ) : Prop :=
      gain w (9781) (18701/5000) ≤ gain w (9210) (37019/10000)

def best_five1 (w : ℝ) : Prop :=
      gain w (9210) (37019/10000) ≤ gain w (9781) (18701/5000)

def best_one0 (w : ℝ) : Prop :=
      gain w (143) (3/200) ≤ gain w (0) (0)

def best_one1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (143) (3/200)

def best_sub0a0 (w : ℝ) : Prop :=
      gain w (714) (37/1000) ≤ gain w (0) (0)

def best_sub0a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (714) (37/1000)

def best_sub1a0 (w : ℝ) : Prop :=
      gain w (-94) (43/1000) ≤ gain w (0) (0)

def best_sub1a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-94) (43/1000)

def best_sub2a0 (w : ℝ) : Prop :=
      gain w (1201) (17/500) ≤ gain w (0) (0)

def best_sub2a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (1201) (17/500)

def best_sub3a0 (w : ℝ) : Prop :=
      gain w (-877) (6/125) ≤ gain w (0) (0)

def best_sub3a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-877) (6/125)

def best_sub4a0 (w : ℝ) : Prop :=
      gain w (591) (19/500) ≤ gain w (0) (0)

def best_sub4a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (591) (19/500)

def best_sub5a0 (w : ℝ) : Prop :=
      gain w (-976) (49/1000) ≤ gain w (0) (0)

def best_sub5a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-976) (49/1000)

def best_sub6a0 (w : ℝ) : Prop :=
      gain w (1126) (17/500) ≤ gain w (0) (0)

def best_sub6a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (1126) (17/500)

def best_sub7a0 (w : ℝ) : Prop :=
      gain w (-886) (6/125) ≤ gain w (0) (0)

def best_sub7a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-886) (6/125)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_five0 w :=
  ⟨(0), by norm_num [best_five0, gain]⟩

end BioProblems.Statements.FootUlcerThresholds
