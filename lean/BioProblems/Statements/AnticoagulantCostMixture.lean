import Mathlib

namespace BioProblems.Statements.AnticoagulantCostMixture

/- PMC9131923 · Expected and adjusted costs, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9131923/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_unadj0 (w : ℝ) : Prop :=
      gain w (39207) (791/1000) ≤ gain w (24923) (41/50) ∧
      gain w (28542) (233/250) ≤ gain w (24923) (41/50)

def best_unadj1 (w : ℝ) : Prop :=
      gain w (24923) (41/50) ≤ gain w (39207) (791/1000) ∧
      gain w (28542) (233/250) ≤ gain w (39207) (791/1000)

def best_unadj2 (w : ℝ) : Prop :=
      gain w (24923) (41/50) ≤ gain w (28542) (233/250) ∧
      gain w (39207) (791/1000) ≤ gain w (28542) (233/250)

def best_adj0 (w : ℝ) : Prop :=
      gain w (33749) (41/50) ≤ gain w (23097) (417/500) ∧
      gain w (34585) (917/1000) ≤ gain w (23097) (417/500)

def best_adj1 (w : ℝ) : Prop :=
      gain w (23097) (417/500) ≤ gain w (33749) (41/50) ∧
      gain w (34585) (917/1000) ≤ gain w (33749) (41/50)

def best_adj2 (w : ℝ) : Prop :=
      gain w (23097) (417/500) ≤ gain w (34585) (917/1000) ∧
      gain w (33749) (41/50) ≤ gain w (34585) (917/1000)

def best_relative0x0 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-10653) (13/1000) ∧
      gain w (835) (97/1000) ≤ gain w (-10653) (13/1000)

def best_relative0x1 (w : ℝ) : Prop :=
      gain w (-10653) (13/1000) ≤ gain w (0) (0) ∧
      gain w (835) (97/1000) ≤ gain w (0) (0)

def best_relative0x2 (w : ℝ) : Prop :=
      gain w (-10653) (13/1000) ≤ gain w (835) (97/1000) ∧
      gain w (0) (0) ≤ gain w (835) (97/1000)

def best_relative1x0 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-7010) (7/1000) ∧
      gain w (-8219) (1/20) ≤ gain w (-7010) (7/1000)

def best_relative1x1 (w : ℝ) : Prop :=
      gain w (-7010) (7/1000) ≤ gain w (0) (0) ∧
      gain w (-8219) (1/20) ≤ gain w (0) (0)

def best_relative1x2 (w : ℝ) : Prop :=
      gain w (-7010) (7/1000) ≤ gain w (-8219) (1/20) ∧
      gain w (0) (0) ≤ gain w (-8219) (1/20)

def best_relative2x0 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-14144) (19/1000) ∧
      gain w (-6156) (141/1000) ≤ gain w (-14144) (19/1000)

def best_relative2x1 (w : ℝ) : Prop :=
      gain w (-14144) (19/1000) ≤ gain w (0) (0) ∧
      gain w (-6156) (141/1000) ≤ gain w (0) (0)

def best_relative2x2 (w : ℝ) : Prop :=
      gain w (-14144) (19/1000) ≤ gain w (-6156) (141/1000) ∧
      gain w (0) (0) ≤ gain w (-6156) (141/1000)

def best_relative3x0 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-18142) (61/1000)

def best_relative3x1 (w : ℝ) : Prop :=
      gain w (-18142) (61/1000) ≤ gain w (0) (0)

def best_relative4x0 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-881) (-21/500) ∧
      gain w (15081) (-71/1000) ≤ gain w (-881) (-21/500)

def best_relative4x1 (w : ℝ) : Prop :=
      gain w (-881) (-21/500) ≤ gain w (0) (0) ∧
      gain w (15081) (-71/1000) ≤ gain w (0) (0)

def best_relative4x2 (w : ℝ) : Prop :=
      gain w (-881) (-21/500) ≤ gain w (15081) (-71/1000) ∧
      gain w (0) (0) ≤ gain w (15081) (-71/1000)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_unadj0 w :=
  ⟨(0), by norm_num [best_unadj0, gain]⟩

end BioProblems.Statements.AnticoagulantCostMixture
