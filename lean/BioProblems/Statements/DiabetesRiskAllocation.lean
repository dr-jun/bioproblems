import Mathlib

namespace BioProblems.Statements.DiabetesRiskAllocation

/- PMC5315061 · Treatment algorithms, Table 1 and appendix sensitivity analyses · https://pmc.ncbi.nlm.nih.gov/articles/PMC5315061/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_countries0x0 (w : ℝ) : Prop :=
      gain w (4434/5) (123/1000) ≤ gain w (8911/10) (17/200)

def best_countries0x1 (w : ℝ) : Prop :=
      gain w (8911/10) (17/200) ≤ gain w (4434/5) (123/1000)

def best_countries1x0 (w : ℝ) : Prop :=
      gain w (3623/5) (3/50) ≤ gain w (3627/5) (43/1000)

def best_countries1x1 (w : ℝ) : Prop :=
      gain w (3627/5) (43/1000) ≤ gain w (3623/5) (3/50)

def best_countries2x0 (w : ℝ) : Prop :=
      gain w (1905/2) (11/125) ≤ gain w (4763/5) (63/1000)

def best_countries2x1 (w : ℝ) : Prop :=
      gain w (4763/5) (63/1000) ≤ gain w (1905/2) (11/125)

def best_countries3x0 (w : ℝ) : Prop :=
      gain w (5062/5) (127/1000) ≤ gain w (10201/10) (93/1000)

def best_countries3x1 (w : ℝ) : Prop :=
      gain w (10201/10) (93/1000) ≤ gain w (5062/5) (127/1000)

def best_countries4x0 (w : ℝ) : Prop :=
      gain w (2564/5) (47/1000) ≤ gain w (2588/5) (31/1000)

def best_countries4x1 (w : ℝ) : Prop :=
      gain w (2588/5) (31/1000) ≤ gain w (2564/5) (47/1000)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_countries0x1 w :=
  ⟨(0), by norm_num [best_countries0x1, gain]⟩

def best_yearChoice0x0 (w : ℝ) : Prop :=
      gain w (-31/10) (19/500) ≤ gain w (0) (0) ∧
      gain w (-11/2) (19/500) ≤ gain w (0) (0) ∧
      gain w (-29/10) (1/40) ≤ gain w (0) (0) ∧
      gain w (-43/10) (19/500) ≤ gain w (0) (0)

def best_yearChoice0x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-31/10) (19/500) ∧
      gain w (-11/2) (19/500) ≤ gain w (-31/10) (19/500) ∧
      gain w (-29/10) (1/40) ≤ gain w (-31/10) (19/500) ∧
      gain w (-43/10) (19/500) ≤ gain w (-31/10) (19/500)

def best_yearChoice0x2 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-11/2) (19/500) ∧
      gain w (-31/10) (19/500) ≤ gain w (-11/2) (19/500) ∧
      gain w (-29/10) (1/40) ≤ gain w (-11/2) (19/500) ∧
      gain w (-43/10) (19/500) ≤ gain w (-11/2) (19/500)

def best_yearChoice0x3 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-29/10) (1/40) ∧
      gain w (-31/10) (19/500) ≤ gain w (-29/10) (1/40) ∧
      gain w (-11/2) (19/500) ≤ gain w (-29/10) (1/40) ∧
      gain w (-43/10) (19/500) ≤ gain w (-29/10) (1/40)

def best_yearChoice0x4 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-43/10) (19/500) ∧
      gain w (-31/10) (19/500) ≤ gain w (-43/10) (19/500) ∧
      gain w (-11/2) (19/500) ≤ gain w (-43/10) (19/500) ∧
      gain w (-29/10) (1/40) ≤ gain w (-43/10) (19/500)

def best_yearChoice1x0 (w : ℝ) : Prop :=
      gain w (2/5) (17/1000) ≤ gain w (0) (0) ∧
      gain w (-2) (17/1000) ≤ gain w (0) (0) ∧
      gain w (-3/5) (3/250) ≤ gain w (0) (0) ∧
      gain w (-4/5) (17/1000) ≤ gain w (0) (0)

def best_yearChoice1x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (2/5) (17/1000) ∧
      gain w (-2) (17/1000) ≤ gain w (2/5) (17/1000) ∧
      gain w (-3/5) (3/250) ≤ gain w (2/5) (17/1000) ∧
      gain w (-4/5) (17/1000) ≤ gain w (2/5) (17/1000)

def best_yearChoice1x2 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-2) (17/1000) ∧
      gain w (2/5) (17/1000) ≤ gain w (-2) (17/1000) ∧
      gain w (-3/5) (3/250) ≤ gain w (-2) (17/1000) ∧
      gain w (-4/5) (17/1000) ≤ gain w (-2) (17/1000)

def best_yearChoice1x3 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-3/5) (3/250) ∧
      gain w (2/5) (17/1000) ≤ gain w (-3/5) (3/250) ∧
      gain w (-2) (17/1000) ≤ gain w (-3/5) (3/250) ∧
      gain w (-4/5) (17/1000) ≤ gain w (-3/5) (3/250)

def best_yearChoice1x4 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-4/5) (17/1000) ∧
      gain w (2/5) (17/1000) ≤ gain w (-4/5) (17/1000) ∧
      gain w (-2) (17/1000) ≤ gain w (-4/5) (17/1000) ∧
      gain w (-3/5) (3/250) ≤ gain w (-4/5) (17/1000)

def best_yearChoice2x0 (w : ℝ) : Prop :=
      gain w (1/2) (13/500) ≤ gain w (0) (0) ∧
      gain w (-23/10) (1/40) ≤ gain w (0) (0) ∧
      gain w (-1/10) (17/1000) ≤ gain w (0) (0) ∧
      gain w (-1/10) (1/40) ≤ gain w (0) (0)

def best_yearChoice2x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (1/2) (13/500) ∧
      gain w (-23/10) (1/40) ≤ gain w (1/2) (13/500) ∧
      gain w (-1/10) (17/1000) ≤ gain w (1/2) (13/500) ∧
      gain w (-1/10) (1/40) ≤ gain w (1/2) (13/500)

def best_yearChoice2x2 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-23/10) (1/40) ∧
      gain w (1/2) (13/500) ≤ gain w (-23/10) (1/40) ∧
      gain w (-1/10) (17/1000) ≤ gain w (-23/10) (1/40) ∧
      gain w (-1/10) (1/40) ≤ gain w (-23/10) (1/40)

def best_yearChoice2x3 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-1/10) (17/1000) ∧
      gain w (1/2) (13/500) ≤ gain w (-1/10) (17/1000) ∧
      gain w (-23/10) (1/40) ≤ gain w (-1/10) (17/1000) ∧
      gain w (-1/10) (1/40) ≤ gain w (-1/10) (17/1000)

def best_yearChoice2x4 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-1/10) (1/40) ∧
      gain w (1/2) (13/500) ≤ gain w (-1/10) (1/40) ∧
      gain w (-23/10) (1/40) ≤ gain w (-1/10) (1/40) ∧
      gain w (-1/10) (17/1000) ≤ gain w (-1/10) (1/40)

def best_yearChoice3x0 (w : ℝ) : Prop :=
      gain w (-26/5) (7/200) ≤ gain w (0) (0) ∧
      gain w (-103/10) (33/1000) ≤ gain w (0) (0) ∧
      gain w (-26/5) (23/1000) ≤ gain w (0) (0) ∧
      gain w (-77/10) (17/500) ≤ gain w (0) (0)

def best_yearChoice3x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-26/5) (7/200) ∧
      gain w (-103/10) (33/1000) ≤ gain w (-26/5) (7/200) ∧
      gain w (-26/5) (23/1000) ≤ gain w (-26/5) (7/200) ∧
      gain w (-77/10) (17/500) ≤ gain w (-26/5) (7/200)

def best_yearChoice3x2 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-103/10) (33/1000) ∧
      gain w (-26/5) (7/200) ≤ gain w (-103/10) (33/1000) ∧
      gain w (-26/5) (23/1000) ≤ gain w (-103/10) (33/1000) ∧
      gain w (-77/10) (17/500) ≤ gain w (-103/10) (33/1000)

def best_yearChoice3x3 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-26/5) (23/1000) ∧
      gain w (-26/5) (7/200) ≤ gain w (-26/5) (23/1000) ∧
      gain w (-103/10) (33/1000) ≤ gain w (-26/5) (23/1000) ∧
      gain w (-77/10) (17/500) ≤ gain w (-26/5) (23/1000)

def best_yearChoice3x4 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-77/10) (17/500) ∧
      gain w (-26/5) (7/200) ≤ gain w (-77/10) (17/500) ∧
      gain w (-103/10) (33/1000) ≤ gain w (-77/10) (17/500) ∧
      gain w (-26/5) (23/1000) ≤ gain w (-77/10) (17/500)

def best_yearChoice4x0 (w : ℝ) : Prop :=
      gain w (-41/10) (17/1000) ≤ gain w (0) (0) ∧
      gain w (-11/2) (3/200) ≤ gain w (0) (0) ∧
      gain w (-16/5) (11/1000) ≤ gain w (0) (0) ∧
      gain w (-24/5) (2/125) ≤ gain w (0) (0)

def best_yearChoice4x1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-41/10) (17/1000) ∧
      gain w (-11/2) (3/200) ≤ gain w (-41/10) (17/1000) ∧
      gain w (-16/5) (11/1000) ≤ gain w (-41/10) (17/1000) ∧
      gain w (-24/5) (2/125) ≤ gain w (-41/10) (17/1000)

def best_yearChoice4x2 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-11/2) (3/200) ∧
      gain w (-41/10) (17/1000) ≤ gain w (-11/2) (3/200) ∧
      gain w (-16/5) (11/1000) ≤ gain w (-11/2) (3/200) ∧
      gain w (-24/5) (2/125) ≤ gain w (-11/2) (3/200)

def best_yearChoice4x3 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-16/5) (11/1000) ∧
      gain w (-41/10) (17/1000) ≤ gain w (-16/5) (11/1000) ∧
      gain w (-11/2) (3/200) ≤ gain w (-16/5) (11/1000) ∧
      gain w (-24/5) (2/125) ≤ gain w (-16/5) (11/1000)

def best_yearChoice4x4 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-24/5) (2/125) ∧
      gain w (-41/10) (17/1000) ≤ gain w (-24/5) (2/125) ∧
      gain w (-11/2) (3/200) ≤ gain w (-24/5) (2/125) ∧
      gain w (-16/5) (11/1000) ≤ gain w (-24/5) (2/125)

end BioProblems.Statements.DiabetesRiskAllocation
