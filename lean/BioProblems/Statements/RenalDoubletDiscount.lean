import Mathlib

namespace BioProblems.Statements.RenalDoubletDiscount

/- PMC8711761 · Methods, Table 2, Supplement eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8711761/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_case0x0 (w : ℝ) : Prop :=
      gain w (1983201/10) (241/100) ≤ gain w (4833527/10) (297/100)

def best_case0x1 (w : ℝ) : Prop :=
      gain w (4833527/10) (297/100) ≤ gain w (1983201/10) (241/100)

def best_case1x0 (w : ℝ) : Prop :=
      gain w (199450) (12/5) ≤ gain w (419436) (147/50)

def best_case1x1 (w : ℝ) : Prop :=
      gain w (419436) (147/50) ≤ gain w (199450) (12/5)

def best_case2x0 (w : ℝ) : Prop :=
      gain w (200080) (243/100) ≤ gain w (361998) (297/100)

def best_case2x1 (w : ℝ) : Prop :=
      gain w (361998) (297/100) ≤ gain w (200080) (243/100)

def best_case3x0 (w : ℝ) : Prop :=
      gain w (199465) (241/100) ≤ gain w (297240) (74/25)

def best_case3x1 (w : ℝ) : Prop :=
      gain w (297240) (74/25) ≤ gain w (199465) (241/100)

def best_case4x0 (w : ℝ) : Prop :=
      gain w (186327) (49/25) ≤ gain w (447326) (56/25)

def best_case4x1 (w : ℝ) : Prop :=
      gain w (447326) (56/25) ≤ gain w (186327) (49/25)

def best_case5x0 (w : ℝ) : Prop :=
      gain w (196161) (227/100) ≤ gain w (477585) (137/50)

def best_case5x1 (w : ℝ) : Prop :=
      gain w (477585) (137/50) ≤ gain w (196161) (227/100)

def best_case6x0 (w : ℝ) : Prop :=
      gain w (198710) (237/100) ≤ gain w (485649) (289/100)

def best_case6x1 (w : ℝ) : Prop :=
      gain w (485649) (289/100) ≤ gain w (198710) (237/100)

def best_case7x0 (w : ℝ) : Prop :=
      gain w (169017) (47/25) ≤ gain w (477440) (281/100)

def best_case7x1 (w : ℝ) : Prop :=
      gain w (477440) (281/100) ≤ gain w (169017) (47/25)

def best_case8x0 (w : ℝ) : Prop :=
      gain w (170663) (19/10) ≤ gain w (374961) (283/100)

def best_case8x1 (w : ℝ) : Prop :=
      gain w (374961) (283/100) ≤ gain w (170663) (19/10)

def best_case9x0 (w : ℝ) : Prop :=
      gain w (169935) (19/10) ≤ gain w (268152) (141/50)

def best_case9x1 (w : ℝ) : Prop :=
      gain w (268152) (141/50) ≤ gain w (169935) (19/10)

def best_case10x0 (w : ℝ) : Prop :=
      gain w (170258) (191/100) ≤ gain w (163308) (141/50)

def best_case10x1 (w : ℝ) : Prop :=
      gain w (163308) (141/50) ≤ gain w (170258) (191/100)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_case0x0 w :=
  ⟨(7125815/14), by norm_num [best_case0x0, gain]⟩

end BioProblems.Statements.RenalDoubletDiscount
