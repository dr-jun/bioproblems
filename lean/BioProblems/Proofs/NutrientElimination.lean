import BioProblems.Statements.NutrientElimination
open BioProblems.Statements.NutrientElimination

namespace BioProblems.Proofs.NutrientElimination

/- arXiv:2612.19888 · Systems 1 and nondim_3D, stability threshold RI_z, virtual cohort · https://arxiv.org/src/2612.19888 -/
theorem solution_axis (a b y : ℝ) : tumor 0 y a b = 0 := by simp [tumor]

theorem solution_equilibrium :
    ((1:ℝ)/2*(2/3)+1)*(1/2)-2/3=0 ∧ (5:ℝ)/3-2/3-1=0 := by norm_num

theorem solution_center (v w : ℝ)
    (h : -3/4*v + w/36 = 0) (k : -1 - v - 5/3*w = 0) :
    v = -1/46 ∧ w = -27/46 ∧ -1-3/2*v = -89/92 := by
  constructor
  · linarith
  constructor <;> linarith

theorem solution_stable_block :
    (0:ℝ)<3/4*5/3 + 1/36 ∧ (-3:ℝ)/4-5/3<0 := by norm_num

theorem solution_decay (x e : ℝ) (hx : 0 < x) (he : e ≤ 1/4) :
    x^2*(-89/92+e) < -(x^2/2) := by
  nlinarith [mul_pos (sq_pos_of_pos hx) (show 0 < 89/92-e-1/2 by linarith)]

theorem solution_threshold (a b m r : ℝ) (hp : 0 < b*r) (hd : 0 < 1-m*r) :
    ri a b m r < 1 ↔ a-b*r/(1-m*r) < 0 := by
  rw [ri, div_lt_iff₀ hp, sub_neg, lt_div_iff₀ hd, one_mul]

end BioProblems.Proofs.NutrientElimination
