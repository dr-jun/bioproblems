import BioProblems.Statements.CollateralCurveCrossing

noncomputable section
namespace BioProblems.Proofs.CollateralCurveCrossing
open BioProblems.Statements.CollateralCurveCrossing

theorem solution_midpoint (L H : ℝ) : hill L H 1=(L+H)/2 := by unfold hill; ring
theorem solution_direction {L H q r : ℝ} (h : L < H) (hq : 0 < q) (hr : 0 < r) :
    hill L H q < hill L H r ↔ r < q := by
  unfold hill
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity),
    mul_lt_mul_iff_right₀ (by linarith : 0 < H-L),add_lt_add_iff_left]
theorem solution_crossing {d : ℝ} (hd : 0 < d) :
    hill 0 1 d < hill 0 1 ((d/2)^2) ↔ d < 4 := by
  rw [solution_direction (by norm_num) hd (by positivity)]
  constructor
  · intro h
    by_contra! hx
    nlinarith
  · intro h
    nlinarith
theorem solution_order_independent (x y p : ℝ) : x*(y*p)=y*(x*p) := by ring
theorem solution_order_changes : (1/2:ℝ)*(1/4) < 1/4*(3/4) := by norm_num
theorem solution_slope_correction : hill 0 1 ((2:ℝ)⁻¹) > hill 0 1 1 ∧
    hill 0 1 2 < hill 0 1 1 := by norm_num [hill]

end BioProblems.Proofs.CollateralCurveCrossing
