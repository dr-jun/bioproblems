import BioProblems.Statements.AcidGapGeometry
open BioProblems.Statements.AcidGapGeometry

namespace BioProblems.Proofs.AcidGapGeometry

/- GG-pde, thm_1, F:LO, thm_2, UU and slow layer analysis
   https://arxiv.org/src/1807.10431 -/

theorem solution_gap (a k z : ℝ) (ha : 0 < a) (hk : 0 < k) :
    rightDensity a k z = 0 ↔ z ≤ gapWidth a k := by
  unfold rightDensity gapWidth
  rw [max_eq_left_iff, sub_nonpos, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      one_le_div (Real.exp_pos _), ← Real.le_log_iff_exp_le (by positivity : 0 < a/2),
      le_div_iff₀ hk, mul_comm k]
theorem solution_scale (h D u c v f : ℝ) (hh : 0 < h) :
    layer h (1/h) D u c v f = D*u+c*v+f ∧
    layer h h D u c v f = h^4*D*u+h^2*c*v+f := by
  unfold layer
  constructor
  · field_simp
  · ring

theorem solution_duplicate (D u c v f : ℝ) (hd : D ≠ 1)
    (h₁ : D*u+c*v+f = 0) (h₂ : u+c*v+f = 0) : u = 0 := by
  exact (mul_eq_zero.mp (show (D-1)*u = 0 by linarith)).resolve_left (sub_ne_zero.mpr hd)

theorem solution_counterexample :
    layer (1/2) (1/2) (1/4) 4 1 (-2) 1 ≠ 0 ∧
    layer (1/2) 2 (1/4) 4 1 (-2) 1 = 0 ∧ (4:ℝ)+1*(-2)+1 ≠ 0 := by
  norm_num [layer]

end BioProblems.Proofs.AcidGapGeometry
