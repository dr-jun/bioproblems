import BioProblems.Statements.AdhesionFiniteSensing

open BioProblems.Statements.AdhesionFiniteSensing

/- KernelTranslateGauss, Nondim_AtriCellsDiff_nonlocal, lin_stability, lambda1_ss and Figs. 1–2
   https://arxiv.org/src/2003.00612 -/
namespace BioProblems.Proofs.AdhesionFiniteSensing
noncomputable section

theorem solution_halfplane (D k h a b x y r : ℝ) :
    0 < cellRate D k h a b x y r ↔ D*k^2+r < 2*k*h*(a*x-b*y) := by unfold cellRate; constructor <;> intro t <;> linarith
theorem solution_zero (D h a b x y r : ℝ) : cellRate D 0 h a b x y r = -r := by simp [cellRate]
theorem solution_cutoff (D k g r : ℝ) (hr : 0 < r) (hk : 0 < k) (h : 2*g ≤ D*k) :
    -D*k^2+2*k*g-r < 0 := by nlinarith [mul_le_mul_of_nonneg_right h hk.le]
theorem solution_tail (u v w : ℝ) (h : v < u) (hw : 0 < w) : 0 < u-v+w := by linarith
theorem solution_correction (D k h a x r : ℝ) (hk : 0 < k) (hh : 0 < h) (ha : 0 < a)
    (hx : 0 < x) : cellRate D k h a 0 0 0 r < cellRate D k h a 0 x 0 r := by
  unfold cellRate
  linarith [show 0 < 2*k*h*(a*x) by positivity]

end
end BioProblems.Proofs.AdhesionFiniteSensing
