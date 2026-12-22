import BioProblems.Statements.SurfaceBrushRecovery

noncomputable section
namespace BioProblems.Proofs.SurfaceBrushRecovery
open BioProblems.Statements.SurfaceBrushRecovery

theorem solution_factor (a b x y : ℝ) : hankel a b x y = a*b*(x-y)^2 := by
  unfold hankel sample
  ring
theorem solution_distinct (a b x y : ℝ) (ha : 0<a) (hb : 0<b) :
    0 < hankel a b x y ↔ x ≠ y := by
  rw [solution_factor]
  constructor
  · rintro h rfl
    simp at h
  · intro h
    exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
theorem solution_sum (a b x y : ℝ) :
    sample a b x y 0*sample a b x y 3 - sample a b x y 1*sample a b x y 2 =
    (x+y)*hankel a b x y := by
  unfold hankel sample
  ring
theorem solution_product (a b x y : ℝ) :
    sample a b x y 1*sample a b x y 3 - sample a b x y 2^2 =
    x*y*hankel a b x y := by
  unfold hankel sample
  ring
theorem solution_amplitude (a b x y : ℝ) (h : x ≠ y) :
    (sample a b x y 1 - y*sample a b x y 0)/(x-y) = a := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  unfold sample
  ring
theorem solution_window (a b : ℝ) : a/10 < 8*b/10 ↔ a < 8*b := by
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.SurfaceBrushRecovery
