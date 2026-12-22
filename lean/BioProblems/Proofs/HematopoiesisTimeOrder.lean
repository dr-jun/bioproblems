import BioProblems.Statements.HematopoiesisTimeOrder

noncomputable section
namespace BioProblems.Proofs.HematopoiesisTimeOrder
open BioProblems.Statements.HematopoiesisTimeOrder

theorem solution_range {a b x y : ℝ} (h : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x+y) :
    a ≤ birthScore a b x y ∧ birthScore a b x y ≤ b := by
  unfold birthScore
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hx,mul_nonneg (sub_nonneg.mpr h) hy]

theorem solution_shift {a b x y z : ℝ} (h : x+y ≠ 0) :
    birthScore a b (x-z) (y+z)-birthScore a b x y = z*(b-a)/(x+y) := by
  unfold birthScore
  rw [show x-z+(y+z) = x+y by ring]
  field_simp
  ring

theorem solution_nonunique (a b : ℝ) :
    birthScore a b 1 1 = birthScore ((a+b)/2) ((a+b)/2) 1 1 := by
  unfold birthScore
  ring

theorem solution_signed : birthScore 0 1 (-1) 2 > 1 := by norm_num [birthScore]

theorem solution_transport {r : ℝ} (hr : 0 < r) (c m : ℝ) :
    Real.exp (-(r*c)/(r*m)) = Real.exp (-c/m) := by
  rw [neg_div,neg_div,mul_div_mul_left _ _ hr.ne']

end BioProblems.Proofs.HematopoiesisTimeOrder
