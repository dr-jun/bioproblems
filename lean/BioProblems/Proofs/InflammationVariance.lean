import BioProblems.Statements.InflammationVariance

namespace BioProblems.Proofs.InflammationVariance
open BioProblems.Statements.InflammationVariance

theorem solution_printed : 4.34 < cl 0 1.01 ∧ 97.4 < vol 0.0973 := by
  have a := Real.one_lt_exp_iff.mpr (show (0:ℝ)<1.01 by norm_num)
  have b := Real.one_lt_exp_iff.mpr (show (0:ℝ)<0.0973 by norm_num)
  unfold cl vol
  rw [zero_div, mul_zero, Real.exp_zero, mul_one]
  constructor <;> linarith

theorem solution_random_effect (x η δ : ℝ) :
    cl x (η+δ) = cl x η * Real.exp δ ∧ vol (η+δ) = vol η * Real.exp δ := by
  unfold cl vol
  rw [Real.exp_add]
  constructor <;> ring

theorem solution_confounding (x y η : ℝ) :
    cl y (η+0.135*((y-x)/43.6)) = cl x η := by
  unfold cl
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem solution_exposure (x y η d : ℝ) (hd : 0 < d) :
    d/cl x η < d/cl y η ↔ x < y := by
  have p (z : ℝ) : 0 < cl z η := by unfold cl; positivity
  rw [div_lt_div_iff₀ (p x) (p y),mul_lt_mul_iff_right₀ hd]
  unfold cl
  rw [mul_lt_mul_iff_left₀ (Real.exp_pos η),mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<4.34),
    Real.exp_lt_exp]
  constructor <;> intro h <;> norm_num at * <;> linarith

theorem solution_table : (1.005:ℝ)^2 ≠ 1.005 ∧ (0.312:ℝ)^2 ≠ 0.312 ∧
    |(1.005:ℝ)^2-1.01| < 0.0001 ∧ |(0.312:ℝ)^2-0.0973| < 0.0001 := by norm_num

end BioProblems.Proofs.InflammationVariance
