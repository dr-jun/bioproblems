import BioProblems.Statements.SwitchingFanoScale

open BioProblems.Statements.SwitchingFanoScale

namespace BioProblems.Proofs.SwitchingFanoScale

noncomputable section

theorem solution_counterexample :
    printed (1/2) (1/2) (1/4) = -1 ∧
    corrected (1/2) (1/2) (1/4) = 1/8 ∧
    recovered 4 (3/2) (3/4) = (1/8)^2 ∧
    (printed (1/2) (1/2) (1/4))^2 ≠ recovered 4 (3/2) (3/4) := by
  norm_num [printed, corrected, recovered]

theorem solution_factor (c x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    printed c x y * (x*y) = -(c*(x-y)) := by
  unfold printed
  field_simp
  ring

theorem solution_sign_error (c x y : ℝ) (hc : 0 < c) (hy : 0 < y) (h : y < x) :
    printed c x y < 0 ∧ 0 < corrected c x y := by
  unfold printed corrected
  exact ⟨mul_neg_of_pos_of_neg hc (sub_neg.mpr (one_div_lt_one_div_of_lt hy h)),
    abs_pos.mpr (mul_pos hc (sub_pos.mpr h)).ne'⟩

theorem solution_square (n m c x y : ℝ) (hn : 1 < n) (hm : 0 < m) :
    recovered n m (fano n m c x y) = (c*(x-y))^2 := by
  have hn' : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  unfold recovered fano
  field_simp
  ring

theorem solution_root (n m c x y : ℝ) (hn : 1 < n) (hm : 0 < m) :
    Real.sqrt (recovered n m (fano n m c x y)) = corrected c x y := by
  rw [solution_square _ _ _ _ _ hn hm, Real.sqrt_sq_eq_abs]
  rfl

theorem solution_log_version (n m c x y : ℝ) (hn : 1 < n) (hm : 0 < m)
    (h : c*(x-y) ≠ 0) :
    Real.exp (Real.log (recovered n m (fano n m c x y))/2) = corrected c x y := by
  rw [solution_square _ _ _ _ _ hn hm, Real.log_pow, Nat.cast_ofNat,
    show 2*Real.log (c*(x-y))/2 = Real.log (c*(x-y)) by ring, Real.exp_log_eq_abs h]
  rfl

theorem solution_identifiable (n m c d x y : ℝ) (hn : 1 < n) (hm : 0 < m)
    (hxy : x ≠ y) (h : fano n m c x y = fano n m d x y) : |c| = |d| := by
  have he := congrArg (fun f => Real.sqrt (recovered n m f)) h
  change Real.sqrt (recovered n m (fano n m c x y)) =
    Real.sqrt (recovered n m (fano n m d x y)) at he
  rw [solution_root _ _ _ _ _ hn hm, solution_root _ _ _ _ _ hn hm] at he
  unfold corrected at he
  rw [abs_mul, abs_mul d] at he
  exact mul_right_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hxy)) he

end

end BioProblems.Proofs.SwitchingFanoScale
