import BioProblems.Statements.KeratinHillSwitch
open BioProblems.Statements.KeratinHillSwitch

namespace BioProblems.Proofs.KeratinHillSwitch

/- PMC3130555, Hill coefficient calculation Eqs. 1–3 and Fig. 4 · https://doi.org/10.1038/msb.2011.22 -/
theorem solution_exact_levels (u : ℝ) (hu : 0 ≤ u) :
    (response u = 1/10 ↔ u = 1/9) ∧ (response u = 9/10 ↔ u = 9) := by
  unfold response
  have hd : 1+u ≠ 0 := by positivity
  rw [div_eq_iff hd, div_eq_iff hd]
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_slope_bound (n u : ℝ) (hn : 0 < n) :
    n*response u*(1-response u) ≤ n/4 := by
  nlinarith [mul_nonneg hn.le (sq_nonneg (response u - 1/2))]

theorem solution_width (n a b c : ℝ) (hn : 0 < n)
    (h : n*(a-c) = -Real.log 9) (k : n*(b-c) = Real.log 9) :
    b-a = Real.log 81/n := by
  have e : Real.log 81 = 2*Real.log 9 := by
    rw [show (81:ℝ) = 9^(2:ℕ) by norm_num,Real.log_pow]
    norm_num
  rw [eq_div_iff hn.ne', e]
  linarith

end BioProblems.Proofs.KeratinHillSwitch
