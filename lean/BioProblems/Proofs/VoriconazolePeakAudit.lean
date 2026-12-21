import BioProblems.Statements.VoriconazolePeakAudit
open BioProblems.Statements.VoriconazolePeakAudit

namespace BioProblems.Proofs.VoriconazolePeakAudit

/- PMC11573852 · Eqs. 1–6, model performance metrics and sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11573852/ -/
theorem solution_peak (k a b x : ℝ) :
    (a+b*x)*(k*(a+b*x)+x)-x*(b*(k*(a+b*x)+x)+(a+b*x)*(k*b+1)) =
    peakSlope k a b x := by unfold peakSlope; ring
theorem solution_monotone (k a b x y : ℝ) (hk : 0<k) (hb : 0<b)
    (hx : 0≤x) (h : x<y) : peakSlope k a b y<peakSlope k a b x := by
  unfold peakSlope
  have hxy : x^2<y^2 := by nlinarith
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hxy (by positivity : 0<b*(k*b+1))) _
theorem solution_metrics (u v : ℝ) (n : ℕ) (hn : 0<n) :
    ((n:ℝ)*u^2/n=u^2) ∧ ((n:ℝ)*v/n=v) ∧ ((n:ℝ)*|v|/n=|v|) := by
  have h : (n:ℝ)≠0 := by positivity
  simp [mul_div_cancel_left₀, h]
theorem solution_log_abs (u : ℝ) : (|u|+|-u|)/2=|u| := by rw [abs_neg]; ring
theorem solution_printed :
    (1:ℝ)^2+1^2≠1 ∧ (1:ℝ)+1≠1 ∧ |(1:ℝ)|+|-1|≠1+(-1) := by norm_num
theorem solution_absolute_error (u v : ℝ) : |(u+v)/2| ≤ (|u|+|v|)/2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le u v) (by norm_num)
theorem solution_strict_counter :
    |((1:ℝ)+(-1))/2| < (|(1:ℝ)|+|-1|)/2 ∧ ((1:ℝ)+1)/2≠1+1 ∧
    ((1:ℝ)^2+1^2)/2≠1^2+1^2 := by norm_num

end BioProblems.Proofs.VoriconazolePeakAudit
