import BioProblems.Statements.ReleaseHalfLifeContrast
open BioProblems.Statements.ReleaseHalfLifeContrast

namespace BioProblems.Proofs.ReleaseHalfLifeContrast

/- PMC7673712 · Table 1, results on cation and anion contrasts, Half-life determination studies · https://pmc.ncbi.nlm.nih.gov/articles/PMC7673712/ -/
theorem solution_half {k : ℝ} (hk : 0 < k) (t : ℝ) :
    Real.exp (-k*t) = 1/2 ↔ t = Real.log 2/k := by
  rw [eq_div_iff hk.ne', one_div, ← Real.exp_log (show (0:ℝ)<2 by norm_num)]
  rw [Real.log_exp, ← Real.exp_neg, Real.exp_eq_exp]
  constructor <;> intro h <;> linarith

theorem solution_log_fit {a x k t : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h : Real.log x = -k*t+Real.log a) :
    x/a = Real.exp (-k*t) := by
  rw [← Real.exp_log (div_pos hx ha),Real.log_div hx.ne' ha.ne',h,add_sub_cancel_right]

theorem solution_extrema :
    IsLeast {x : ℝ | panel x} (21/5) ∧ IsGreatest {x : ℝ | panel x} 1061 := by
  constructor
  · refine ⟨nonvacuous.1, ?_⟩
    intro x hx
    change panel x at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · refine ⟨nonvacuous.2.1, ?_⟩
    intro x hx
    change panel x at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem solution_rate_order {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log 2/a < Real.log 2/b ↔ b < a := by
  rw [div_lt_div_iff₀ ha hb,mul_lt_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]

theorem solution_span :
    (Real.log 2/(21/5))/(Real.log 2/1061) = 5305/21 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

theorem solution_same_cation :
    (289:ℝ) ≠ 211 ∧ (1061:ℝ)-289 = 772 ∧ (996:ℝ)-211 = 785 ∧
    (1061:ℝ)-289-(996-211) = -13 := by norm_num

theorem solution_nonadditive (p q r t : ℝ) (h₁ : p+r=289) (h₂ : p+t=1061)
    (h₃ : q+r=211) : q+t ≠ 996 := by intro h; linarith

end BioProblems.Proofs.ReleaseHalfLifeContrast
