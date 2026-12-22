import BioProblems.Statements.ParpSelectivityMargin
open BioProblems.Statements.ParpSelectivityMargin

namespace BioProblems.Proofs.ParpSelectivityMargin

/- PMC13169362 · Eqs. 7–10 and Results and Discussion, four inhibitors · https://pmc.ncbi.nlm.nih.gov/articles/PMC13169362/ -/
theorem solution_selectivity (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    gap k a b < 0 ↔ a < b := by
  unfold gap
  rw [sub_neg, mul_lt_mul_iff_right₀ hk, Real.log_lt_log_iff ha hb]

theorem solution_robust (a b e : ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ e) :
    (∀ x y : ℝ, a*(1-e) ≤ x → x ≤ a*(1+e) → b*(1-e) ≤ y → y ≤ b*(1+e) → x < y)
    ↔ e < (b-a)/(b+a) := by
  rw [lt_div_iff₀ (by positivity : 0 < b+a)]
  constructor
  · intro h
    have hh := h (a*(1+e)) (b*(1-e)) (by nlinarith) le_rfl le_rfl (by nlinarith)
    nlinarith
  · intro h x y _ h1 h2 _
    nlinarith

theorem solution_four : (3:ℝ)/1400 < 9/1390 ∧ (9:ℝ)/1390 < 8.3/11 ∧
    (8.3:ℝ)/11 < 1 ∧ (1:ℝ) < 1.1/0.9 ∧ (1.1-0.9:ℝ)/(1.1+0.9)=1/10 := by norm_num

theorem solution_mse_pair (a b u v : ℝ) :
    (a-b-(u-v))^2 ≤ 2*((a-u)^2+(b-v)^2) := by
  nlinarith [sq_nonneg (a-u+(b-v))]

end BioProblems.Proofs.ParpSelectivityMargin
