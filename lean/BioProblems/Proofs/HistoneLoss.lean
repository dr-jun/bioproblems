import BioProblems.Statements.HistoneLoss
open BioProblems.Statements.HistoneLoss

namespace BioProblems.Proofs.HistoneLoss

/- Model Dynamics, Figures 4–6, Results 4.1–4.4 and Discussion · https://arxiv.org/abs/1306.2353 -/
theorem solution_phantom : (2:ℤ) ≤ 2 ∧ (2:ℤ) ≤ 80 - 2 ∧ ¬safeWindow 2 2 80 := by
  unfold safeWindow
  omega
theorem solution_corrected (i l N : ℤ) : safeWindow i l N ↔ l+1 ≤ i ∧ i ≤ N-l := by
  unfold safeWindow
  omega
theorem solution_reset (N : ℕ) : (0:ℝ) < (1/2:ℝ)^N ∧ (1/2:ℝ)^N ≤ 1 := by
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
theorem solution_extinction_bound (u : ℕ → ℝ) (e : ℝ) (h : 0 < e) (h' : e ≤ 1)
    (h0 : u 0 ≤ 1) (step : ∀ n, u (n+1) ≤ (1-e)*u n) (n : ℕ) :
    u (n+1) ≤ (1-e)^(n+1) ∧ (1-e)^(n+1) < 1 := by
  have hn : 0 ≤ 1-e := by linarith
  have aux : ∀ j : ℕ, u j ≤ (1-e)^j := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ k ih =>
      rw [pow_succ']
      exact (step k).trans (mul_le_mul_of_nonneg_left ih hn)
  refine ⟨aux _, ?_⟩
  rw [pow_succ']
  exact lt_of_le_of_lt (mul_le_of_le_one_right hn (pow_le_one₀ hn (by linarith))) (by linarith)

end BioProblems.Proofs.HistoneLoss
