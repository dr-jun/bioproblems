import BioProblems.Statements.PancreaticPlatformRule
open BioProblems.Statements.PancreaticPlatformRule

namespace BioProblems.Proofs.PancreaticPlatformRule

/- PMC8722115 · Bayesian decision (1), allocation and Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8722115/ -/
theorem solution_allocation (m : ℝ) (hm : 0 < m) :
    ctrlProb m + m*(3*ctrlProb m)=1 ∧ ctrlProb m < 1/(1+m) := by
  unfold ctrlProb
  constructor
  · field_simp
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
theorem solution_exact (a d q : ℝ) (hd : 0 < d) :
    graduate a d (q/100) ↔ q*d < 100*a := by
  unfold graduate
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hd, mul_comm a]
theorem solution_monotone (a b d q : ℝ) (hd : 0 < d) (ha : graduate a d q) (hb : 0 ≤ b) :
    graduate (a+b) d q := lt_of_lt_of_le ha (div_le_div_of_nonneg_right (by linarith) hd.le)
theorem solution_affine (x : ℝ) :
    (19/20*x+1/20)+(19/20*(1-x)) = 1 ∧ 1-19/20*x=(20-19*x)/20 := by
  constructor <;> ring
theorem solution_difference (w a b : ℝ) :
    w*a+(1-w)*b-3/20=w*(a-3/20)+(1-w)*(b-3/20) := by ring
theorem solution_calibration (p q : ℝ) (hp : 161436/1000000 ≤ p)
    (hq : 161683/1000000 ≤ q) : 3/20 < p ∧ 3/20 < q := by constructor <;> linarith
theorem solution_table : (856:ℝ)/1000-833/1000=23/1000 ∧
    (800:ℝ)/1000-794/1000=6/1000 := by norm_num
theorem solution_posterior_integral (n : ℕ) :
    (∫ x : ℝ in (0:ℝ)..1, x^n) = 1/((n:ℝ)+1) := by
  rw [integral_pow]
  simp
theorem solution_finite_polynomial (n : ℕ) (a : ℕ → ℝ) :
    (∫ x : ℝ in (0:ℝ)..1, (∑ k ∈ Finset.range n, a k*x^k)) =
    ∑ k ∈ Finset.range n, a k/((k:ℝ)+1) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,solution_posterior_integral]
    ring
  · intro k _
    exact (show Continuous (fun x : ℝ => a k*x^k) by fun_prop).intervalIntegrable _ _
theorem solution_credible : ((2:ℝ)/100 < 1/40 ∧ (39:ℝ)/40 < 98/100) ∧
    (98:ℝ)/100-2/100 ≠ 95/100 ∧ (39:ℝ)/40-1/40=95/100 := by norm_num

end BioProblems.Proofs.PancreaticPlatformRule
