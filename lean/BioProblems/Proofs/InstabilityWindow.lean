import BioProblems.Statements.InstabilityWindow
open BioProblems.Statements.InstabilityWindow

namespace BioProblems.Proofs.InstabilityWindow

/- Homogeneous model (5) and C equation, heterogeneous integral update (6), (7), fitness and dirackernel
   https://arxiv.org/src/1401.7921 -/

theorem solution_turnover (x T r m : ℝ) :
    nextMass x T r m - x = T*x*(1-x)*(m-r) := by
  unfold nextMass
  ring
theorem solution_trichotomy (x T r m : ℝ) (ht : 0 < T) (hx : 0 < x) (hu : x < 1) :
    (x < nextMass x T r m ↔ r < m) ∧ (nextMass x T r m = x ↔ r = m) ∧
    (nextMass x T r m < x ↔ m < r) := by
  have h : 0 < T*x*(1-x) := mul_pos (mul_pos ht hx) (sub_pos.mpr hu)
  have h₁ := solution_turnover x T r m
  constructor
  · rw [← sub_pos, h₁, mul_pos_iff_of_pos_left h,sub_pos]
  constructor
  · rw [← sub_eq_zero,h₁,mul_eq_zero,sub_eq_zero]
    simp [h.ne',eq_comm]
  · rw [← sub_neg, h₁, ← mul_zero (T*x*(1-x)), mul_lt_mul_iff_right₀ h, sub_neg]
theorem solution_continuum (T x : ℝ) : nextMass x T 1 (growth 1 2 (1/2) 1) = x := by
  unfold nextMass growth
  ring
theorem solution_threshold (r b μ : ℝ) (n : ℕ) (hr : 0 < r)
    (h : b ≤ n*r) (hm : 0 < μ) (hu : μ ≤ 1) (hn : 0 < n) :
    growth r b μ n < r := by
  have hpow : 1+(n:ℝ)*μ ≤ (1+μ)^n := by
    simpa [add_comm,mul_comm] using one_add_mul_le_pow (show (-2:ℝ) ≤ μ by linarith) n
  have ht : r+b*μ ≤ r*(1+μ)^n := by
    nlinarith [mul_le_mul_of_nonneg_left hpow hr.le,mul_le_mul_of_nonneg_right h hm.le]
  unfold growth
  calc
    _ ≤ r*(1+μ)^n*(1-μ)^n := mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith) n)
    _ = r*((1+μ)*(1-μ))^n := by rw [mul_pow,mul_assoc]
    _ < r := mul_lt_of_lt_one_right hr (pow_lt_one₀ (by nlinarith) (by nlinarith) hn.ne')

/-- A parent at x loses the tail beyond the right endpoint M. -/
theorem solution_truncated (M x d : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t-x)/d))
      (Real.exp (-(M-x)/d)/d) M := by
  rw [show Real.exp (-(M-x)/d)/d = 0 - Real.exp (-(M-x)/d)*(-(1-0)/d) by ring]
  exact (hasDerivAt_const M (1:ℝ)).sub ((((hasDerivAt_id' M).sub (hasDerivAt_const M x)).neg.div_const d).exp)

theorem solution_tail_loss (M x d : ℝ) :
    1 - Real.exp (-(M-x)/d) < 1 := by linarith [Real.exp_pos (-(M-x)/d)]

theorem solution_ratio_decay (T r u m δ : ℝ) (ht : 0 < T) (hu : 0 ≤ u)
    (hh : 0 < 1-T*u+T*r) (hd : 0 < δ) (hp : m ≤ r-δ) :
    (1-T*u+T*m)/(1-T*u+T*r) ≤ 1-T*δ/(1+T*r) := by
  have h1 : 1-T*u+T*r ≤ 1+T*r := by linarith [mul_nonneg ht.le hu]
  have h2 : T*δ/(1+T*r) ≤ T*δ/(1-T*u+T*r) :=
    div_le_div_of_nonneg_left (by positivity) hh h1
  apply le_trans _ (sub_le_sub_left h2 1)
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hh, one_mul]
  nlinarith

end BioProblems.Proofs.InstabilityWindow
