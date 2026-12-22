import BioProblems.Statements.FluorescenceTimingDomain

namespace BioProblems.Proofs.FluorescenceTimingDomain

/- PMC7667427 · Eqs. (1)–(10), Table 1 and Fig. 7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7667427/ -/
open BioProblems.Statements.FluorescenceTimingDomain

theorem solution_form (k b : ℝ) (hk : 0 < k) (_hb : 0 ≤ b) :
    u k (k/(1+b)) = -b*(2+b)/k^2 ∧ v k (k/(1+b)) = -2*b/k^2 := by
  unfold u v
  constructor <;> field_simp <;> ring

theorem solution_negative (k b : ℝ) (hk : 0 < k) (hb : 0 < b) :
    u k (k/(1+b)) < 0 ∧ v k (k/(1+b)) < 0 := by
  rw [(solution_form k b hk hb.le).1,(solution_form k b hk hb.le).2]
  constructor
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) (by positivity)
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hb) (by positivity)

theorem solution_quotient (k b : ℝ) (hk : 0 < k) (hb : 0 < b) :
    u k (k/(1+b))/v k (k/(1+b)) = 1+b/2 := by
  rw [(solution_form k b hk hb.le).1,(solution_form k b hk hb.le).2]
  field_simp

theorem solution_correction (k b : ℝ) (hk : 0 < k) (hb : 0 < b) :
    10/(k-k/(1+b))*Real.log (u k (k/(1+b))/v k (k/(1+b))) = timing k b := by
  rw [solution_quotient k b hk hb]
  unfold timing
  rw [show k-k/(1+b)=k*b/(1+b) by field_simp; ring]
  field_simp

theorem solution_limit_bound (k b : ℝ) (hk : 0 < k) (hb : 0 < b) :
    5/k < timing k b ∧ timing k b ≤ 5*(1+b)/k := by
  have a := Real.log_le_sub_one_of_pos (show 0 < 1+b/2 by positivity)
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+b/2)⁻¹ by positivity)
  rw [Real.log_inv,inv_eq_one_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h
  unfold timing
  rw [div_lt_div_iff₀ hk (by positivity), div_le_div_iff₀ (by positivity) hk]
  constructor
  · have m : 0 < Real.log (1+b/2) := Real.log_pos (by linarith)
    have n : 5*b < 10*(1+b)*Real.log (1+b/2) := by nlinarith [mul_pos hb m]
    linarith [mul_lt_mul_of_pos_right n hk]
  · nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 10*k*(1+b) by positivity)]

theorem solution_growth (b : ℝ) (hb : 0 < b) :
    0 < b*(1+b)/(2+b)-Real.log (1+b/2) := by
  have a := Real.log_le_sub_one_of_pos (show 0 < 1+b/2 by positivity)
  rw [sub_pos]
  apply lt_of_le_of_lt (show Real.log (1+b/2) ≤ b/2 by linarith)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem solution_crossing (k r a s t : ℝ) (hk : 0 < k) (hr : 0 < r) (h : s ≠ a) :
    k*Real.exp (-a*t) = r*Real.exp (-s*t) ↔ t=Real.log (r/k)/(s-a) := by
  rw [eq_div_iff (sub_ne_zero.mpr h),← Real.exp_injective.eq_iff (a := t*(s-a)) (b := Real.log (r/k)),Real.exp_log (by positivity),
      show t*(s-a) = -a*t-(-s*t) by ring, Real.exp_sub,div_eq_div_iff (by positivity) hk.ne']
  rw [mul_comm k]

theorem solution_differential (W D dW dD : ℝ) (h : 0 < W) (hd : D ≠ 0) :
    (2*D*dD*W-D^2*dW)/W^2=0 ↔ 2*W*dD=D*dW := by
  rw [div_eq_zero_iff, show 2*D*dD*W-D^2*dW=D*(2*W*dD-D*dW) by ring]
  simp [hd, h.ne',sub_eq_zero]

end BioProblems.Proofs.FluorescenceTimingDomain
