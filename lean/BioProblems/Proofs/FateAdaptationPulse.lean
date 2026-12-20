import BioProblems.Statements.FateAdaptationPulse
open BioProblems.Statements.FateAdaptationPulse

namespace BioProblems.Proofs.FateAdaptationPulse

/- PMC7562916, (1)–(6), Fig. 2–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7562916.1/PMC7562916.1.xml -/

theorem solution_unique (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    feedback b x = 1 ↔ x = 1 := by
  have h : 0 < 1+b*x := by positivity
  have e : feedback b x - 1 = (x-1)*(1+b*x) := by unfold feedback; ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_left h.ne', sub_eq_zero]

theorem solution_overdamped (b R : ℝ) (hb : 0 ≤ b) (hr : 1+2*b < R) :
    0 < delta b R ↔ 1+2*b+Real.sqrt (4*b*(1+b)) < R := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 4*b*(1+b))
  have hp := Real.sqrt_nonneg (4*b*(1+b))
  rw [← lt_sub_iff_add_lt']
  unfold delta
  constructor
  · intro h
    by_contra! hc
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr hr.le) hp |>.mpr hc]
  · intro h
    nlinarith [(sq_lt_sq₀ hp (sub_nonneg.mpr hr.le)).mpr h]

theorem solution_no_feedback (k t : ℝ) (hk : 0 < k) :
    1-k*Real.exp (-t) < 1 ∧
    HasDerivAt (fun s : ℝ => 1-k*Real.exp (-s)) (1-(1-k*Real.exp (-t))) t := by
  constructor
  · exact sub_lt_self _ (by positivity)
  · simpa using (((hasDerivAt_id' t).neg.exp.const_mul k).const_sub (1:ℝ))

theorem solution_forced_crossing (e z t y : ℝ) (hz : 0 < z)
    (ht : 2*e/z < t) (h : Real.exp t * y ≤ e-z*t/2) : y < 0 := by
  by_contra! hneg
  have := mul_nonneg (Real.exp_pos t).le hneg
  linarith [(div_lt_iff₀ hz).mp ht]

end BioProblems.Proofs.FateAdaptationPulse
