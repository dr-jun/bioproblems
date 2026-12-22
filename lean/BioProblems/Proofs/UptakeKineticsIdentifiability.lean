import BioProblems.Statements.UptakeKineticsIdentifiability
open BioProblems.Statements.UptakeKineticsIdentifiability

namespace BioProblems.Proofs.UptakeKineticsIdentifiability

/- PMC12327372 · Eq. 1, Figs. 3 and 4, single-cell trajectories and bulk expression · https://pmc.ncbi.nlm.nih.gov/articles/PMC12327372/ -/
theorem solution_binary_sign (p u v : ℝ) (hp : 0 < p) (hq : p < 1) :
    covariance p u v < 0 ↔ u < v := by
  have h : covariance p u v = p*(1-p)*(u-v) := by unfold covariance; ring
  rw [h]
  simpa only [mul_zero, sub_neg] using (mul_lt_mul_iff_right₀ (mul_pos hp (sub_pos.mpr hq)) :
    p*(1-p)*(u-v) < p*(1-p)*0 ↔ u-v < 0)
theorem solution_continuous_chain (p a rate t : ℝ) (hp : 0 < p) (hq : p < 1) :
    0 < covariance p (a+(1-a)*Real.exp (-rate*t)) (a*(1-Real.exp (-rate*t))) := by
  have h : covariance p (a+(1-a)*Real.exp (-rate*t)) (a*(1-Real.exp (-rate*t))) =
      p*(1-p)*Real.exp (-rate*t) := by unfold covariance; ring
  rw [h]
  exact mul_pos (mul_pos hp (sub_pos.mpr hq)) (Real.exp_pos _)
theorem solution_smooth_cross (t : ℝ) :
    smoothCov t < 0 ↔ 1/2 < t := by unfold smoothCov; constructor <;> intro h <;> linarith
theorem solution_no_jump (t : ℝ) : HasDerivAt smoothCov (-2) t := by
  have e : smoothCov = fun x : ℝ => 1-2*x := by funext x; unfold smoothCov; ring
  rw [e]
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul 2).const_sub 1)
theorem solution_mixture_alias (p x d : ℝ) : mixture p (x+(1-p)*d) (x-p*d) = x := by
  unfold mixture
  ring
theorem solution_basis (x y g h : ℝ) :
    (x+y)*(g+h)/2 + (x-y)*(g-h)/2 = x*g+y*h := by ring
theorem solution_smooth_decline (t : ℝ) (_hl : 0 ≤ t) (hu : t ≤ 1) :
    0 < 4-2*t+(1-2*t) ∧ 0 < 4-2*t-(1-2*t) ∧
    ((4-2*t+(1-2*t))+(4-2*t-(1-2*t)))/2 = 4-2*t ∧
    (4-2*t+(1-2*t))-(4-2*t) = 1-2*t ∧
    (4-2*t-(1-2*t))-(4-2*t) = -(1-2*t) := by
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by ring,by ring,by ring⟩

end BioProblems.Proofs.UptakeKineticsIdentifiability
