import BioProblems.Statements.PromoterSwitchSpectrum

open BioProblems.Statements.PromoterSwitchSpectrum

namespace BioProblems.Proofs.PromoterSwitchSpectrum

noncomputable section

/-- Mass action, with kp the association and km the dissociation rate. -/
theorem solution_binding (kp km A x bound : ℝ) (hm : 0 < km) :
    (kp*A*x = km*bound ↔ bound = kp/km*A*x) ∧
    ((2:ℝ)*1*1 = 1*2 ∧ (2:ℝ) ≠ 1/2*1*1) := by
  refine ⟨?_,by norm_num⟩
  field_simp
  constructor <;> intro e <;> linarith

theorem solution_ratio : TargetRatio := by
  intro c u v g hc hu hv hg
  have h : 0 < g-1 := by linarith
  have hg' : 0 < g := by linarith
  unfold contrast invasion
  rw [lt_div_iff₀ hv, div_lt_iff₀ hv, div_lt_iff₀ (show 0 < g*(u+v) by positivity),
    div_lt_iff₀ (show 0 < u+v*(g-1) by positivity)]
  have hn : -c*(g-1) < 0 := mul_neg_of_neg_of_pos (by linarith) h
  have hsign (w : ℝ) : -c*(g-1)*w < 0 ↔ 0 < w := by
    constructor
    · intro e
      by_contra! he
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn.le he)) e
    · exact mul_neg_of_neg_of_pos hn
  simp only [zero_mul, one_mul]
  exact ⟨(hsign _).trans sub_pos, (hsign _).trans sub_pos⟩

/-- The coexistence Jacobian has diagonal entry U and off-diagonal V.
The characteristic polynomial factors also when u=v. -/
theorem solution_spectrum (c u v g l : ℝ) (hu : 0 < u) (hv : 0 < v) (hg : 1 < g) :
    (l-entry c u v g)^2 - (entry c v u g)^2 =
      (l-common c g)*(l-contrast c u v g) := by
  have hg' : 0 < g := by linarith
  unfold entry common contrast
  rw [add_comm v u]
  field_simp
  ring

theorem solution_critical (c u g x y : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x+y) :
    (rate c u u g x y = 0 ∧ rate c u u g y x = 0 ↔ x+y = (g-1)/u) := by
  unfold rate
  rw [show u*y+u*x+1 = u*x+u*y+1 by ring]
  have hd : 0 < u*x+u*y+1 := by positivity
  have e : g/(u*x+u*y+1)-1 = 0 ↔ x+y = (g-1)/u := by
    rw [sub_eq_zero, div_eq_iff hd.ne', eq_div_iff hu.ne']
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h,k⟩
    apply e.mp
    have l : c*(x+y)*(g/(u*x+u*y+1)-1) = 0 := by linarith
    exact (mul_eq_zero.mp l).resolve_left (mul_pos hc hs).ne'
  · intro h
    rw [e.mpr h]
    simp

/-- For u=v the Jacobian at any point on the critical segment has
rows (-c*u*x/g,-c*u*x/g), (-c*u*y/g,-c*u*y/g). -/
theorem solution_segment_spectrum (c u g x y l : ℝ) (hg : 1 < g)
    (hs : u*(x+y) = g-1) :
    (l+c*u*x/g)*(l+c*u*y/g)-(c*u*x/g)*(c*u*y/g) = l*(l-common c g) := by
  have hg' : 0 < g := by linarith
  unfold common
  field_simp
  linear_combination c*l*g*hs

theorem solution_counterexamples :
    (1:ℝ)/2 < 1 ∧ 0 < contrast 2 1 2 4 ∧ invasion 2 1 2 4 < 0 ∧
    1 < (2:ℝ)/1 ∧ contrast 2 2 1 4 < 0 ∧ 0 < invasion 2 2 1 4 ∧
    contrast 2 1 1 4 = 0 ∧ common 2 4 = -3/2 ∧ common 2 4 ≠ -(4-1)/4 := by
  norm_num [contrast, invasion, common]

/-- In the preliminary direct-method description, the displayed exponential
is a density. As a point probability its value at zero can exceed one.
For a positive total rate the CDF on nonnegative times has this derivative. -/
theorem solution_waiting_density (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    1 < 2*Real.exp (-2*0) ∧ 0 ≤ 1-Real.exp (-a*t) ∧ 1-Real.exp (-a*t) < 1 ∧
    HasDerivAt (fun s : ℝ => 1-Real.exp (-a*s)) (a*Real.exp (-a*t)) t := by
  refine ⟨by norm_num, sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)),
    sub_lt_self _ (Real.exp_pos _), ?_⟩
  convert! (((hasDerivAt_id' t).const_mul (-a)).exp.const_sub 1) using 1
  ring

end

end BioProblems.Proofs.PromoterSwitchSpectrum
