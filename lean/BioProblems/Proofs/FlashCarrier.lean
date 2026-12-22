import BioProblems.Statements.FlashCarrier
open BioProblems.Statements.FlashCarrier

namespace BioProblems.Proofs.FlashCarrier

/- 2510.10786 · Eqs liquid, flash, kinetics, z, dndt, u, kinetics1 and kinsol · https://arxiv.org/src/2510.10786 -/
theorem solution_chain (u z n g h t r dn : ℝ) (hn : 0 < n) (hz : 0 < z)
    (ht : 0 < t) (e : dn=g-n*r/t) :
    u/z+u*h*dn/(3*n*z)=slopeU u z n g h t r := by
  rw [e]; unfold slopeU; field_simp
theorem solution_corrected (u z n h t r : ℝ) (hz : 0 < z) (hh : 0 < h) (ht : 0 < t) :
    3/h*(slopeU u z n 0 h t r-u/z) = -(u*r)/(z*t) := by
  unfold slopeU; rw [zero_div]; field_simp; ring
theorem solution_counter (u z n h t : ℝ) (hu : 0 < u) (hz : 0 < z)
    (hh : 0 < h) (ht : 0 < t) :
    3/h*(slopeU u z n 0 h t (Real.exp (-u))-u/z) ≠ u*Real.exp (-u)/(z*t) := by
  rw [solution_corrected u z n h t _ hz hh ht,neg_div]
  exact ne_of_lt (neg_lt_self (by positivity))
theorem solution_separation (u h t r : ℝ) (hu : 0 < u) (hh : 0 < h) (ht : 0 < t)
    (ha : 3*t-h*r ≠ 0) :
    3*t/(u*(3*t-h*r))*(u*(1/h-r/(3*t))) = 1/h := by
  field_simp
theorem solution_printed (u h t r : ℝ) (hu : 0 < u) (hh : 0 < h)
    (ht : 0 < t) (hr : 0 < r) :
    t/(u*(3*t+h*r))*(u*(1/h+r/(3*t))) = 1/(3*h) := by field_simp
theorem solution_extra (A z x : ℝ) (h : 0 < A) (hz : 0 < z) (hx : 0 < x) :
    z*(A*z*x)=A*z*x ↔ z=1 := by
  constructor
  · intro e; exact mul_right_cancel₀ (show A*z*x ≠ 0 by positivity) (by rw [one_mul,e])
  · rintro rfl; ring
theorem solution_peak (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^3*Real.exp (-y)) (x^2*(3-x)*Real.exp (-x)) x := by
  have h₁ : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * -1) x :=
    ((hasDerivAt_id' x).neg).exp
  have h₂ : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).pow 3)
  have h := h₂.mul h₁
  rw [show (3:ℝ)*x^2*Real.exp (-x)+x^3*(Real.exp (-x)* -1)=x^2*(3-x)*Real.exp (-x) by ring] at h
  exact h
theorem solution_integral (T h t r : ℝ) (hh : 0 < h) (ht : 0 < t)
    (e : h*r=3*t) : T*(1/h-r/(3*t)) = 0 := by
  rw [show r/(3*t)=1/h by rw [div_eq_div_iff (by positivity) hh.ne']; nlinarith]
  ring

end BioProblems.Proofs.FlashCarrier
