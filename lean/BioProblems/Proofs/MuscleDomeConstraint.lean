import BioProblems.Statements.MuscleDomeConstraint

namespace BioProblems.Proofs.MuscleDomeConstraint

/- PMC9839757 · Methods Eqs. (1)–(10), Supplementary Figs. 3 and 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9839757/ -/
open BioProblems.Statements.MuscleDomeConstraint

theorem solution_profile (R v s c : ℝ) (h : s^2+c^2=1) :
    3*diskElement R v s c + endpoint R v s c = 2*R^3*s := by
  unfold diskElement endpoint
  linear_combination 2*R^3*s*h

theorem solution_theta_primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
  rw [show x * Real.sin x = Real.cos x - (1*Real.cos x + x*(-Real.sin x)) by ring]
  exact (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))

theorem solution_misread :
    Real.sin (Real.pi/2)-(Real.pi/2)*Real.cos (Real.pi/2) -
     (Real.sin 0-0*Real.cos 0) ≠ 2/3 := by
  norm_num

theorem solution_correct_primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.cos t+(Real.cos t)^3/3) ((Real.sin x)^3) x := by
  have h : Real.sin x ^ 3 = -(-Real.sin x) + (3 * Real.cos x ^ 2 * (-Real.sin x))/3 := by
    linear_combination Real.sin x * Real.sin_sq_add_cos_sq x
  rw [h]
  simpa using! (Real.hasDerivAt_cos x).neg.add (((Real.hasDerivAt_cos x).pow 3).div_const 3)

theorem solution_hemisphere :
    -Real.cos (Real.pi/2)+(Real.cos (Real.pi/2))^3/3 -
      (-Real.cos 0+(Real.cos 0)^3/3) = 2/3 := by norm_num

theorem solution_balance (r T p : ℝ) (hr : 0 < r) :
    p - T*(2/r) = 0 ↔ p*r=2*T := by
  rw [sub_eq_zero, ← mul_div_assoc, eq_div_iff hr.ne', mul_comm T]

theorem solution_compression (r h R : ℝ) (hp : 0 < h) (hR : 0 < R)
    (ha : 0 ≤ r) (hv : r^2*h = R^3) (hc : h < R) : R < r := by
  by_contra! hx
  nlinarith [mul_le_mul_of_nonneg_right (show r^2 ≤ R^2 by nlinarith) hp.le,
    mul_lt_mul_of_pos_left hc (show 0 < R^2 by positivity)]

end BioProblems.Proofs.MuscleDomeConstraint
