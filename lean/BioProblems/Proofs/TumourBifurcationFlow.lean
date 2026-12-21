import BioProblems.Statements.TumourBifurcationFlow
open BioProblems.Statements.TumourBifurcationFlow

namespace BioProblems.Proofs.TumourBifurcationFlow

/- PMC8636484, Eqs 1–6, Fig 1–2, simulation geometry · https://doi.org/10.1038/s41598-021-02482-x -/
theorem solution_counter (x : ℝ) : deriv (fun t : ℝ => t) x ≠ 0 ∧
    deriv (fun y : ℝ => deriv (fun t : ℝ => t) y) x = 0 := by simp
theorem solution_corrected (a r y z : ℝ) :
    deriv (fun _ : ℝ => axial a r y z) 0 = 0 ∧
    deriv (fun t : ℝ => axial a r t z) y = -2*a*y := by
  constructor
  · simp
  · have h := (((hasDerivAt_const y (r^2)).sub ((hasDerivAt_id' y).pow 2)).sub_const (z^2)).const_mul a
    unfold axial
    change HasDerivAt (fun t : ℝ => a*(r^2-t^2-z^2)) _ y at h
    rw [h.deriv]
    norm_num
    ring
theorem solution_laplacian (a y z : ℝ) (ha : 0<a) :
    deriv (fun t => -2*a*t) y + deriv (fun t => -2*a*t) z = -4*a ∧ -4*a ≠ 0 := by
  constructor
  · simp
    ring
  · linarith
theorem solution_unique (k x y v w : ℝ) (hk : 0<k) (hx : 0≤x) (h : x<y)
    (hv : 0≤v) (hw : v≤w) : k*x*(1+v)<k*y*(1+w) := by
  rw [mul_assoc,mul_assoc k y]
  apply mul_lt_mul_of_pos_left _ hk
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hw),mul_nonneg (sub_nonneg.mpr h.le) (show 0≤w by linarith)]

end BioProblems.Proofs.TumourBifurcationFlow
