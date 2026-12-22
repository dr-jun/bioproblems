import BioProblems.Statements.DelayedReporterKinetics
open BioProblems.Statements.DelayedReporterKinetics

namespace BioProblems.Proofs.DelayedReporterKinetics

/- PMC10992703, Appendix, Model Equations, pharmacodynamic model · https://pmc.ncbi.nlm.nih.gov/articles/PMC10992703/ -/
theorem solution_area (k r d a : ℝ) (hk : 0 < k) :
    transfer k r d a 0 = a/(r*d) := by
  simp only [transfer, zero_add, mul_assoc]
  rw [mul_div_mul_left _ _ hk.ne']

theorem solution_ambiguity (k r d a z : ℝ) (hr : 0 < r) :
    transfer r k d (k*a/r) z = transfer k r d a z := by
  unfold transfer
  rw [mul_div_cancel₀ _ hr.ne', mul_comm (z+r) (z+k)]

theorem solution_lag (A R L X Y Z k r d a m n : ℝ)
    (hk : 0 < k) (hr : 0 < r) (hd : 0 < d) (ha : 0 < a)
    (h₁ : k*A=m) (h₂ : r*R=k*A) (h₃ : d*L=a*R)
    (h₄ : k*X=n+A) (h₅ : r*Y=k*X+R) (h₆ : d*Z=a*Y+L)
    (hm : 0 < m) : Z/L = n/m+1/k+1/r+1/d := by
  have hA : A=m/k := by rw [eq_div_iff hk.ne']; linarith
  have hR : R=m/r := by rw [eq_div_iff hr.ne']; linarith
  have hL : L=a*(m/r)/d := by rw [eq_div_iff hd.ne',← hR]; linarith
  have hZ : Z=(a*((n+A+R)/r)+L)/d := by
    rw [show (n+A+R)/r=Y by rw [div_eq_iff hr.ne']; linarith,eq_div_iff hd.ne']
    linarith
  rw [hZ,hL,hA,hR]
  field_simp

end BioProblems.Proofs.DelayedReporterKinetics
