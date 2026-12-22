import BioProblems.Statements.DermalDenticleModes

noncomputable section
namespace BioProblems.Proofs.DermalDenticleModes
open BioProblems.Statements.DermalDenticleModes

theorem solution_stationary :
    (5:ℝ)/100*(9/11)-8/100*(89/88)+4/100=0 ∧
    (16:ℝ)/100*(9/11)-8/100*(89/88)-5/100=0 := by norm_num
theorem solution_band (s : ℝ) (ha : 1 ≤ s) (hb : s ≤ 11/10) : dispersion s < 0 := by
  unfold dispersion
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
theorem solution_mode (p : ℝ) (ha : 314/100 < p) (hb : p < 22/7) :
    dispersion ((24*p/75)^2) < 0 := by
  apply solution_band <;> nlinarith
theorem solution_reversed : (895:ℝ)/1000 > 6/10 ∧
    (75/128:ℝ)^2/(8*(895/1000)) < (75/128:ℝ)^2/(8*(6/10)) ∧
    (5:ℝ)/100-35/1000>0 := by norm_num
theorem solution_stencil (r t d w m f z : ℝ)
    (hr : 0≤r) (ht : 0≤t) (hw : 0≤w) (hz : 0≤z) (hf : 0≤f)
    (hc : 4*r+t*d≤1) (hb : w ≤ m) (hn : z≤4*m) (hu : f≤d*m) :
    0 ≤ (1-4*r-t*d)*w+r*z+t*f ∧ (1-4*r-t*d)*w+r*z+t*f ≤ m := by
  have h : 0 ≤ 1-4*r-t*d := by linarith
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hb h, mul_le_mul_of_nonneg_left hn hr,
      mul_le_mul_of_nonneg_left hu ht]

end BioProblems.Proofs.DermalDenticleModes
