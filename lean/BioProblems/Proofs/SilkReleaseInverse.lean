import BioProblems.Statements.SilkReleaseInverse

namespace BioProblems.Proofs.SilkReleaseInverse

/- PMC8102429 · Measurement of drug release profiles (1)–(3), Fig. 5a–j · https://pmc.ncbi.nlm.nih.gov/articles/PMC8102429/ -/
open BioProblems.Statements.SilkReleaseInverse

theorem solution_percentage : (1:ℝ)-90 < 0 ∧ 1-(90:ℝ)/100=1/10 := by norm_num

theorem solution_calibration (a b t : ℝ) :
    0 < 1-releaseFrac a b t ∧ -Real.log (1-releaseFrac a b t) = a*t+b := by
  simp [releaseFrac,Real.exp_pos]

theorem solution_target (a b t : ℝ) (ha : 0 < a) :
    releaseFrac a b t = 9/10 ↔ t = duration a b := by
  have he : Real.exp (-Real.log 10) = 1/10 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  unfold releaseFrac duration
  rw [eq_div_iff ha.ne']
  constructor
  · intro h
    have g : Real.exp (-(a*t+b))=Real.exp (-Real.log 10) := by linarith
    have := Real.exp_injective g
    linarith
  · intro h
    rw [show -(a*t+b) = -Real.log 10 by linarith, he]
    norm_num

theorem solution_higuchi (c d t : ℝ) (hc : 0 < c) (hd : d ≤ 9/10) (ht : 0 ≤ t) :
    c*Real.sqrt t+d=9/10 ↔ t=((9/10-d)/c)^2 := by
  have h : 0 ≤ (9/10-d)/c := div_nonneg (by linarith) hc.le
  rw [← Real.sqrt_inj ht (sq_nonneg ((9/10-d)/c)), Real.sqrt_sq h, eq_div_iff hc.ne']
  constructor <;> intro e <;> linarith

theorem solution_curvature (l x : ℝ) (hl : 0 < l) (hx : 0 < x) :
    2*(l/(x+1)) < l/x+l/(x+2) := by
  field_simp
  nlinarith

end BioProblems.Proofs.SilkReleaseInverse
