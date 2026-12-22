import BioProblems.Statements.ExposureHalfLifeAudit
open BioProblems.Statements.ExposureHalfLifeAudit

namespace BioProblems.Proofs.ExposureHalfLifeAudit

/- PMC6598480 · Table 1, pharmacokinetics, permeability, metabolism and statistical analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6598480/ -/
theorem solution_half_direction (a b : ℝ) (ha : a ≤ 1.035) (hb : 1.175 ≤ b) :
    0.14 ≤ b-a := by linarith
theorem solution_rounding (x y a b : ℝ) (hx : |x-1.03| ≤ 0.005)
    (hy : |y-1.18| ≤ 0.005) (ha : 0.115 ≤ a) (hb : 0.175 ≤ b) :
    testF x y a b < 4 := by
  rw [abs_le] at hx hy
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  have hu : (y-x)^2 ≤ (0.16:ℝ)^2 := by nlinarith
  unfold testF
  rw [div_lt_iff₀ (by positivity)]
  nlinarith
theorem solution_probability (z : ℝ) (hp : 0 ≤ z) (hu : z < 4) :
    z/(10+z) < (0.54:ℝ)^2 ∧ 1/20 < tailMass 0.54 := by
  constructor
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · norm_num [tailMass]
theorem solution_transport :
    (437:ℝ)/329 < 581/215 ∧ 1 < (437:ℝ)/329 ∧ (261.38:ℝ)-201.55=59.83 := by norm_num
theorem solution_antiderivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1-(315/128)*(t-4*t^3/3+6*t^5/5-4*t^7/7+t^9/9))
      (-(315/128)*(1-x^2)^4) x := by
  convert HasDerivAt.const_sub 1
    (HasDerivAt.const_mul (315/128)
      (((((hasDerivAt_id' x).sub ((((hasDerivAt_id' x).pow 3).const_mul 4).div_const 3)).add
        ((((hasDerivAt_id' x).pow 5).const_mul 6).div_const 5)).sub
        ((((hasDerivAt_id' x).pow 7).const_mul 4).div_const 7)).add
        (((hasDerivAt_id' x).pow 9).div_const 9))) using 1 <;> first | rfl | ring

end BioProblems.Proofs.ExposureHalfLifeAudit
