import BioProblems.Statements.OridoninExposureBounds

noncomputable section
namespace BioProblems.Proofs.OridoninExposureBounds
open BioProblems.Statements.OridoninExposureBounds

theorem solution_statistic (d a b : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 2.82)
    (ha : 4.375 ≤ a) (hb : 4.805 ≤ b) : score d a b < 5/4 := by
  have h : 0 < a^2+b^2 := by nlinarith
  rw [score,div_lt_iff₀ h]
  nlinarith [sq_nonneg (a-4.375),sq_nonneg (b-4.805)]

theorem solution_cdf (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/3) :
    1-central z/central 1 > 1/20 := by
  have hz2 : z^2 ≤ 1 := by nlinarith
  have h5 : z^5 ≤ z^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hz2 (show 0 ≤ z^3 by positivity)]
  have h9 : z^9 ≤ z^7 := by
    nlinarith [mul_le_mul_of_nonneg_left hz2 (show 0 ≤ z^7 by positivity)]
  unfold central
  norm_num
  linarith [show 0 ≤ z^3 by positivity,show 0 ≤ z^7 by positivity]

theorem solution_rounding (d a b z : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 2.82)
    (ha : 4.375 ≤ a) (hb : 4.805 ≤ b) (hz : 0 ≤ z)
    (h : z^2*(10+score d a b)=score d a b) :
    1-central z/central 1 > 1/20 := by
  have hs := solution_statistic d a b hd hd' ha hb
  have h0 : 0 ≤ score d a b := by unfold score; positivity
  apply solution_cdf z hz
  by_contra! u
  have hp : 1/9 < z^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hp (show 0 < 10+score d a b by linarith)]

theorem solution_two_mechanisms :
    (223:ℝ)/524 < 1/2 ∧ (1:ℝ)/2 < 223/262 ∧
    exposure (223/524) (1/2)=exposure (223/262) 1 ∧
    exposure (223/262) 1 / exposure (1/2) 1 = 223/131 := by norm_num [exposure]

theorem solution_conversion (q a c : ℝ) :
    q/(a*(c/1000))=1000*(q/(a*c)) ∧ (40:ℝ) ≠ 20 := by
  constructor
  · ring_nf
  · norm_num

theorem solution_full_profile (F V CL s D : ℝ) (hs : 0 < s) (kernel : ℝ → ℝ) :
    (s*F)/(s*V)*D*kernel (s*CL/(s*V)) = F/V*D*kernel (CL/V) := by
  rw [mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ hs.ne']

theorem solution_physical_scale (F G V CL : ℝ) (hf : 0 < F) (hg : 0 < G)
    (hv : 0 < V) (hc : 0 < CL) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ G/v=F/V ∧ c/v=CL/V := by
  refine ⟨G/F*V,G/F*CL,by positivity,by positivity,?_,?_⟩
  · field_simp
  · exact mul_div_mul_left _ _ (by positivity : G/F ≠ 0)

theorem solution_consumed (V t : ℝ) (ht : 0 < t) :
    (V*0.693/t)*t=V*0.693 := div_mul_cancel₀ _ ht.ne'

end BioProblems.Proofs.OridoninExposureBounds
