import BioProblems.Statements.RadioImmuneFold
open BioProblems.Statements.RadioImmuneFold

/- Eq. (1), Cases 1–3 and primary response, Eqs. (2)–(10).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10409909.1/PMC10409909.1.xml -/
namespace BioProblems.Proofs.RadioImmuneFold
noncomputable section

theorem solution_fold (x : ℝ) (hx : 0 < x) : 0 ≤ foldPoly x ∧ (foldPoly x = 0 ↔ x=1) := by
  have hp : 0 < 3*x^3+6*x^2+4*x+2 := by positivity
  rw [show foldPoly x = (x-1)^2*(3*x^3+6*x^2+4*x+2) by unfold foldPoly; ring]
  exact ⟨by positivity, by simp [hp.ne',sub_eq_zero]⟩
theorem solution_jury (u h q : ℝ) :
    1-(1+2*u*q/3+(1-h))+((1+2*u*q/3)*(1-h)+h*u*(1-q)) =
    h*u*(1-5*q/3) := by ring
theorem solution_escape (w L k s u : ℝ) (hL : 0 < L) (hs : 0 < s)
    (hk : 0 ≤ k) (hu : 0 < u) :
    response w L k s < u ↔ w/(u*s)-1/(L*s) < k := by
  unfold response
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  constructor <;> intro h <;> linarith
theorem solution_equivalent_sign (w L k s u : ℝ) (hL : 0 < L) (hs : 0 < s)
    (hk : 0 ≤ k) : u < response w L k s ↔ u < L*(w-u*k*s) := by
  unfold response
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith
theorem solution_wrong_value :
    response 1 1 1 1 ≠ 1*(1-(1:ℝ)/4*1*1) := by norm_num [response]
theorem solution_high_escape (u k s w L : ℝ) (hu : 0 < u) (hk : 0 < k)
    (hs : 0 < s) (hL : 0 < L) (h : w ≤ u*k*s) : response w L k s < u := by
  unfold response
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h hL.le]

theorem solution_upper_envelope (w u s k M L : ℝ)
    (hw : 0 < w) (hu : 0 < u) (hs : 0 < s) (hk : 0 ≤ k)
    (hm : 0 < M) (hl : 0 ≤ L) (hb : L ≤ M)
    (hf : w/(u*s)-1/(M*s) < k) : response w L k s < u := by
  have h := (solution_escape w M k s u hm hs hk hu).mpr hf
  refine lt_of_le_of_lt ?_ h
  unfold response
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb hw.le]
theorem solution_positive_floor (w u L k s : ℝ)
    (hl : 0 ≤ L) (hu : 0 < u) (hk : 0 ≤ k) (hs : 0 < s) (h : w*L < u) :
    response w L k s < u := by
  unfold response
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_nonneg hu.le (mul_nonneg (mul_nonneg hk hs.le) hl)]

end
end BioProblems.Proofs.RadioImmuneFold
