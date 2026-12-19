import BioProblems.Statements.ProgenitorBindingSwitch

open BioProblems.Statements.ProgenitorBindingSwitch

/- Eqs. (1)–(11), CSF stimulation and Figs. 5–8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6153365.1/PMC6153365.1.xml -/
namespace BioProblems.Proofs.ProgenitorBindingSwitch
noncomputable section

theorem solution_secant (k i x y : ℝ) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    boundMass k i x - boundMass k i y =
    (x-y)*(1+k*i/((1+k*x)*(1+k*y))) := by
  have ha : 0 < 1+k*x := by positivity
  have hb : 0 < 1+k*y := by positivity
  unfold boundMass
  field_simp
  ring

theorem solution_unique (k i x y : ℝ) (hk : 0 ≤ k) (hi : 0 ≤ i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : boundMass k i x = boundMass k i y) :
    x = y := by
  have hp : 0 < 1+k*i/((1+k*x)*(1+k*y)) := by positivity
  have hz := solution_secant k i x y hk hx hy
  rw [h, sub_self] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hp.ne')

theorem solution_quadratic (k i x T : ℝ) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    boundMass k i x = T ↔ k*x^2+(1+k*(i-T))*x-T = 0 := by
  have ha : 0 < 1+k*x := by positivity
  unfold boundMass
  field_simp
  constructor <;> intro he <;> linarith

theorem solution_gain_cap (u w σ : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ σ)
    (h : w*σ < 4) :
    w*σ*u*(1-u) < 1 := by
  nlinarith [mul_nonneg (mul_nonneg hw hs) (sq_nonneg (2*u-1))]

theorem solution_markup_conflict :
    (1:ℝ)/(1+Real.exp 0) = 1/2 ∧ (1+Real.exp 1)^ (0:ℕ) ≠ 1/2 := by
  norm_num

theorem solution_receptor (L K R : ℝ) (hl : 0 ≤ L) (hk : 0 < K) :
    L*R/(L+K) + K*R/(L+K) = R := by
  have hd : 0 < L+K := by linarith
  field_simp

theorem solution_sigmoid (x : ℝ) :
    0 < 1/(1+Real.exp x) ∧ 1/(1+Real.exp x) < 1 := by
  exact ⟨by positivity, (div_lt_one (by positivity : 0 < 1+Real.exp x)).mpr
    (lt_add_of_pos_right _ (Real.exp_pos x))⟩

theorem solution_basal (p c h : ℝ) :
    (-1+0.4*p+1.1*c+0.9*h) - (-1.2+0.4*p+1.1*c+0.9*h) = 1/5 ∧
    (-1:ℝ) ≠ -1.2 := by
  constructor
  · ring
  · norm_num

theorem solution_contracting_face (ρ r w D : ℝ) (hp : 0 < ρ)
    (h : w < r) (he : 0 < D) :
    ρ * (w * D - r * D) < 0 := by
  exact mul_neg_of_pos_of_neg hp (sub_neg.mpr (mul_lt_mul_of_pos_right h he))

end
end BioProblems.Proofs.ProgenitorBindingSwitch
