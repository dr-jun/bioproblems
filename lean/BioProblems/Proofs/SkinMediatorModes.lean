import BioProblems.Statements.SkinMediatorModes
open BioProblems.Statements.SkinMediatorModes

namespace BioProblems.Proofs.SkinMediatorModes

/- PMC10796066 · Eqs. 1A–2B, Figs. 1J, 2–4 and S1–S4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10796066/ -/
theorem solution_hill (x y : ℝ) :
    H x - H y = (x-y)*(x+y)/((1+x^2)*(1+y^2)) := by
  unfold H
  field_simp
  ring

theorem solution_polynomial (j b c d p q m : ℝ) :
    detMode j b c d p q m = j*d-b*c-(q*j+p*d)*m+p*q*m^2 := by
  unfold detMode
  ring

theorem solution_band {j b c d p q m : ℝ} (hp : 0 < p) (hq : 0 < q) :
    detMode j b c d p q m < 0 ↔
    (2*p*q*m-(q*j+p*d))^2 < (q*j+p*d)^2-4*p*q*(j*d-b*c) := by
  rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < 4*p*q), mul_zero]
  unfold detMode
  constructor <;> intro h <;> linarith

theorem solution_equal {j b c d p m : ℝ} (ht : j+d < 0) (hd : 0 < j*d-b*c)
    (hp : 0 ≤ p) (hm : 0 ≤ m) : 0 < detMode j b c d p p m := by
  unfold detMode
  nlinarith [sq_nonneg (p*m),mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hm) ht.le]

theorem solution_zero {j b c d q m : ℝ} (hq : 0 < q) (hj : 0 < j) :
    detMode j b c d 0 q m < 0 ↔ (j*d-b*c)/(q*j) < m := by
  rw [div_lt_iff₀ (by positivity)]
  unfold detMode
  constructor <;> intro h <;> linarith

theorem solution_quench {a i q r : ℝ} (ha : 0 < a) (hi : 0 ≤ i)
    (hq : 0 ≤ q) (hr : q < 2*r) :
    q*H a/(i+1) - r*a < 0 := by
  have hh : H a ≤ a/2 := by
    unfold H
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha.le (sq_nonneg (a-1))]
  rw [sub_neg,div_lt_iff₀ (by positivity)]
  have h : 0 < r := by linarith
  nlinarith [mul_nonneg (mul_pos h ha).le hi, mul_le_mul_of_nonneg_left hh hq]

theorem solution_hill_slope (x : ℝ) :
    2*x/(1+x^2)^2 ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x-1),sq_nonneg (x^2)]

theorem solution_contraction {a i p q x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : p+q < a) (hi : p+q < i)
    (h : 0 < x+y) : p*(x+y)+q*(x+y) < a*x+i*y := by
  nlinarith [mul_lt_mul_of_pos_right (lt_min ha hi) h,
    mul_le_mul_of_nonneg_right (min_le_left a i) hx, mul_le_mul_of_nonneg_right (min_le_right a i) hy]

end BioProblems.Proofs.SkinMediatorModes
