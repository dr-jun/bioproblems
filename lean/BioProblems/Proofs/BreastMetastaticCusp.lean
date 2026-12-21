import BioProblems.Statements.BreastMetastaticCusp
open BioProblems.Statements.BreastMetastaticCusp

namespace BioProblems.Proofs.BreastMetastaticCusp

/- PMC11132523 · Analytical methods, Eq. 1, numerical approach, Figs. 3–5 and Supplementary Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11132523/ -/
theorem solution_eliminate {b r k x y : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hx : 1/(1+b) - r*x = 0) (hy : 1000*x^5/(2^5+x^5)-y-200*y*b = 0) :
    (1/50 + (999/50)*k^3/(k^3+b^3) - b - 200*y*b) = reduced b r k := by
  have hxr : x = 1/(r*(1+b)) := by
    field_simp at hx ⊢
    nlinarith
  rw [hxr] at hy
  have hyl : y = 1000/((1+200*b)*(1+(2*r*(1+b))^5)) := by
    field_simp at hy ⊢
    linear_combination -hy
  rw [hyl]
  unfold reduced
  ring

/-- Adjugate test after triangular elimination of the first two equations. -/
theorem solution_schur {a b c d e f g : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    a*(d*g-e*f)+b*c*f = a*d*(g - f*(e-c*b/a)/d) := by
  field_simp
  ring

theorem solution_tangent {u v a b : ℝ} (hu : 0 < u) (h : 0 < u*b-v*a) :
    u*(-v/u)+v = 0 ∧ 0 < a*(-v/u)+b := by
  constructor
  · field_simp
    ring
  · field_simp
    linarith

theorem solution_supplement_toggle :
    1-((199/100:ℝ)/2)^2 ≠ 0 ∧
    (∀ m : ℝ, 0 ≤ m → (1-(m/2)^2 = 0 ↔ m = 2)) := by
  refine ⟨by norm_num, ?_⟩
  intro m hm
  constructor
  · intro h
    nlinarith
  · rintro rfl
    norm_num

theorem solution_toggle_center {m : ℝ} (hm : 0 ≤ m) :
    (1-(m/2)^2 < 0 ↔ 2 < m) := by
  constructor <;> intro h <;> nlinarith

theorem solution_cusp_normal_form (u v t : ℝ) :
    (t^3+u*t+v = 0 ∧ 3*t^2+u = 0) ↔ u = -3*t^2 ∧ v = 2*t^3 := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by linarith,by linear_combination h - t*g⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

theorem solution_rounded_boundary (kc : ℝ)
    (h : 13435268879/100000000000 < kc) :
    (13/100:ℝ) < 131/1000 ∧ (131/1000:ℝ) < kc ∧
      ¬ (∀ k : ℝ, 13/100 < k → kc < k) := by
  refine ⟨by norm_num,by linarith,?_⟩
  intro H
  linarith [H (131/1000) (by norm_num)]

theorem solution_limit_test (x y : ℝ) (hy : 0 < y) :
    1/(1+y)-0*x ≠ 0 := by
  simp only [zero_mul, sub_zero]
  exact ne_of_gt (by positivity)

end BioProblems.Proofs.BreastMetastaticCusp
