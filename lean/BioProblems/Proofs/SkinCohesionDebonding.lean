import BioProblems.Statements.SkinCohesionDebonding
open BioProblems.Statements.SkinCohesionDebonding

namespace BioProblems.Proofs.SkinCohesionDebonding

/- PMC6562193, Drying stress profiles and Corneocyte cohesion tests, Eqs. (1)–(3) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6562193/ -/
theorem solution_derivative (a h b e : ℝ) :
    HasDerivAt (fun x : ℝ => 8*(x+16*h/25)^3/(e*b*h^3))
      (24*(a+16*h/25)^2/(e*b*h^3)) a := by
  have h1 : HasDerivAt (fun x : ℝ => x+16*h/25) 1 a :=
    (hasDerivAt_id' a).add_const _
  have h2 := ((h1.pow 3).const_mul 8).div_const (e*b*h^3)
  rw [show 24*(a+16*h/25)^2=8*((3:ℝ)*(a+16*h/25)^2*1) by ring]
  exact h2

theorem solution_release (p a h b e : ℝ) :
    p^2/(2*b)*(24*(a+16*h/25)^2/(e*b*h^3))=fracture p a h b e := by
  unfold fracture
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem solution_comparison (p q a c h b e : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hh : 0<h) (hb : 0<b) (he : 0<e) :
    fracture p a h b e < fracture q c h b e ↔ p*(a+16*h/25)<q*(c+16*h/25) := by
  unfold fracture
  rw [div_lt_div_iff_of_pos_right (by positivity),mul_assoc,mul_assoc 12,
      mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<12),←mul_pow,←mul_pow]
  exact sq_lt_sq₀ (by positivity) (by positivity)

theorem solution_stress (u v h k : ℝ) (hh : 0<h) (hk : 0<k) :
    u/h<v/k ↔ u*k<v*h := div_lt_div_iff₀ hh hk

theorem solution_order_flip :
    (1:ℝ)<2 ∧ fracture 1 4 1 1 1>fracture 2 1 1 1 1 := by norm_num [fracture]

theorem solution_scaling (p a h b e t : ℝ) (ht : 0 < t) (hh : 0<h) (hb : 0<b) (he : 0<e) :
    fracture p (a*t) (h*t) (b*t) e=fracture p a h b e/t^3 := by
  unfold fracture
  field_simp

theorem solution_bad_unit (z : ℝ) (h : 0.505*z ≤ 2.75) :
    z<6 ∧ 1.25*10000>z ∧ 0.245*z<1.25*10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem solution_unit_repair :
    let z : ℝ := 5.3
    1.25≤0.24*z ∧ 0.24*z<1.35 ∧ 2.65≤0.51*z ∧ 0.51*z<2.75 ∧
    1.05≤0.21*z ∧ 0.21*z<1.15 := by norm_num

theorem solution_convert (z : ℝ) : z/((1/100)^2)=10000*z := by ring

end BioProblems.Proofs.SkinCohesionDebonding
