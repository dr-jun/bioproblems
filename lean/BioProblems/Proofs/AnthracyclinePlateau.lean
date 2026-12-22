import BioProblems.Statements.AnthracyclinePlateau

noncomputable section
namespace BioProblems.Proofs.AnthracyclinePlateau
open BioProblems.Statements.AnthracyclinePlateau

theorem solution_raw (b p k x : ℝ) (hp : 0 < p) (hk : 0 < k) (hx : 0 < x) :
    b < b+p*x/(k+x) := by exact lt_add_of_pos_right _ (by positivity)

theorem solution_plateau (b p k x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) :
    rate b p k x = p+(b-p)*k/(k+x) ∧ rate b p k k = (b+p)/2 := by
  unfold rate
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem solution_order (x : ℝ) (hx : 0 < x) :
    rate 586 459 7.80 x < rate 586 515 62.55 x := by
  unfold rate
  apply add_lt_add_right
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem solution_offsets (f b k : ℝ) (hb : b ≠ 0) :
    f/(1+k*0)+b ≠ f ∧ glow f b k 0 = f ∧ (2+b*0)/2 ≠ (2+b)*0/2 := by
  simp [glow,hb]

theorem solution_filter (a b x : ℝ) : (a+b*x)/2=(a+b)*x/2 ↔ a=0 ∨ x=1 := by
  constructor
  · intro e
    have h : a*(x-1) = 0 := by linarith
    exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
  · rintro (rfl|rfl) <;> ring

theorem solution_parameters (a k x y : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hx : 0 < x) (hxy : x < y) :
    let u := dropAt a k x
    let v := dropAt a k y
    0 < y*u-x*v ∧ x*y*(v-u)/(y*u-x*v) = k := by
  dsimp [dropAt]
  have hy := hx.trans hxy
  have h : 0 < y*(a*x/(k+x))-x*(a*y/(k+y)) := by
    rw [sub_pos,← mul_div_assoc,← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_pos (show 0 < a*x*y by positivity) (sub_pos.mpr hxy)]
  refine ⟨h,(div_eq_iff h.ne').mpr ?_⟩
  field_simp
  ring

theorem solution_km_bands :
    (7.80:ℝ)+3.47 < 62.55-9.20 ∧ (586:ℝ)+515 ≠ 515 ∧ (586:ℝ)+459 ≠ 459 ∧
    (62.55:ℝ)/7.80 = 417/52 := by norm_num

end BioProblems.Proofs.AnthracyclinePlateau
