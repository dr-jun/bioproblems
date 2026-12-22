import BioProblems.Statements.ClonalMarrowSqueeze
open BioProblems.Statements.ClonalMarrowSqueeze

namespace BioProblems.Proofs.ClonalMarrowSqueeze

/- arXiv 2401.05316, section 2 system (2), (*), (**), stability theorem and Global Stability remark · https://arxiv.org/abs/2401.05316 -/
theorem solution_width (r k a b : ℝ) (hk : 0 ≤ k) (hab : a ≤ b) :
    response r k a - response r k b ≤ k*(b-a) := by
  have h := mul_nonneg hk (sub_nonneg.mpr hab)
  unfold response
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg h (le_max_left _ _))
    (by linarith [le_max_right (0:ℝ) (r-k*b)])

theorem solution_squeeze (x X y Y r R k : ℝ) (hk : 0 < k) (h : k < 1)
    (hx : x ≤ X) (hy : y ≤ Y)
    (hl : response r k Y ≤ x) (hu : X ≤ response r k y)
    (hl' : response R 1 X ≤ y) (hu' : Y ≤ response R 1 x) :
    X=x ∧ Y=y ∧ x=response r k y ∧ y=response R 1 x := by
  have h₁ := solution_width r k y Y hk.le hy
  have h₂ := solution_width R 1 x X zero_le_one hx
  have he : Y=y := by
    by_contra ne
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr (hy.lt_of_ne (Ne.symm ne)))]
  subst Y
  have hd : X=x := by linarith
  subst X
  exact ⟨rfl, rfl, le_antisymm hu hl, le_antisymm hu' hl'⟩

theorem solution_coexist (r R k : ℝ) (h : k < 1) (h₁ : r < R) (h₂ : k*R < r) :
    let x := (r-k*R)/(1-k)
    let y := (R-r)/(1-k)
    0 < x ∧ 0 < y ∧ x = response r k y ∧ y = response R 1 x := by
  have hd := sub_pos.mpr h
  have hx := div_pos (sub_pos.mpr h₂) hd
  have hy := div_pos (sub_pos.mpr h₁) hd
  unfold response
  dsimp
  rw [show r-k*((R-r)/(1-k)) = (r-k*R)/(1-k) by field_simp; ring,
      show R-1*((r-k*R)/(1-k)) = (R-r)/(1-k) by field_simp; ring,
      max_eq_right hx.le, max_eq_right hy.le]
  exact ⟨hx,hy,rfl,rfl⟩

theorem solution_edges (r R k : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (R ≤ r → response r k 0 = r ∧ response R 1 r = 0) ∧
    (r ≤ k*R → response r k R = 0 ∧ response R 1 0 = R) := by
  constructor <;> intro h <;> simp [response, max_eq_right hr.le, max_eq_right hR.le,
    max_eq_left (sub_nonpos.mpr h)]

theorem solution_scaled_box (k d : ℝ) (hk : 0 < k) (h : k < 1) (hd : 0 < d) :
    k*d < ((1+k)/2)*d ∧ ((1+k)/2)*d < d ∧ 0 < ((1+k)/2)*d := by
  have a := mul_pos (sub_pos.mpr h) hd
  exact ⟨by linarith, by linarith, by positivity⟩

theorem solution_one_clone (a b c x z f : ℝ) :
    (x*f-a*x+b*z)+(a*x-b*z) = x*f ∧
    (c*(f-a)+a*c) = c*f := by constructor <;> ring

theorem solution_frozen_sign (c h r k s x : ℝ) (hc : 0 < c) (hh : 0 < h)
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hs : 0 ≤ s) :
    0 < c*((1+h*r)/(1+h*(x+k*s))-1) ↔ x < r-k*s := by
  have hd : 0 < 1+h*(x+k*s) := by positivity
  rw [mul_pos_iff_of_pos_left hc, sub_pos, lt_div_iff₀ hd, one_mul,
    add_lt_add_iff_left, mul_lt_mul_iff_right₀ hh]
  constructor <;> intro u <;> linarith

end BioProblems.Proofs.ClonalMarrowSqueeze
