import BioProblems.Statements.IntravChipCaptureBound

namespace BioProblems.Proofs.IntravChipCaptureBound

/- PMC13389255 · Computer simulations for vessels and collection chamber, Results, Eq. for rcc, Fig. 1C · https://pmc.ncbi.nlm.nih.gov/articles/PMC13389255/ -/
open BioProblems.Statements.IntravChipCaptureBound

theorem solution_residence (h v a q : ℝ) (hh : 0 < h) (hv : 0 < v) (hq : 0 < q) :
    h/v < a*h/q ↔ q < a*v := by
  rw [div_lt_div_iff₀ hv hq]
  rw [show a*h*v=h*(a*v) by ring, mul_lt_mul_iff_right₀ hh]

theorem solution_radius (u q g r d a : ℝ) (hu : 0 < u)
    (hg : 0 < g) (hr : 0 < r) (hd : 0 < d) :
    q < (Real.pi*a^2)*(2*g*r^2*d/(9*u)) ↔
      9*u*q/(2*Real.pi*g*r^2*d)<a^2 := by
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  ring_nf

theorem solution_buoyancy (q a v : ℝ) (hq : 0 < q) (ha : 0 ≤ a) (hv : v ≤ 0) :
    ¬ q < a*v := not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos ha hv).trans hq.le)

theorem solution_scale (r d : ℝ) : (2*r)^2*(d/4)=r^2*d := by ring

theorem solution_bounds (n p a b : ℝ) (hn : 0 ≤ n) (ha : 0 < a)
    (hl : a ≤ p) (hu : p ≤ b) : capture n p/b ≤ n ∧ n ≤ capture n p/a := by
  unfold capture
  rw [div_le_iff₀ (ha.trans_le (hl.trans hu)), le_div_iff₀ ha]
  exact ⟨mul_le_mul_of_nonneg_left hu hn,mul_le_mul_of_nonneg_left hl hn⟩

theorem solution_inverse (n p : ℝ) (hp : 0 < p) : capture n p/p=n :=
  mul_div_cancel_right₀ n hp.ne'

theorem solution_nonidentifiable : (100:ℝ) ≠ 200 ∧ capture 100 (1/2)=capture 200 (1/4) ∧
    capture 100 0=capture 200 0 := by norm_num [capture]

theorem solution_selection (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) :
    x*p/(x*p+y*q) > x/(x+y) ↔ q < p := by
  change x/(x+y) < x*p/(x*p+y*q) ↔ q < p
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_left hh (mul_pos hx hy).le]
  · intro h
    linarith [mul_lt_mul_of_pos_left h (mul_pos hx hy)]

end BioProblems.Proofs.IntravChipCaptureBound
