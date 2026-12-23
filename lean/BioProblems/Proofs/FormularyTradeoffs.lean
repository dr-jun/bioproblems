import BioProblems.Statements.FormularyTradeoffs
open BioProblems.Statements.FormularyTradeoffs

namespace BioProblems.Proofs.FormularyTradeoffs

/- PMC7923485 · Methods, MAUT VTO, NR and R (1–2), ACEA VTO and PVTO, Results MCDA and ACEA properties 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7923485/ -/
theorem solution_slope (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*s+b = 0 ↔ s = -b/a) ∧ a*(b/a)+b ≠ 0 := by
  rw [eq_div_iff ha.ne',mul_div_cancel₀ b ha.ne']
  refine ⟨?_,by linarith⟩
  constructor <;> intro h <;> linarith

theorem solution_exchange (x y p : ℝ) (hx : 0 < x) (hy : 0 < y) (hp : 0 ≤ p) :
    (2*y*(2+x^2)/5)/(p*(2*x*(2+y^2)/5)+(1-p)*(4*x/5)) = price x y p := by
  rw [show p*(2*x*(2+y^2)/5)+(1-p)*(4*x/5)=2*x*(2+p*y^2)/5 by ring]
  unfold price den
  rw [show 2/y+p*y=(2+p*y^2)/y by field_simp]
  field_simp

theorem solution_order (x y p : ℝ) (hx : 0 < x) (h : x < y) (hy : y ≤ 1)
    (hp : 0 ≤ p) (hu : p ≤ 1) : den y p < den x p := by
  have h' := hx.trans h
  have he : p*x*y ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hu hx.le
    nlinarith [mul_le_mul_of_nonneg_left hy (mul_nonneg hp hx.le)]
  have hh : den x p - den y p = (y-x)*(2-p*x*y)/(x*y) := by
    unfold den
    field_simp
    ring
  rw [← sub_pos,hh]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem solution_substitutes (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ 1) (hv : y ≤ 1) :
    -4*x*y/5 < 0 ∧ 0 < (2+x^2)*(2+y^2)-4*x^2*y^2 := by
  have he : x^2*y^2 ≤ 1*y^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg y)
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem solution_directions (x y t p : ℝ) (hx : 0 < x) (h : x < y) (hy : y ≤ 1)
    (ht : 0 < t) (hp : 0 ≤ p) (hu : p ≤ 1) :
    price y t p < price x t p ∧ price t x p < price t y p := by
  have hd (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 < den a b := by
    unfold den
    positivity
  unfold price
  rw [div_lt_div_iff_of_pos_right (hd t p ht hp),div_lt_div_iff₀ (hd x p hx hp)
    (hd y p (hx.trans h) hp),mul_lt_mul_iff_right₀ (hd t 1 ht (by norm_num))]
  exact ⟨solution_order x y 1 hx h hy (by norm_num) le_rfl,solution_order x y p hx h hy hp hu⟩

theorem solution_criterion (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    a/c < b/d ↔ a*d < b*c := div_lt_div_iff₀ hc hd

end BioProblems.Proofs.FormularyTradeoffs
