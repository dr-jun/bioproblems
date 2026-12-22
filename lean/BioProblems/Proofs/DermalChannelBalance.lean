import BioProblems.Statements.DermalChannelBalance
open BioProblems.Statements.DermalChannelBalance

namespace BioProblems.Proofs.DermalChannelBalance

/- PMC10718298 · Eqs. (1)–(12), Fig. 1 and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10718298/ -/
theorem solution_unmatched (p x y z : ℝ) (h : 0 < p) :
    p*(y-x)+p*(z-y)=0 ↔ z=x := by
  rw [show p*(y-x)+p*(z-y)=p*(z-x) by ring,mul_eq_zero]
  simp [h.ne',sub_eq_zero]
theorem solution_counter : (1:ℝ)*(2-1)+1*(3-2) ≠ 0 := by norm_num
theorem solution_closed (p x y z w : ℝ) :
    (p*(y-x)-z)+(w+p*(x-y))=w-z := by ring
theorem solution_renal (a b c x y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hx : 0 ≤ x) (h : x < y) : outflow a b c x < outflow a b c y := by
  unfold outflow
  have hy := hx.trans h.le
  have e : b*x/(c+x) ≤ b*y/(c+y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h.le (mul_nonneg hb hc.le)]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha) e
theorem solution_renal_bound (a b c x : ℝ) (hb : 0 ≤ b) (hc : 0 < c) (hx : 0 ≤ x) :
    a*x ≤ outflow a b c x ∧ outflow a b c x ≤ a*x+b := by
  unfold outflow
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    nlinarith
theorem solution_oral (k g a b x y : ℝ) :
    -(k+g)*x + (g*x-(a+b)*y) + (k*x+a*y) = -b*y := by ring
theorem solution_availability (k g a b : ℝ) (h : 0 < k+g) (j : 0 < a+b) :
    k/(k+g)+g/(k+g)*a/(a+b) = 1-g*b/((k+g)*(a+b)) := by field_simp; ring

end BioProblems.Proofs.DermalChannelBalance
