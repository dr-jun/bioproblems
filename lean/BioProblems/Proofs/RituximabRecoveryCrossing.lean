import BioProblems.Statements.RituximabRecoveryCrossing
open BioProblems.Statements.RituximabRecoveryCrossing

namespace BioProblems.Proofs.RituximabRecoveryCrossing

/- PMC11746908 · K-PD structural model, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11746908/ -/
theorem solution_cross (i k e a d b : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    0 < drift i k e a d b ↔ (k*b*(1+e)-i)*a < (i-k*b)*d := by
  have h : 0 < a+d := by linarith
  have eq : drift i k e a d b * (a+d) = (i-k*b)*d - (k*b*(1+e)-i)*a := by
    unfold drift
    field_simp
    ring
  rw [← mul_pos_iff_of_pos_right h, eq, sub_pos]

theorem solution_forcing (i k e x y d b : ℝ) (hx : 0 ≤ x) (hy : x < y)
    (hd : 0 < d) (hk : 0 < k) (he : 0 < e) (hb : 0 < b) :
    drift i k e y d b < drift i k e x d b := by
  have h : 0 < y+d := by linarith
  have h' : e*x/(x+d) < e*y/(y+d) := by
    rw [div_lt_div_iff₀ (by positivity) h]
    nlinarith [mul_pos (mul_pos he hd) (sub_pos.mpr hy)]
  unfold drift
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_right h' 1) hk) hb) i

theorem solution_late (i k e d b : ℝ) (hd : 0 < d) :
    drift i k e 0 d b = i-k*b ∧ drift i k e d d b = i-k*(1+e/2)*b := by
  unfold drift
  constructor
  · ring_nf
  · field_simp
    ring

end BioProblems.Proofs.RituximabRecoveryCrossing
