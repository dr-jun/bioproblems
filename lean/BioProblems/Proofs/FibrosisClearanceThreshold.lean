import BioProblems.Statements.FibrosisClearanceThreshold
open BioProblems.Statements.FibrosisClearanceThreshold

namespace BioProblems.Proofs.FibrosisClearanceThreshold

/- PMC11543426 · Eqs. (1)–(14), especially (7)–(9), (13)–(14) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11543426/ -/
theorem solution_boundary (p e m a : ℝ) :
    (0 ≤ coll p e m a 0 ↔ e*m ≤ p) ∧ 0 ≤ repair p e m a 0 ∧
    (e*m ≤ p → ∀ x : ℝ, repair p e m a x = coll p e m a x) := by
  unfold repair coll
  simp only [mul_zero, sub_zero, sub_nonneg]
  exact ⟨trivial, min_le_left _ _, fun h x => by rw [min_eq_right h]⟩

theorem solution_inhibitor (m n a b c d p q : ℝ) (hm : p = a*m+c*m*n)
    (hn : q = b*n+d*m*n) :
    a*d*m^2+(a*b+c*q-p*d)*m-p*b = 0 := by
  rw [hm, hn]
  ring

theorem solution_unique (x y a b c d q : ℝ) (hx : 0 ≤ x) (hy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hq : 0 < q) :
    a*x+c*q*x/(b+d*x) < a*y+c*q*y/(b+d*y) := by
  have hy' := hx.trans hy.le
  apply add_lt_add (mul_lt_mul_of_pos_left hy ha)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hy (show 0 < c*q*b by positivity)]

theorem solution_drug (F k u x : ℝ) (hk : 0 < k) :
    F-k*u*x = k*(F/k-u*x) := by field_simp

end BioProblems.Proofs.FibrosisClearanceThreshold
