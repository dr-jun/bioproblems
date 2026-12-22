import BioProblems.Statements.NanogCanonical
open BioProblems.Statements.NanogCanonical

namespace BioProblems.Proofs.NanogCanonical

/- 1010.3268 · Canonical correlation analysis, 14 acetylation coordinates, one RNA variable · https://arxiv.org/src/1010.3268 -/
theorem solution_bound (x y u v : ℝ) (h : 0 < x^2+y^2) (k : 0 < u^2+v^2) :
    corrSq x y u v ≤ 1 ∧ (corrSq x y u v = 1 ↔ x*v=y*u) := by
  unfold corrSq
  rw [div_le_iff₀ (mul_pos h k),div_eq_iff (mul_pos h k).ne']
  have gap : 1*((x^2+y^2)*(u^2+v^2))-(u*x+v*y)^2 = (x*v-y*u)^2 := by ring
  constructor
  · linarith [sq_nonneg (x*v-y*u)]
  constructor
  · intro he
    have : (x*v-y*u)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · intro he
    rw [he] at gap
    linarith
theorem solution_tie : corrSq 1 0 0 0 = corrSq 0 1 0 0 ∧
    ¬ ∃ k : ℝ, (1:ℝ) = k*0 ∧ (0:ℝ) = k*1 := by norm_num [corrSq]
theorem solution_duplicate (x y : ℝ) (h : x+y ≠ 0) :
    (x+y)^2 / ((x+y)^2*2) = 1/2 := by field_simp

end BioProblems.Proofs.NanogCanonical
