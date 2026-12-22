import BioProblems.Statements.StellateProfilePenalty
open BioProblems.Statements.StellateProfilePenalty

namespace BioProblems.Proofs.StellateProfilePenalty

/- PMC3527226 · Eqs. (1)–(3), Figs. 3–4 and 7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3527226/ -/
theorem solution_square (u v a b z : ℝ) (h : 0 < u+v) :
    cost u v a b z = (u+v)*(z-(u*a+v*b)/(u+v))^2+u*v*(a-b)^2/(u+v) := by
  unfold cost
  field_simp
  ring
theorem solution_joint (u v a b t : ℝ) (h : 0 < u+v) :
    (∃ z : ℝ, cost u v a b z < t) ↔ u*v*(a-b)^2/(u+v) < t := by
  constructor
  · rintro ⟨z,hz⟩
    rw [solution_square u v a b z h] at hz
    exact lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg h.le (sq_nonneg _))) hz
  · intro ht
    refine ⟨(u*a+v*b)/(u+v), ?_⟩
    rw [solution_square u v a b _ h]
    simpa using ht
theorem solution_disjoint (p q : ℝ → ℝ) (d e t : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z) (hd : t ≤ d) (he : t ≤ e)
    (sep : ¬ ∃ z, p z < d ∧ q z < e) : ¬ ∃ z, p z + q z < t := by
  rintro ⟨z,h⟩
  exact sep ⟨z, by linarith [hq z], by linarith [hp z]⟩
theorem solution_ratio :
    (2-1:ℝ)^2 < 4 ∧ (11-12:ℝ)^2 < 4 ∧ (11:ℝ) < 10*2 := by norm_num

end BioProblems.Proofs.StellateProfilePenalty
