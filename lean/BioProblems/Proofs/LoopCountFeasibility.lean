import BioProblems.Statements.LoopCountFeasibility
open BioProblems.Statements.LoopCountFeasibility

namespace BioProblems.Proofs.LoopCountFeasibility

/- PMC7496221 · 3DeFDR-5C, Fig. 2–4, Eqs. (1)–(7), Methods variance estimation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7496221/ -/
theorem solution_nb (m w : ℝ) (hm : 0 < m) :
    (∃ r : ℝ, 0 < r ∧ w = m+m^2/r) ↔ m < w := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact lt_add_of_pos_right _ (by positivity)
  · intro h
    have h' := sub_pos.mpr h
    refine ⟨m^2/(w-m),by positivity,?_⟩
    field_simp
    ring
theorem solution_admissible (m a v : ℝ) (hm : 0 < m) :
    (∃ r : ℝ, 0 < r ∧ blend m a v = m+m^2/r) ↔ m < a*m^2+v := by
  rw [solution_nb m _ hm]
  unfold blend
  constructor <;> intro h <;> linarith
theorem solution_impossible :
    ¬ ∃ r : ℝ, 0 < r ∧ blend 1 (1/4) 0 = 1+1^2/r := by
  rw [solution_admissible 1 _ _ (by norm_num)]
  norm_num
theorem solution_corrected (m w ε : ℝ) (hm : 0 < m) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ max w (m+ε) = m+m^2/r := by
  rw [solution_nb _ _ hm]
  exact lt_of_lt_of_le (by linarith : m < m+ε) (le_max_right _ _)

end BioProblems.Proofs.LoopCountFeasibility
