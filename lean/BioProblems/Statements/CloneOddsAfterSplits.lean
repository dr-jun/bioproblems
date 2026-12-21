import Mathlib

namespace BioProblems.Statements.CloneOddsAfterSplits

/- PMC6612866 · Sections 2.1–2.3, Eqs. 1–13, Proposition 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6612866/ -/
/-- Post-birth odds, between-event growth factor, and retention fractions. -/
noncomputable def odds (e g child parent : ℝ) : ℝ := (e/(1-e))*g*(child/parent)

theorem nonvacuous : ∃ e g c p : ℝ, 0 < e ∧ e < 1 ∧ 0 < g ∧ 0 < c ∧ 0 < p ∧
    odds e g c p = 1 := by
  exact ⟨1/100, 99, 1, 1, by norm_num [odds]⟩

end BioProblems.Statements.CloneOddsAfterSplits
