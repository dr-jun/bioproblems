import Mathlib

namespace BioProblems.Statements.EpiduralProbitCorrection

/- PMC11559227 · Results, Figs. 2–3, Discussion and Conclusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC11559227/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    658587/1000000 < x ∧ x < 658590/1000000 :=
  ⟨-658588/1000000,1,658588/1000000,by norm_num [level]⟩

end BioProblems.Statements.EpiduralProbitCorrection
