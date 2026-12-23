import Mathlib

namespace BioProblems.Statements.AgeSedationCrossings

/- PMC12120960 · Statistical analysis and Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12120960/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    171419/1000000 < x ∧ x < 171422/1000000 :=
  ⟨-171420/1000000,1,171420/1000000,by norm_num [level]⟩

end BioProblems.Statements.AgeSedationCrossings
