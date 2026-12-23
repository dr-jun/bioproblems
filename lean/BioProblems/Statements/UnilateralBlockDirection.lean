import Mathlib

namespace BioProblems.Statements.UnilateralBlockDirection

/- PMC12328334 · Dixon response rule and Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12328334/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    11125411/1000000 < x ∧ x < 11125414/1000000 :=
  ⟨-11125412/1000000,1,11125412/1000000,by norm_num [level]⟩

end BioProblems.Statements.UnilateralBlockDirection
