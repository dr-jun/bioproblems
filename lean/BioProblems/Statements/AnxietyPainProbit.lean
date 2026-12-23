import Mathlib

namespace BioProblems.Statements.AnxietyPainProbit

/- PMC11635161 · Methods, Table 2 and Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11635161/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    142230/1000000 < x ∧ x < 142233/1000000 :=
  ⟨-142231/1000000,1,142231/1000000,by norm_num [level]⟩

end BioProblems.Statements.AnxietyPainProbit
