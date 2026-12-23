import Mathlib

namespace BioProblems.Statements.ObesityCiprofolQuantiles

/- PMC12051986 · Modified Dixon design, Figs. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12051986/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    346888/1000000 < x ∧ x < 346891/1000000 :=
  ⟨-346889/1000000,1,346889/1000000,by norm_num [level]⟩

end BioProblems.Statements.ObesityCiprofolQuantiles
