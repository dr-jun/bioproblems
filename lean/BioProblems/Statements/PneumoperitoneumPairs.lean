import Mathlib

namespace BioProblems.Statements.PneumoperitoneumPairs

/- PMC6998344 · Dixon up-and-down rule, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6998344/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    5160423/1000000 < x ∧ x < 5160426/1000000 :=
  ⟨-5160424/1000000,1,5160424/1000000,by norm_num [level]⟩

end BioProblems.Statements.PneumoperitoneumPairs
