import Mathlib

namespace BioProblems.Statements.AxillaryTemperatureProbit

/- PMC12301301 · Dixon rule and Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12301301/ -/
def level (a b x z : ℝ) : Prop := a+b*x=z

theorem nonvacuous : ∃ a b x : ℝ, 0 < b ∧ level a b x 0 ∧
    243097/1000000 < x ∧ x < 243100/1000000 :=
  ⟨-243098/1000000,1,243098/1000000,by norm_num [level]⟩

end BioProblems.Statements.AxillaryTemperatureProbit
