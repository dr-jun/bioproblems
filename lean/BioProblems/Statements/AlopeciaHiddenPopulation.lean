import Mathlib

namespace BioProblems.Statements.AlopeciaHiddenPopulation

/- PMC9979012, Methods Prevalence and Incidence, incidence cohort Table, Results by subgroup, Limitations · https://doi.org/10.1001/jamadermatol.2023.0002 -/
def Possible (q p : ℝ) : Prop :=
  ∃ s f : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ f ∈ Set.Icc (0 : ℝ) 1 ∧
    q = s*p + f*(1-p)

def Truthful (q p : ℝ) : Prop :=
  ∃ s ∈ Set.Icc (0 : ℝ) 1, q = s*p

theorem nonvacuous : Truthful (9146/10000000) (9146/5000000) :=
  ⟨1/2, by norm_num, by norm_num⟩

end BioProblems.Statements.AlopeciaHiddenPopulation
