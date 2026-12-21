import Mathlib

namespace BioProblems.Statements.TumorQuartetContrast

/- PMC10691101 · IS and UEM definitions, Fig. 1, Theorems 1–4, Eqs. 1–16 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10691101/ -/
noncomputable def triple (a b m x y : ℝ) :=
    (1-m)^3*(1-a-b)*((1-b)*y-a*x)
theorem nonvacuous : triple (3/4) (1/2) 0 0 (1/4)= -1/32 := by norm_num [triple]

end BioProblems.Statements.TumorQuartetContrast
