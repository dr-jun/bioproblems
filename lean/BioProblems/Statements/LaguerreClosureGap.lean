import Mathlib

namespace BioProblems.Statements.LaguerreClosureGap

/- PMC10440950 · Eqs. 2.1–3.5, 3.15–3.21, Theorems 3.5–3.9, Corollary 3.10, Eq. 4.4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10440950/ -/
noncomputable def err (a b : ℝ) :=
    1/5-a/2-2*b/3+a^2/3+a*b+b^2
theorem nonvacuous : err 1 (-1/6)=1/180 := by norm_num [err]

end BioProblems.Statements.LaguerreClosureGap
