import Mathlib

namespace BioProblems.Statements.PlasmaShellBalance

/- PMC7542472, Methods Eqs 4, 8–15, Table 2 and shell recursion before Eq 9 · https://doi.org/10.1038/s41598-020-73866-8 -/
noncomputable def annulus (s d i : ℝ) : ℝ := (2*i-1)*s^2+2*s*d

theorem nonvacuous : annulus 1 1 1 = 3 ∧ (1+1 : ℝ)^2=4 := by norm_num [annulus]

end BioProblems.Statements.PlasmaShellBalance
