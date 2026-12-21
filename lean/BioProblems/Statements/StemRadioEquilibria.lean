import Mathlib

namespace BioProblems.Statements.StemRadioEquilibria

/- PMC13230961, Eq. 1 and Table 2, equilibria E(1)–E(3), Eqs 4–11 · https://doi.org/10.1038/s41598-026-47796-w -/
def steady (S D e d p q : ℝ) :=
  (2*p-1)*e*S+q*D=0 ∧ 2*(1-p)*e*S-(d+q)*D=0
theorem nonvacuous : steady 1 1 1 1 0 1 := by norm_num [steady]

end BioProblems.Statements.StemRadioEquilibria
