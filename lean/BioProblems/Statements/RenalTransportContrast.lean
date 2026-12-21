import Mathlib

namespace BioProblems.Statements.RenalTransportContrast

/- PMC8246729, Methods R definition and CKD criterion, Tables 1–2, Fig 2 · https://doi.org/10.1002/cpt.1205 -/
def Pass (s o : ℝ) : Prop := 4/5 ≤ s/o ∧ s/o ≤ 6/5

theorem nonvacuous : Pass 2.20 2.72 ∧ Pass 2.75 2.72 := by norm_num [Pass]

end BioProblems.Statements.RenalTransportContrast
