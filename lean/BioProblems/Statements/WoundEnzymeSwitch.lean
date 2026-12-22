import Mathlib

namespace BioProblems.Statements.WoundEnzymeSwitch

/- PMC3131498, equations (2)–(15), Fig. 2 and sections 3–4.3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3131498/ -/
def physicallyPossible (s u v i w j p q : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ i ∧ 0 ≤ w ∧ 0 ≤ j ∧ 0 ≤ p ∧ 0 ≤ q
theorem nonvacuous : physicallyPossible 1 0 0 0 0 0 0 0 ∧
    physicallyPossible (1/2) 0 0 (1/4) 0 0 (1/8) (1/8) := by
  norm_num [physicallyPossible]

end BioProblems.Statements.WoundEnzymeSwitch
