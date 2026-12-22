import Mathlib

namespace BioProblems.Statements.MaskDoseCenters

/- PMC13383988 · Dose finding, Statistical Analysis, Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13383988/ -/
def doseSegment (x a b u v : ℝ) : Prop :=
  a ≤ x ∧ x ≤ b ∧ (x-a)*(v-u)=(9/10-u)*(b-a)
theorem nonvacuous : ∃ x, doseSegment x (3/20) (1/5) (11/13) (24/25) :=
  ⟨257/1480, by norm_num [doseSegment]⟩

end BioProblems.Statements.MaskDoseCenters
