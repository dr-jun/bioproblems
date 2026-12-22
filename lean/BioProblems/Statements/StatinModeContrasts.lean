import Mathlib

namespace BioProblems.Statements.StatinModeContrasts

/- PMC13532064 · Boolean logic model, gene assignment, Table 1 and Fig. 2A · https://pmc.ncbi.nlm.nih.gov/articles/PMC13532064/ -/
def template (x : Fin 4 → ℤ) (i j : Fin 4) : ℤ := x j - x i
def mixed (x : Fin 4 → ℤ) : Prop := (∃ i, x i=0) ∧ (∃ j, x j=1)
theorem nonvacuous : mixed (fun i => if i=1 then 1 else 0) := by
  exact ⟨⟨0,by decide⟩,⟨1,by decide⟩⟩

end BioProblems.Statements.StatinModeContrasts
