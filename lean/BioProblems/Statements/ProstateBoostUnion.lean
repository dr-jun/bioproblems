import Mathlib

namespace BioProblems.Statements.ProstateBoostUnion

/- PMC5930745 · Generation of contours, IMRT planning, Results Fig. 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC5930745/ -/
def grow {α : Type} (R : α → α → Prop) (s : Set α) : Set α :=
  {x | ∃ y ∈ s, R x y}

theorem nonvacuous : (3 : ℕ) ∈ grow (fun a b => a ≤ b + 4) {1} := ⟨1, rfl, by decide⟩

end BioProblems.Statements.ProstateBoostUnion
