import Mathlib

namespace BioProblems.Statements.EpithelialAttractors

/- PMC7041120, Eq. (2), Figs. 2–7, parameter graphs and EMT model · https://pmc.ncbi.nlm.nih.gov/articles/PMC7041120/ -/
def edge {ι : Type} (F : (ι → ℕ) → ι → ℕ) (x y : ι → ℕ) : Prop :=
  ∃ i, (∀ j, j ≠ i → y j=x j) ∧
    ((x i < F x i ∧ y i=x i+1) ∨ (F x i < x i ∧ y i+1=x i))
theorem nonvacuous : edge (fun (_ : Unit → ℕ) (_ : Unit) => 1) (fun _ => 0) (fun _ => 1) := by
  exact ⟨(), by intro j h; exact (h (Subsingleton.elim _ _)).elim, Or.inl ⟨by decide,rfl⟩⟩

end BioProblems.Statements.EpithelialAttractors
