import Mathlib

namespace BioProblems.Statements.LiverMotifContrast

/- PMC3985636, Methods, MARA linear model and differential motif activity, Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3985636/ -/
def invariantAll {m n : Type} [Fintype m] (M : n → m → ℝ) (g : m → ℝ) : Prop :=
  ∀ a b : m → ℝ, (∀ i, ∑ j, M i j*a j = ∑ j, M i j*b j) →
    ∑ j, g j*a j = ∑ j, g j*b j
theorem nonvacuous : invariantAll (fun (_ : Unit) (_ : Unit) => (1:ℝ)) (fun _ => 1) := by
  intro a b h
  exact h ()

end BioProblems.Statements.LiverMotifContrast
