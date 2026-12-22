import Mathlib

namespace BioProblems.Statements.CancerOrderEntropy

/- PMC6612861 · §§2.1–2.4, Eqs. (1)–(12), Fig. 1b · https://pmc.ncbi.nlm.nih.gov/articles/PMC6612861/ -/
def respects {α : Type} (r : α → α → Prop) (pos : α → ℕ) : Prop :=
  ∀ i j, r i j → pos i ≤ pos j

noncomputable def entropy {ι : Type} (I : Finset ι) (p : ι → ℝ) :=
  ∑ i ∈ I, -(p i * Real.log (p i))

theorem nonvacuous : respects (fun x y : ℕ => x=y) id := by
  intro i j e
  simp [e]

end BioProblems.Statements.CancerOrderEntropy
