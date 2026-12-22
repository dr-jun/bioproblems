import Mathlib

namespace BioProblems.Statements.DoseGridGrouping

/- PMC12706421 · Fig. 2, meaningful partitions, Eqs. (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12706421/ -/
def Down (s : Set (ℕ × ℕ)) : Prop := ∀ x ∈ s, ∀ y, y ≤ x → y ∈ s
noncomputable def score (u v z : ℝ) := u-(u+v)*z

theorem nonvacuous : Down {(0,0)} ∧ score 1 1 (1/2) = 0 := by
  refine ⟨?_, by norm_num [score]⟩
  intro x hx y hy
  rw [Set.mem_singleton_iff.mp hx] at hy
  exact Set.mem_singleton_iff.mpr (le_bot_iff.mp hy)

end BioProblems.Statements.DoseGridGrouping
