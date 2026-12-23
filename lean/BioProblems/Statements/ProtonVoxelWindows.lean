import Mathlib

namespace BioProblems.Statements.ProtonVoxelWindows

/- PMC11515894 · Section 2.2 dose rate definitions and Figures 5–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11515894/ -/
noncomputable def incrementD (D : ℕ → ℝ) (i k : ℕ) := D (i+k)-D i

theorem nonvacuous : ∃ D : ℕ → ℝ, Monotone D ∧ ∀ i k, incrementD D i k = k := by
  refine ⟨fun i => i,fun i j h => Nat.cast_le.mpr h,fun i k => ?_⟩
  simp [incrementD]

end BioProblems.Statements.ProtonVoxelWindows
