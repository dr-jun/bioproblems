import Mathlib

namespace BioProblems.Statements.VesselSpringOnset

/- arXiv 1809.09217, Stroh system through stop_cond, lines 383–454
   https://arxiv.org/src/1809.09217 -/

abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def boundary (A C : Block) (h : ℝ) : Block := C + h • A

theorem nonvacuous : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (boundary 1 (-1) 1).mulVec v = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff]
  simp [boundary]

end BioProblems.Statements.VesselSpringOnset
