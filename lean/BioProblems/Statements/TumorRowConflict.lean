import Mathlib

namespace BioProblems.Statements.TumorRowConflict

/- Minimum Conflict-Free Row Split, Theorem thm:hard · https://arxiv.org/abs/1506.07675 -/
def Compatible {I : Type} (a b : I → Prop) : Prop :=
  ¬ ∃ x y z, a x ∧ b x ∧ a y ∧ ¬ b y ∧ ¬ a z ∧ b z

theorem nonvacuous : Compatible (fun i : Fin 3 => i=0) (fun i => i=1) := by
  rintro ⟨x, y, z, hx, hx', _⟩
  omega

end BioProblems.Statements.TumorRowConflict
