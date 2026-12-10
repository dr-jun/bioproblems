import BioProblems.Statements.MichaelisMentenAbelODE
import Mathlib

namespace BioProblems.Proofs.MichaelisMentenAbelODE

theorem solution_main : BioProblems.Statements.MichaelisMentenAbelODE.Target := by
  intro a b c d l r x _ hn
  refine ⟨fun h y hy => ((h y hy).inv (hn y hy)).congr_deriv ?_, fun h y hy =>
    (((h y hy).inv (inv_ne_zero (hn y hy))).congr_of_eventuallyEq
      (.of_forall fun t => (inv_inv (x t)).symm)).congr_deriv ?_⟩
  · have := hn y hy; field_simp; ring
  · have := hn y hy; field_simp; ring

end BioProblems.Proofs.MichaelisMentenAbelODE
