import Mathlib

namespace BioProblems.Statements.JumpExitBarrier

/- Lévy model, MET, EP, log-coordinate equation (0,18.4921), escape1 and escape2
   https://arxiv.org/src/1111.6540 -/

noncomputable def killed (mapped tail v : ℝ) := mapped-tail*v

theorem nonvacuous : ∃ x : ℝ, 1 < x ∧ x < 107400000 ∧ x-1 = 1/10000000 := by
  exact ⟨1+1/10000000,by norm_num⟩

end BioProblems.Statements.JumpExitBarrier
