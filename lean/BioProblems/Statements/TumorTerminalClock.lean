import Mathlib

/- costfunct, DJ_tau, DJ_optim, DJ_optim_espl, ICEQAgg and final_foc_simply.
   https://arxiv.org/src/1906.03460 -/
namespace BioProblems.Statements.TumorTerminalClock
noncomputable section

def timeVI (T t d : ℝ) := ∀ s : ℝ, 0 ≤ s → s ≤ T → 0 ≤ d*(s-t)
theorem nonvacuous : timeVI 1 0 2 ∧ timeVI 1 1 (-2) ∧ timeVI 1 (1/2) 0 := by
  unfold timeVI
  refine ⟨?_,?_,?_⟩ <;> intros <;> linarith

end
end BioProblems.Statements.TumorTerminalClock
