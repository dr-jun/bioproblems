import Mathlib

namespace BioProblems.Statements.ChromatinContactTilt

noncomputable section

/-! Chu & Wang, PMC7578896, (1)–(2). Single-coordinate maximum-entropy
subproblem in thermal units. Hold all other multipliers fixed. A step
contact splits the reference weights into masses A (absent), B (present).
The tilted weights are A and B exp(-u). This is an equilibrium surrogate. -/
open Real

def contact (A B u : ℝ) : ℝ := B * exp (-u) / (A + B * exp (-u))

def fit (A B f : ℝ) : ℝ := -log (A * f / (B * (1-f)))

def TargetInverse : Prop :=
  ∀ A B f : ℝ, 0 < A → 0 < B → 0 < f → f < 1 →
    ∀ u : ℝ, contact A B u = f ↔ u = fit A B f

theorem nonvacuous : contact 3 2 0 = 2/5 ∧ fit 3 2 (2/5) = 0 := by
  norm_num [contact, fit]

end

end BioProblems.Statements.ChromatinContactTilt
