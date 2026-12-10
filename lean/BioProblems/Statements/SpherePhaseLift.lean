import Mathlib

/-!
# Continuous Phase Lifting for Synchronization Maps on the Two-Sphere

Source: C. De Vita, P. Groisman & R. Huang (2025), *Phase Synchronization in Random Geometric
Graphs on the 2D Sphere*, Proposition 3.1, https://arxiv.org/abs/2504.01151
Seed attribution: Adapted from Left-to-Solve (`arxiv-2504.01151`, Apache-2.0) with added
non-vacuity witness.
-/

namespace BioProblems.Statements.SpherePhaseLift

abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Every continuous circle-valued phase field on the unit 2-sphere admits a global continuous
real-valued phase lift `f(x) = exp(2π i · phase(x))`. -/
def Target : Prop :=
  ∀ f : C(S2, Circle),
    ∃ phase : C(S2, ℝ), ∀ x, f x = Circle.exp (2 * Real.pi * phase x)

/-- Non-vacuity witness: the constant map `f ≡ 1` on `S²` lifts via `phase ≡ 0`. -/
theorem nonvacuous :
    ∃ (f : C(S2, Circle)) (phase : C(S2, ℝ)),
      ∀ x, f x = Circle.exp (2 * Real.pi * phase x) :=
  ⟨ContinuousMap.const S2 1, ContinuousMap.const S2 0, fun _ => by simp⟩

end BioProblems.Statements.SpherePhaseLift
