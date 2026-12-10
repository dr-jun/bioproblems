import Mathlib

/-!
# BioProblems Statement: Gierer-Meinhardt Morphogenesis Homogeneous Steady State & Turing Core
Problem ID: `stochastic-gierer-meinhardt-2d-uniqueness`
Source: arXiv:2103.05400 (2021)
License: MIT
-/

namespace BioProblems.Statements.GiererMeinhardtHomogeneous

/-- Deterministic Gierer-Meinhardt activator-inhibitor reaction terms:
`f(u, v) = -α u + u² / v + σ` and `g(u, v) = -β v + u²`. -/
noncomputable def reactU (α σ u v : ℝ) : ℝ := -α * u + u ^ 2 / v + σ
def reactV (β u v : ℝ) : ℝ := -β * v + u ^ 2

/-- Positive homogeneous steady state predicate for the Gierer-Meinhardt kinetics. -/
def IsPositiveSteadyState (α β σ u v : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ reactU α σ u v = 0 ∧ reactV β u v = 0

/-- Reaction Jacobian trace and determinant at `(u, v)`:
`f_u = -α + 2 u / v`, `f_v = -u² / v²`, `g_u = 2 u`, `g_v = -β`. -/
noncomputable def jacTrace (α β u v : ℝ) : ℝ := (-α + 2 * u / v) - β
noncomputable def jacDet (α β u v : ℝ) : ℝ :=
  (-α + 2 * u / v) * (-β) - (-(u ^ 2 / v ^ 2)) * (2 * u)

/-- Non-vacuity witness: concrete morphogenesis parameters `α = 1, β = 2, σ = 0` admit
the positive equilibrium `(2, 2)` with negative Jacobian trace and positive determinant. -/
theorem nonvacuous :
    ∃ α β σ u v : ℝ,
      0 < α ∧ 0 < β ∧ 0 ≤ σ ∧ IsPositiveSteadyState α β σ u v ∧
      jacTrace α β u v < 0 ∧ 0 < jacDet α β u v := by
  refine ⟨1, 2, 0, 2, 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold IsPositiveSteadyState reactU reactV; norm_num
  · unfold jacTrace; norm_num
  · unfold jacDet; norm_num

/-- Target H1: For all `α > 0`, `β > 0`, `σ ≥ 0`:
1. There is a unique positive steady state `(u*, v*) = ((β + σ) / α, (β + σ)² / (α² β))`;
2. At `(u*, v*)`, `jacDet α β u* v* = α * β > 0`;
3. When `σ = 0` and `α < β`, the homogeneous equilibrium is diffusion-free stable
   (`jacTrace α β u* v* = α - β < 0` and `jacDet α β u* v* > 0`). -/
def TargetH1 : Prop :=
  ∀ α β σ : ℝ,
    0 < α → 0 < β → 0 ≤ σ →
    let ustar : ℝ := (β + σ) / α
    let vstar : ℝ := (β + σ) ^ 2 / (α ^ 2 * β)
    IsPositiveSteadyState α β σ ustar vstar ∧
    (∀ u v : ℝ, IsPositiveSteadyState α β σ u v → u = ustar ∧ v = vstar) ∧
    jacDet α β ustar vstar = α * β ∧
    (σ = 0 → α < β → jacTrace α β ustar vstar < 0 ∧ 0 < jacDet α β ustar vstar)

end BioProblems.Statements.GiererMeinhardtHomogeneous
