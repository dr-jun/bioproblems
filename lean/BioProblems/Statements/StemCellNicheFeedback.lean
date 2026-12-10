import Mathlib

/-!
# BioProblems Statement: Stem-Cell Niche Integral Feedback Setpoint & Exact Adaptation
Problem ID: `stem-cell-niche-integral-feedback`
Source: Becker, Günther, Li, Jolly & Höfer (2019), DOI: 10.1016/j.jtbi.2018.12.029
License: MIT
-/

namespace BioProblems.Statements.StemCellNicheFeedback

/-- Positive kinetic parameters for stem-cell division rate `λ`, niche signal production `α`,
stem-cell consumption `β`, and basal decay `γ`, with niche saturation `α > γ * N*`. -/
def ValidParams (lam α β γ Nstar : ℝ) : Prop :=
  0 < lam ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < Nstar ∧ γ * Nstar < α

/-- Steady-state equation for the stem-niche ODE:
`dS/dt = (2 p(N) - 1) λ S = 0`, `dN/dt = α - β S N - γ N = 0`. -/
def IsPositiveEquilibrium (p : ℝ → ℝ) (lam α β γ S N : ℝ) : Prop :=
  0 < S ∧ 0 < N ∧ (2 * p N - 1) * lam * S = 0 ∧ α - β * S * N - γ * N = 0

/-- Non-vacuity witness: explicit linear-crossing self-renewal curve and parameter tuple
admitting a positive homeostatic equilibrium. -/
theorem nonvacuous :
    ∃ (p : ℝ → ℝ) (lam α β γ Nstar S : ℝ),
      ValidParams lam α β γ Nstar ∧
      StrictMono p ∧ p Nstar = (1 : ℝ) / 2 ∧
      IsPositiveEquilibrium p lam α β γ S Nstar := by
  refine ⟨fun x => x / 2, 1, 2, 1, 1, 1, 1, ?_, ?_, ?_, ?_⟩
  · unfold ValidParams; norm_num
  · intro a b hab; linarith
  · norm_num
  · unfold IsPositiveEquilibrium; norm_num

/-- Target H1: For any strictly monotone self-renewal probability crossing `1/2` at `N*`,
there exists a unique positive homeostatic equilibrium `(S*, N*)`, and both `S*` and `N*`
are completely invariant (exact adaptation) under arbitrary perturbations of the stem-cell
division rate `λ > 0`. -/
def TargetH1 : Prop :=
  ∀ (p : ℝ → ℝ) (lam₁ lam₂ α β γ Nstar : ℝ),
    ValidParams lam₁ α β γ Nstar →
    ValidParams lam₂ α β γ Nstar →
    StrictMono p →
    p Nstar = (1 : ℝ) / 2 →
    ∃! Sstar : ℝ,
      IsPositiveEquilibrium p lam₁ α β γ Sstar Nstar ∧
      IsPositiveEquilibrium p lam₂ α β γ Sstar Nstar ∧
      ∀ S N : ℝ, IsPositiveEquilibrium p lam₁ α β γ S N → S = Sstar ∧ N = Nstar

end BioProblems.Statements.StemCellNicheFeedback
