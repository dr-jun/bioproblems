import Mathlib

/-!
# Cell-Based Phase Reduction for Planar Cell Polarity Alignment in Hair Follicles & Epithelia

Source: Sugimura K, Kori H (2017), *A reduced cell-based phase model for tissue polarity
alignment through global anisotropic cues*, Scientific Reports 7:17466 (`PMC5727141`,
`PMID:29234044`, DOI `10.1038/s41598-017-17611-8`).

We formalize the core mathematical structure of Sugimura & Kori's planar cell polarity (PCP)
phase-reduction framework for aligned mammalian skin hair follicles and epithelial sheets
(Eqs. 4, 14, 23–28, 31–37):

1. **Exact Ginzburg–Landau Polarity Solution, Biorthogonal Adjoint & Coupling Dominance**
   (`TargetGLEWaveSolutionAndPhaseReductionCoefficients`):
   For `0 < D₀ < 1`, the polarized steady-state profile
   `X^S(θ) = (U^S(θ), V^S(θ)) = √(1 - D₀) (cos θ, sin θ)` (Eq. 24) solves the reaction–diffusion
   steady-state PDE `F(X^S) + D₀ ∂²X^S/∂θ² = 0` (Eqs. 4, 23) identically. Its translational zero
   eigenfunction `Y₀ = (-dU^S/dθ, -dV^S/dθ)` (Eq. 25) and adjoint zero eigenfunction
   `Z₀ = (1 / (2π √(1 - D₀))) (sin θ, -cos θ)` (Eq. 26) satisfy exact pointwise biorthogonality
   `Z₀(θ) · Y₀(θ) = 1 / (2π)` (yielding `⟨Z₀, Y₀⟩ = 1`, Eq. 14). The reduced coupling coefficients
   `a(d) = b(d) = sin(d) / (4π)` and `c(d) = d / (4π)` (Eq. 28) satisfy strict anisotropic
   dominance `0 < a(d) = b(d) < c(d)` for every contact angle `d ∈ (0, π)`, guaranteeing the
   in-phase stability conditions `ε(a + b) > 0` and `ε(b + c) > 0` for all `ε > 0`.
2. **Exact Two-Cell `(ξ, ζ)` Reduction, Stability Criterion, Neutral Shear Mode & Global Lyapunov
   Potential** (`TargetTwoCellReductionStabilityAndLyapunov`):
   For two horizontally aligned cells (`η₁₂ = 0, η₂₁ = π`, Eq. 27), the sum/difference variables
   `ξ = φ₁ + φ₂`, `ζ = φ₁ - φ₂` satisfy the exact decoupled trigonometric identities
   `φ̇₁ + φ̇₂ = -2ε (b cos ζ + c) sin ξ` and `φ̇₁ - φ̇₂ = -2ε (a + b cos ξ) sin ζ` (Eqs. 31–32).
   Linearizing around the in-phase steady states `(φ*, φ*)` (`φ* ∈ {0, π, ±π/2}`, Eqs. 33–35)
   proves that `(0, 0)` and `(π, π)` have eigenvalues `-2ε(b + c)` and `-2ε(a + b)` (stable iff
   `ε(b + c) > 0 ∧ ε(a + b) > 0`), whereas `(±π/2, ±π/2)` has unstable mode `+2ε(b + c) > 0` and
   exact shear eigenvalue `-2ε(a - b)`, which vanishes identically (`= 0`) whenever `a = b` (Eqs.
   28, 30). Moreover, the phase system is an exact gradient flow `φ̇ᵢ = -∂V₂/∂φᵢ` with global
   Lyapunov potential `V₂(φ₁, φ₂) = -ε [a cos(φ₂ - φ₁) + c cos(φ₁ + φ₂) + (b/2)(cos(2φ₁) + cos(2φ₂))]`,
   satisfying `dV₂/dt = -(φ̇₁² + φ̇₂²) ≤ 0` along all trajectories (ruling out limit cycles).
3. **Bulk Regular-Lattice Cancellation vs. Boundary-Parallel Polarity Alignment**
   (`TargetBulkLatticeCancellationAndBoundaryAlignment`):
   In the near-in-phase effective cue `Rᵢ e^{i 2 η̄ᵢ} = ∑_{j ∈ A(i)} (b + c) e^{i 2 ηᵢⱼ}`
   (Eqs. 36–37), both regular square bulk cells (`n = 4`, `η_k = k π / 2`) and regular hexagonal
   bulk epithelial cells (`n = 6`, `η_k = k π / 3`) experience exact cancellation
   `∑ cos(2 η_k) = 0` and `∑ sin(2 η_k) = 0` (`Rᵢ = 0`). By contrast, on a flat horizontal
   tissue boundary, both square-lattice boundary cells (`η ∈ {0, π/2, π}`) and hexagonal-lattice
   boundary cells (`η ∈ {0, π/3, 2π/3, π}`) yield exact nonvanishing net vector
   `(∑ cos(2 η_k), ∑ sin(2 η_k)) = (1, 0)`, aligning `Rᵢ = b + c > 0` with preferred polarity
   `η̄ᵢ = 0` strictly parallel to the tissue boundary.
-/

namespace BioProblems.Statements.TissuePolarityPhaseReduction

/-- Ginzburg–Landau standing-wave polarity components `(U^S, V^S)` (Eq. 24). -/
noncomputable def uWave (D0 θ : ℝ) : ℝ := Real.sqrt (1 - D0) * Real.cos θ
noncomputable def vWave (D0 θ : ℝ) : ℝ := Real.sqrt (1 - D0) * Real.sin θ

/-- Zero eigenfunction `Y₀ = (-dU^S/dθ, -dV^S/dθ)` (Eq. 25). -/
noncomputable def y0U (D0 θ : ℝ) : ℝ := Real.sqrt (1 - D0) * Real.sin θ
noncomputable def y0V (D0 θ : ℝ) : ℝ := -(Real.sqrt (1 - D0) * Real.cos θ)

/-- Adjoint zero eigenfunction `Z₀` (Eq. 26). -/
noncomputable def z0U (D0 θ : ℝ) : ℝ := Real.sin θ / (2 * Real.pi * Real.sqrt (1 - D0))
noncomputable def z0V (D0 θ : ℝ) : ℝ := -(Real.cos θ / (2 * Real.pi * Real.sqrt (1 - D0)))

/-- Reduced GLE phase-coupling coefficients `a(d) = b(d) = sin d / (4π)` and `c(d) = d / (4π)`
(Eq. 28). -/
noncomputable def coeffAB (d : ℝ) : ℝ := Real.sin d / (4 * Real.pi)
noncomputable def coeffC (d : ℝ) : ℝ := d / (4 * Real.pi)

/-- Two-cell horizontal phase ODE right-hand sides from Eq. (27) with `η₁₂ = 0, η₂₁ = π`. -/
noncomputable def phi1Dot (ε a b c φ1 φ2 : ℝ) : ℝ :=
  ε * (a * Real.sin (φ2 - φ1) - b * Real.sin (2 * φ1) - c * Real.sin (φ1 + φ2))

noncomputable def phi2Dot (ε a b c φ1 φ2 : ℝ) : ℝ :=
  ε * (a * Real.sin (φ1 - φ2) - b * Real.sin (2 * φ2) - c * Real.sin (φ1 + φ2))

/-- Reduced `(ξ, ζ)` dynamics of Eqs. (31)–(32) for `ξ = φ₁ + φ₂`, `ζ = φ₁ - φ₂`. -/
noncomputable def xiDot (ε b c ξ ζ : ℝ) : ℝ :=
  -2 * ε * (b * Real.cos ζ + c) * Real.sin ξ

noncomputable def zetaDot (ε a b ξ ζ : ℝ) : ℝ :=
  -2 * ε * (a + b * Real.cos ξ) * Real.sin ζ

/-- Global Lyapunov / gradient-flow potential `V₂(φ₁, φ₂)` for the two-cell phase model. -/
noncomputable def lyapunovV2 (ε a b c φ1 φ2 : ℝ) : ℝ :=
  -ε * (a * Real.cos (φ2 - φ1) + c * Real.cos (φ1 + φ2) +
    (b / 2) * (Real.cos (2 * φ1) + Real.cos (2 * φ2)))

/-- Target 1: Exact GLE steady-state wave solution, biorthogonal zero eigenfunctions, and
anisotropic coupling dominance `0 < a(d) = b(d) < c(d)` for `d ∈ (0, π)`. -/
def TargetGLEWaveSolutionAndPhaseReductionCoefficients : Prop :=
  (∀ (D0 θ : ℝ), 0 < D0 → D0 < 1 →
    HasDerivAt (uWave D0) (-(y0U D0 θ)) θ ∧
    HasDerivAt (vWave D0) (-(y0V D0 θ)) θ ∧
    HasDerivAt (fun t => -(y0U D0 t)) (-(uWave D0 θ)) θ ∧
    HasDerivAt (fun t => -(y0V D0 t)) (-(vWave D0 θ)) θ ∧
    uWave D0 θ - ((uWave D0 θ) ^ 2 + (vWave D0 θ) ^ 2) * uWave D0 θ + D0 * (-(uWave D0 θ)) = 0 ∧
    vWave D0 θ - ((uWave D0 θ) ^ 2 + (vWave D0 θ) ^ 2) * vWave D0 θ + D0 * (-(vWave D0 θ)) = 0 ∧
    z0U D0 θ * y0U D0 θ + z0V D0 θ * y0V D0 θ = 1 / (2 * Real.pi)) ∧
  (∀ (d ε : ℝ), 0 < d → d < Real.pi → 0 < ε →
    0 < coeffAB d ∧ coeffAB d < coeffC d ∧
    0 < ε * (coeffAB d + coeffAB d) ∧ 0 < ε * (coeffAB d + coeffC d))

/-- Target 2: Exact two-cell `(ξ, ζ)` reduction (Eqs. 31–32), stability criteria at `φ* ∈ {0, π}`
and instability / neutral shear mode at `φ* = ±π/2` (Eqs. 33–35), and exact gradient-flow
Lyapunov potential `V₂`. -/
def TargetTwoCellReductionStabilityAndLyapunov : Prop :=
  (∀ (ε a b c φ1 φ2 : ℝ),
    phi1Dot ε a b c φ1 φ2 + phi2Dot ε a b c φ1 φ2 = xiDot ε b c (φ1 + φ2) (φ1 - φ2) ∧
    phi1Dot ε a b c φ1 φ2 - phi2Dot ε a b c φ1 φ2 = zetaDot ε a b (φ1 + φ2) (φ1 - φ2)) ∧
  (∀ (ε a b c φs : ℝ),
    HasDerivAt (fun ξ => xiDot ε b c ξ 0) (-2 * ε * (b + c) * Real.cos (2 * φs)) (2 * φs) ∧
    HasDerivAt (fun ζ => zetaDot ε a b (2 * φs) ζ) (-2 * ε * (a + b * Real.cos (2 * φs))) 0) ∧
  (∀ (ε a b c : ℝ),
    (phi1Dot ε a b c 0 0 = 0 ∧ phi2Dot ε a b c 0 0 = 0 ∧
     phi1Dot ε a b c Real.pi Real.pi = 0 ∧ phi2Dot ε a b c Real.pi Real.pi = 0 ∧
     phi1Dot ε a b c (Real.pi / 2) (Real.pi / 2) = 0 ∧
     phi2Dot ε a b c (Real.pi / 2) (Real.pi / 2) = 0) ∧
    ((-2 * ε * (b + c) * Real.cos (2 * (0 : ℝ)) < 0 ∧
      -2 * ε * (a + b * Real.cos (2 * (0 : ℝ))) < 0) ↔
      (0 < ε * (b + c) ∧ 0 < ε * (a + b))) ∧
    (-2 * ε * (b + c) * Real.cos (2 * (Real.pi / 2)) = 2 * ε * (b + c)) ∧
    (-2 * ε * (a + b * Real.cos (2 * (Real.pi / 2))) = -2 * ε * (a - b))) ∧
  (∀ (ε a b c φ1 φ2 : ℝ),
    HasDerivAt (fun x => lyapunovV2 ε a b c x φ2) (-(phi1Dot ε a b c φ1 φ2)) φ1 ∧
    HasDerivAt (fun y => lyapunovV2 ε a b c φ1 y) (-(phi2Dot ε a b c φ1 φ2)) φ2)

/-- Target 3: Exact bulk cancellation (`Rᵢ = 0`) for regular square (`n = 4`) and regular
hexagonal (`n = 6`) epithelial lattices vs. exact boundary-parallel net vector `(1, 0)`
(`Rᵢ = b + c`, `η̄ᵢ = 0`) on flat horizontal boundaries (Eqs. 36–37). -/
def TargetBulkLatticeCancellationAndBoundaryAlignment : Prop :=
  ((∑ k ∈ Finset.range 4, Real.cos (2 * ((k : ℝ) * Real.pi / 2)) = 0) ∧
   (∑ k ∈ Finset.range 4, Real.sin (2 * ((k : ℝ) * Real.pi / 2)) = 0)) ∧
  ((∑ k ∈ Finset.range 6, Real.cos (2 * ((k : ℝ) * Real.pi / 3)) = 0) ∧
   (∑ k ∈ Finset.range 6, Real.sin (2 * ((k : ℝ) * Real.pi / 3)) = 0)) ∧
  ((Real.cos (2 * (0 : ℝ)) + Real.cos (2 * (Real.pi / 2)) + Real.cos (2 * Real.pi) = 1) ∧
   (Real.sin (2 * (0 : ℝ)) + Real.sin (2 * (Real.pi / 2)) + Real.sin (2 * Real.pi) = 0)) ∧
  ((Real.cos (2 * (0 : ℝ)) + Real.cos (2 * (Real.pi / 3)) +
    Real.cos (2 * (2 * Real.pi / 3)) + Real.cos (2 * Real.pi) = 1) ∧
   (Real.sin (2 * (0 : ℝ)) + Real.sin (2 * (Real.pi / 3)) +
    Real.sin (2 * (2 * Real.pi / 3)) + Real.sin (2 * Real.pi) = 0))

/-- Non-vacuity witness with Sugimura & Kori's GLE diffusion `D₀ = 1/2`, hexagonal contact angle
`d = π / 3`, and coupling strength `ε = 1`. -/
theorem nonvacuous :
    let D0 : ℝ := 1 / 2
    let d : ℝ := Real.pi / 3
    let ε : ℝ := 1
    0 < D0 ∧ D0 < 1 ∧ 0 < d ∧ d < Real.pi ∧ 0 < ε ∧
    coeffAB d = Real.sqrt 3 / (8 * Real.pi) ∧
    coeffC d = 1 / 12 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpine : Real.pi ≠ 0 := ne_of_gt hpi
  refine ⟨by norm_num, by norm_num, by positivity, by linarith, by norm_num, ?_, ?_⟩
  · unfold coeffAB
    rw [Real.sin_pi_div_three]
    ring
  · unfold coeffC
    field_simp [hpine]
    norm_num

end BioProblems.Statements.TissuePolarityPhaseReduction
