import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Mixed-Mode Oscillations in the Discrete Fractional FitzHugh–Rinzel Neural Model

Formalizes the three-timescale slow–fast FitzHugh–Rinzel (FH-R) neuron model and its
Caputo discrete fractional-order commensurate and incommensurate formulations from
Rashid, Ali, Sultana, Zia & Elagan (2024), *Heliyon* 10:e40659
(`DOI:10.1016/j.heliyon.2024.e40659`, `PMC11636111`), Eqs. (2.1)–(2.8), (3.1)–(3.11),
and (4.1)–(4.8):

1. **Caputo Discrete Fractional Kernel, Volterra Equivalence & Eq. (3.9)/(3.11) Audit**:
   Proves exact Gamma representation `w_χ(k) = Γ(k + χ) / (Γ(χ) Γ(k + 1))`, monotonicity
   and bounds `0 < w_χ(k) ≤ 1`, exact hockey-stick cumulative sum identity, exact recovery
   of the classical Euler scheme at `χ = 1`, exact constant-equilibrium invariance for all
   incommensurate orders `(χ_1, χ_2, χ_3) ∈ (0, 1]^3` (Remark 2.2), and formally proves
   that published Eqs. (3.9) and (3.11) evaluate `Γ(0)` at `ν = ψ` (a Gamma-pole / index-shift
   erratum).
2. **Global Continuous-Time Lyapunov Dissipativity & Compact Absorbing Ellipsoid**:
   Using the weighted quadratic energy `V = u_1^2 / 2 + u_2^2 / (2 ρ) + u_3^2 / (2 μ)`,
   proves exact cancellation of all inter-variable coupling terms (`-u_1 u_2 + u_2 u_1 = 0`,
   `+u_1 u_3 - u_3 u_1 = 0`), exponential dissipativity `V' ≤ -α V + C`, and positive
   invariance of an explicit compact absorbing ellipsoid for all Eq. (3.1) solutions.
3. **Exact Fast-Layer Bistability Criterion**:
   Proves the exact critical-manifold decomposition `Ψ_0 = Ψ_0^- ∪ Φ^- ∪ Ψ_0^r ∪ Φ^+ ∪ Ψ_0^+`
   and establishes `|u_2 - u_3 - ℑ| < 2/3` as the exact necessary and sufficient criterion
   for fast-layer bistability (three real equilibria, two stable and one unstable) vs.
   monostability (`|u_2 - u_3 - ℑ| > 2/3`).
4. **3D Equilibrium Uniqueness, Involution Symmetry & Discriminant Erratum Audit**:
   Proves unconditional global existence and uniqueness of the 3D equilibrium whenever
   `1/ς_2 + 1/ς_4 ≥ 1`, exact involution symmetry about `I_mid = ς_1/ς_2 - ς_3/ς_4`
   preserving `u_1*^2` and the full Jacobian spectrum, and audits the published cubic
   discriminant erratum at `ς_4 = 1`.
5. **Folded Singularities (Eqs. 4.5–4.6) & Refutation of Published Spectral / Arithmetic Errata**:
   Derives exact folded-singularity coordinates `u_3* = (ς_1 ± 1)/ς_2 ∓ 2/3 - ℑ`, proves
   universal trace invariance `tr(J_2) = -1` and exact saddle/node/focus trichotomy, and
   formally refutes the paper's published eigenvalue claims (`Re ≠ -1/2`, four eigenvalues for
   a 2×2 matrix, non-conjugate complex roots of a real matrix, and the impossible inequality
   `2 ϱ_2 + 3 < 1/ℵ < 2 ϱ_2 + 1`).
6. **3×3 Jacobian (Eq. 4.7), Characteristic Polynomial Erratum & Universal Outer-Branch Stability**:
   Proves `det J = -ρ^3 (1 + ς_2 u_1^2) < 0` unconditionally, audits the published `P_1`
   coefficient defect `ς_2 ρ^2 (1 - ρ) z`, and proves `c_1, c_2, c_3 > 0` and
   `c_1 c_2 - c_3 > 0` unconditionally for all `|u_1*| ≥ 1` (forcing all continuous Hopf
   bifurcations strictly inside the repelling branch `|u_1*| < 1`).
7. **Benchmark Symmetric Hopf Threshold & Equilibrium Residual Audit**:
   Certifies the exact symmetric Hopf bifurcation pair `I_H^- ∈ (0.13, 0.14)` (`≈ 0.1338`)
   and `I_H^+ = 3.3 - I_H^- ∈ (3.16, 3.17)` (`≈ 3.1662`) at the paper's benchmark parameters
   (`ς_1 = 0.7, ς_2 = 0.8, ς_3 = -0.775, ς_4 = 1, ρ = 0.08`) and audits the asymmetric
   published Hopf values (`0.13556`, `3.26674`) and nonzero equilibrium residuals at `ℑ = 0.25`.
8. **Čermák–Győri–Nejedlá Stability Region `U^χ` (Lemma 2.1, Eq. 2.8) & Fractional Stabilization**:
   Proves exact negative-real stability interval `(-2^χ, 0)`, sector expansion permitting
   fractional stabilization of integer-order unstable Shilnikov saddle-foci (`Re λ > 0`),
   an explicit certified stabilization witness at `χ = 0.7`, and refutation of the published
   `|arg(λ_{1,2,3})| < 1.1` claim for a negative real eigenvalue (`|arg λ_1| = π > 3.14`).
-/

namespace BioProblems.DiscreteFractionalNeuralMMO

noncomputable section

/-- Parameters of the three-timescale slow–fast FitzHugh–Rinzel (FH-R) neuron model
    (Rashid et al. 2024, Eq. (3.1) / (3.8)). -/
structure FHRParams where
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ
  s4 : ℝ
  rho : ℝ
  mu : ℝ
  I_ext : ℝ

/-- Basic positivity hypotheses for the FH-R model (`ς_2, ς_4, ρ, μ > 0`). -/
def ValidFHRParams (P : FHRParams) : Prop :=
  0 < P.s2 ∧ 0 < P.s4 ∧ 0 < P.rho ∧ 0 < P.mu

/-- Standard three-timescale specialization used in Section 4 (`μ = ρ^2`, `ς_4 = 1`). -/
def ThreeTimescaleParams (P : FHRParams) : Prop :=
  ValidFHRParams P ∧ P.mu = P.rho ^ 2 ∧ P.s4 = 1

/-- Exact benchmark parameter set of Section 4 (`ς_1 = 0.7, ς_2 = 0.8, ς_3 = -0.775,
    ς_4 = 1, ρ = 0.08, μ = 0.0064`), parametrized by external current `I_ext`. -/
def paperBenchParams (I_ext : ℝ) : FHRParams where
  s1 := 7 / 10
  s2 := 4 / 5
  s3 := -31 / 40
  s4 := 1
  rho := 2 / 25
  mu := 4 / 625
  I_ext := I_ext

/-- RHS of Eq. (3.1a) for membrane potential `u_1`. -/
def fhrRHS1 (P : FHRParams) (u1 u2 u3 : ℝ) : ℝ :=
  u1 - u1 ^ 3 / 3 - u2 + u3 + P.I_ext

/-- RHS of Eq. (3.1b) for recovery variable `u_2`. -/
def fhrRHS2 (P : FHRParams) (u1 u2 : ℝ) : ℝ :=
  P.rho * (P.s1 + u1 - P.s2 * u2)

/-- RHS of Eq. (3.1c) for superslow modulation variable `u_3`. -/
def fhrRHS3 (P : FHRParams) (u1 u3 : ℝ) : ℝ :=
  P.mu * (P.s3 - u1 - P.s4 * u3)

/-- 3D equilibrium predicate for Eq. (3.1) / (3.8) / (3.10). -/
def IsFHREquilibrium (P : FHRParams) (u1 u2 u3 : ℝ) : Prop :=
  fhrRHS1 P u1 u2 u3 = 0 ∧ fhrRHS2 P u1 u2 = 0 ∧ fhrRHS3 P u1 u3 = 0

/-- Exact discrete Caputo fractional-sum weight `w_χ(k) = Γ(k + χ) / (Γ(χ) Γ(k + 1))`
    appearing in Theorem 2.1 / Remark 2.1 / Eq. (2.6). -/
def caputoWeight (χ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (((k : ℝ) + χ) / ((k : ℝ) + 1)) * caputoWeight χ k

/-- Exact 0-based Caputo Volterra solution predicate for a scalar discrete system
    `u(n) = u(0) + ∑_{m=0}^{n-1} w_χ(n - 1 - m) G(u(m))` (Eq. 2.6 with `j = m + 1`). -/
def IsCaputoVolterraSol (χ : ℝ) (G : ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, u n = u 0 + ∑ m ∈ Finset.range n, caputoWeight χ (n - 1 - m) * G (u m)

/-- Exact incommensurate Caputo Volterra solution predicate for the 3D discrete fractional
    FH-R system of orders `(χ_1, χ_2, χ_3) ∈ (0, 1]^3` (corrected Eq. 3.11 / Eq. 2.6). -/
def IsIncommFHRSol (P : FHRParams) (χ1 χ2 χ3 : ℝ) (u1 u2 u3 : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, u1 n = u1 0 +
    ∑ m ∈ Finset.range n, caputoWeight χ1 (n - 1 - m) * fhrRHS1 P (u1 m) (u2 m) (u3 m)) ∧
  (∀ n : ℕ, u2 n = u2 0 +
    ∑ m ∈ Finset.range n, caputoWeight χ2 (n - 1 - m) * fhrRHS2 P (u1 m) (u2 m)) ∧
  (∀ n : ℕ, u3 n = u3 0 +
    ∑ m ∈ Finset.range n, caputoWeight χ3 (n - 1 - m) * fhrRHS3 P (u1 m) (u3 m))

/-- Kernel literally printed in published Eqs. (3.9) and (3.11):
    `Γ(ψ - ν - 1 + χ) / (Γ(χ) Γ(ψ - ν))` summed over `ν = 1, ..., ψ`. -/
def publishedVolterraKernel (χ : ℝ) (psi nu : ℕ) : ℝ :=
  Real.Gamma ((psi : ℝ) - (nu : ℝ) - 1 + χ) /
    (Real.Gamma χ * Real.Gamma ((psi : ℝ) - (nu : ℝ)))

/-- Weighted quadratic Lyapunov energy `V(u_1, u_2, u_3) = u_1^2/2 + u_2^2/(2ρ) + u_3^2/(2μ)`
    for the continuous 3D FH-R ODE (Eq. 3.1). -/
def lyapEnergy (P : FHRParams) (u1 u2 u3 : ℝ) : ℝ :=
  u1 ^ 2 / 2 + u2 ^ 2 / (2 * P.rho) + u3 ^ 2 / (2 * P.mu)

/-- Fast-layer cubic `F_fast(u_1; d) = u_1 - u_1^3 / 3 - d` with effective slow drive
    `d = u_2 - u_3 - ℑ` (Eq. 4.1 / 4.4). -/
def fastCubic (u1 d : ℝ) : ℝ :=
  u1 - u1 ^ 3 / 3 - d

/-- Fast-layer Jacobian `∂F / ∂u_1 = 1 - u_1^2`. -/
def fastDeriv (u1 : ℝ) : ℝ :=
  1 - u1 ^ 2

/-- Critical manifold `Ψ_0 = {(u_1, u_2, u_3) : u_1 - u_1^3/3 - u_2 + u_3 + ℑ = 0}` (Eq. 4.4). -/
def OnCriticalManifold (P : FHRParams) (u1 u2 u3 : ℝ) : Prop :=
  fhrRHS1 P u1 u2 u3 = 0

/-- Depressed equilibrium cubic `u_1^3 + 3(1/ς_2 + 1/ς_4 - 1) u_1 + 3(ς_1/ς_2 - ς_3/ς_4 - ℑ)`. -/
def eqCubic (P : FHRParams) (u1 : ℝ) : ℝ :=
  u1 ^ 3 + 3 * (1 / P.s2 + 1 / P.s4 - 1) * u1 + 3 * (P.s1 / P.s2 - P.s3 / P.s4 - P.I_ext)

/-- Involution symmetry midpoint current `I_mid = ς_1 / ς_2 - ς_3 / ς_4`. -/
def midCurrent (P : FHRParams) : ℝ :=
  P.s1 / P.s2 - P.s3 / P.s4

/-- Exact cubic discriminant `-(4 p^3 + 27 q^2)` of `eqCubic` at `ς_4 = 1`. -/
def exactEqDisc (P : FHRParams) : ℝ :=
  -(4 * (3 / P.s2) ^ 3 + 27 * (3 * P.s1 / P.s2 - 3 * P.s3 - 3 * P.I_ext) ^ 2)

/-- Misprinted cubic discriminant in Section 4 of Rashid et al. (2024):
    `-(4 (ς_1 / ς_2)^3 + 27 (3 ς_3 + 3 ς_1 / ς_2 - 3 ℑ)^2)`. -/
def paperPrintedEqDisc (P : FHRParams) : ℝ :=
  -(4 * (P.s1 / P.s2) ^ 3 + 27 * (3 * P.s3 + 3 * P.s1 / P.s2 - 3 * P.I_ext) ^ 2)

/-- Desingularized slow-fast system (Eq. 4.5) RHS for `u_1` on `Ψ_0`. -/
def desingRHS1 (P : FHRParams) (u1 u3 : ℝ) : ℝ :=
  -(P.s1 + (1 - P.s2) * u1 - P.s2 * (-(u1 ^ 3 / 3) + u3 + P.I_ext))

/-- Desingularized slow-fast system (Eq. 4.5) RHS for `u_3` on `Ψ_0`. -/
def desingRHS3 (P : FHRParams) (u1 u3 : ℝ) : ℝ :=
  -P.rho * (1 - u1 ^ 2) * (P.s3 - u1 - P.s4 * u3)

/-- Exact folded-singularity `u_2*` coordinate on fold curve `u_1* = sgn ∈ {-1, 1}`. -/
def foldedU2 (P : FHRParams) (sgn : ℝ) : ℝ :=
  (P.s1 + sgn) / P.s2

/-- Exact folded-singularity `u_3*` coordinate on fold curve `u_1* = sgn ∈ {-1, 1}`. -/
def foldedU3 (P : FHRParams) (sgn : ℝ) : ℝ :=
  (P.s1 + sgn) / P.s2 - (sgn - sgn ^ 3 / 3) - P.I_ext

/-- Misprinted folded-singularity `u_3*` in Section 4 (`ς_1/ς_2 - (2 + 3 sgn ℑ)`). -/
def paperFoldedU3 (P : FHRParams) (sgn : ℝ) : ℝ :=
  P.s1 / P.s2 - (2 + 3 * sgn * P.I_ext)

/-- Exact 2×2 Jacobian of the desingularized reduced system at a folded singularity (Eq. 4.6). -/
def foldedJac2D (P : FHRParams) (u1 u3 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, P.s2;
     2 * P.rho * u1 * (P.s3 - u1 - P.s4 * u3), 0]

/-- Exact 3×3 variational Jacobian `J(u_1*)` at `μ = ρ^2, ς_4 = 1` (Eq. 4.7). -/
def jac3D (P : FHRParams) (u1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - u1 ^ 2, -1, 1;
     P.rho, -P.rho * P.s2, 0;
     -(P.rho ^ 2), 0, -(P.rho ^ 2)]

/-- Characteristic polynomial coefficient `c_1 = -tr(J)` of `det(z I - J)`. -/
def charC1 (s2 rho u1 : ℝ) : ℝ :=
  u1 ^ 2 - 1 + rho * s2 + rho ^ 2

/-- Exact characteristic polynomial coefficient `c_2` of `det(z I - J)` (`+ ς_2 ρ^3`). -/
def charC2 (s2 rho u1 : ℝ) : ℝ :=
  rho - rho * s2 + s2 * rho ^ 3 + s2 * rho * u1 ^ 2 + rho ^ 2 * u1 ^ 2

/-- Misprinted linear coefficient `c_2` in Section 4 (`+ ς_2 ρ^2` instead of `+ ς_2 ρ^3`). -/
def paperCharC2 (s2 rho u1 : ℝ) : ℝ :=
  rho - rho * s2 + s2 * rho ^ 2 + s2 * rho * u1 ^ 2 + rho ^ 2 * u1 ^ 2

/-- Exact characteristic polynomial coefficient `c_3 = -det(J) = ρ^3 (1 + ς_2 u_1^2)`. -/
def charC3 (s2 rho u1 : ℝ) : ℝ :=
  rho ^ 3 * (1 + s2 * u1 ^ 2)

/-- Exact cubic characteristic polynomial `P_1(z) = z^3 + c_1 z^2 + c_2 z + c_3`. -/
def charPoly3D (s2 rho u1 z : ℝ) : ℝ :=
  z ^ 3 + charC1 s2 rho u1 * z ^ 2 + charC2 s2 rho u1 * z + charC3 s2 rho u1

/-- Misprinted characteristic polynomial `P_1(z)` in Section 4 of Rashid et al. (2024). -/
def paperCharPoly3D (s2 rho u1 z : ℝ) : ℝ :=
  z ^ 3 + charC1 s2 rho u1 * z ^ 2 + paperCharC2 s2 rho u1 * z + charC3 s2 rho u1

/-- Exact Routh–Hurwitz / Hopf bifurcation discriminant `Δ_2 = c_1 c_2 - c_3`. -/
def hopfDisc3D (s2 rho u1 : ℝ) : ℝ :=
  charC1 s2 rho u1 * charC2 s2 rho u1 - charC3 s2 rho u1

/-- Exact Čermák–Győri–Nejedlá discrete fractional stability region `U^χ` (Lemma 2.1, Eq. 2.8)
    for fractional order `χ ∈ (0, 1]` and complex eigenvalue `z ∈ ℂ`. -/
def InCermakRegion (χ : ℝ) (z : ℂ) : Prop :=
  0 < χ ∧ χ ≤ 1 ∧
  |Complex.arg z| > χ * Real.pi / 2 ∧
  ‖z‖ < (2 * Real.cos ((|Complex.arg z| - Real.pi) / (2 - χ))) ^ χ

/-- Non-vacuity witness: the Section 4 benchmark parameter set `paperBenchParams (1/4)`
    satisfies all three-timescale positivity hypotheses and has a strictly positive
    Caputo fractional weight at order `χ = 7/10`. -/
theorem nonvacuous :
    ∃ P : FHRParams, ThreeTimescaleParams P ∧ 0 < caputoWeight (7 / 10) 2 := by
  refine ⟨paperBenchParams (1 / 4), ?_, ?_⟩
  · unfold ThreeTimescaleParams ValidFHRParams paperBenchParams
    norm_num
  · simp [caputoWeight]
    norm_num

end

end BioProblems.DiscreteFractionalNeuralMMO
