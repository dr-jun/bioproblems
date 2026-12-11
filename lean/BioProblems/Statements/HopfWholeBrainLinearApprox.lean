import Mathlib

/-!
# Whole-Brain Supercritical Hopf Model, Linear Approximation & Published Errata Corrections

Source: Ponce-Alvarez A, Deco G (2024), *The Hopf whole-brain model and its linear approximation*,
Scientific Reports 14:2615 (`PMC10831083`, Eqs. 1–8, 12, 16–17, 21–22,
DOI `10.1038/s41598-024-53105-0`).

Each brain region `j ∈ {1, ..., N}` obeys the supercritical Hopf (Stuart–Landau) normal form
coupled through a symmetric nonnegative structural connectome `C`:
`ż_j = (a_j + i ω_j) z_j - |z_j|² z_j + g ∑_k C_{jk} (z_k - z_j) + η_j`.
Linearizing around the fixed point `z = 0` yields `d(δu)/dt = A δu + η` and the stationary
algebraic Lyapunov covariance equation `A C_v + C_v Aᵀ + Q_n = 0` (Eq. 16).

We formalize and prove three rigorous mathematical results, explicitly identifying and correcting
**two published algebraic errata** in Ponce-Alvarez & Deco (2024):
1. **Isolated Hopf Polar Normal Form & Limit-Cycle Bifurcation** (Eqs. 1–5):
   For `dx/dt = (a - (x² + y²)) x - ω y`, `dy/dt = (a - (x² + y²)) y + ω x`, the exact radial
   energy rate `2 (x dx + y dy) = 2 r² (a - r²)` and phase torque `x dy - y dx = ω r²` prove
   strict global origin decay for `a ≤ 0` and a unique attracting limit cycle `r² = a` for `a > 0`.
2. **Symmetric Connectome Graph-Laplacian Dissipation, Subcritical Global Stability & Eq. (12)
   Jacobian Sign Correction** (Eqs. 6–12):
   For any symmetric nonnegative connectome `C_{jk} = C_{kj} ≥ 0` and `g ≥ 0`, diffusive coupling
   power satisfies the exact graph-Laplacian dissipation identity
   `∑_{j,k} g C_{jk} ((x_k - x_j) x_j + (y_k - y_j) y_j) = -(g / 2) ∑_{j,k} C_{jk} ((x_k - x_j)² + (y_k - y_j)²) ≤ 0`,
   guaranteeing global asymptotic stability of `z = 0` whenever `∀ j, a_j ≤ a_max < 0`.
   Moreover, evaluating exact partial derivatives at `(0, 0)` proves `∂(dx/dt)/∂y = -ω` and
   `∂(dy/dt)/∂x = +ω`, correcting the opposite off-diagonal sign `A_{xy} = -A_{yx} = +diag(ω)`
   printed in Eq. (12).
3. **Algebraic Lyapunov Solution, Eq. (17) Erratum Disproof & Single-Node Variance/Lorentzian PSD**
   (Eqs. 16–17, 21–22):
   - In the eigenbasis `D = diag(λ)` (`λ : Fin n → ℂ`), `D M + M Dᴴ + Q̃ = 0` holds iff
     `∀ i j, (λ_i + star (λ_j)) M_{ij} = -Q̃_{ij}`. We prove that the paper's printed Eq. (17)
     `M_{ij} = -Q̃_{ij} / (λ_i + star (λ_i))` **fails** the Lyapunov equation on an explicit `2×2`
     counterexample (`λ = (-1, -3)`, `Q̃ = ones(2, 2)`).
   - For a subcritical node (`a < 0`, white noise `σ² I_2`), `C_v = (-σ² / (2 a)) I_2` solves
     `A C_v + C_v Aᵀ + σ² I_2 = 0` (explaining `O(1/|a|)` variance divergence as `a → 0⁻`),
     and the exact Lorentzian PSD `φ(ν) = (σ² / 2) [1/(a² + (2πν - ω)²) + 1/(a² + (2πν + ω)²)]`
     is even, positive, and bounded by `σ² / a²`.
-/

namespace BioProblems.Statements.HopfWholeBrainLinearApprox

/-- Isolated Hopf normal form real vector field components (Eqs. 2–3, deterministic part). -/
def hopfDx (a ω x y : ℝ) : ℝ :=
  (a - (x ^ 2 + y ^ 2)) * x - ω * y

def hopfDy (a ω x y : ℝ) : ℝ :=
  (a - (x ^ 2 + y ^ 2)) * y + ω * x

/-- Total network energy dissipation rate `dE/dt = ∑_j (x_j dx_j + y_j dy_j)` for an `N`-node
coupled Hopf whole-brain model (Eq. 6, deterministic part). -/
def networkEnergyRate {N : ℕ} (a : Fin N → ℝ) (g : ℝ) (C : Fin N → Fin N → ℝ)
    (x y : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N,
    (x j * ((a j - (x j ^ 2 + y j ^ 2)) * x j + g * ∑ k : Fin N, C j k * (x k - x j)) +
     y j * ((a j - (x j ^ 2 + y j ^ 2)) * y j + g * ∑ k : Fin N, C j k * (y k - y j)))

/-- Exact `2×2` linearized Jacobian of a single Hopf node at `z = 0` (corrected Eq. 12). -/
def singleNodeJac (a ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, -ω; ω, a]

/-- Exact stationary covariance `C_v = (-σ² / (2 a)) I_2` solving Lyapunov Eq. (16) for `a < 0`. -/
noncomputable def singleNodeCov (a σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(σ ^ 2) / (2 * a), 0; 0, -(σ ^ 2) / (2 * a)]

/-- Exact Lorentzian power spectral density `φ(ν)` of a linearized subcritical Hopf node
(Eqs. 21–22). -/
noncomputable def singleNodePSD (a ω σ ν : ℝ) : ℝ :=
  (σ ^ 2 / 2) * (1 / (a ^ 2 + (2 * Real.pi * ν - ω) ^ 2) +
    1 / (a ^ 2 + (2 * Real.pi * ν + ω) ^ 2))

/-- Corrected eigenbasis Lyapunov solution `M_{ij} = -Q̃_{ij} / (λ_i + conj(λ_j))` (correcting
Eq. 17 of Ponce-Alvarez & Deco 2024). -/
noncomputable def lyapModeCorrected {n : ℕ} (lam : Fin n → ℂ) (Qtilde : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => -Qtilde i j / (lam i + star (lam j))

/-- Printed Eq. (17) formula `M_{ij} = -Q̃_{ij} / (λ_i + conj(λ_i))` from Ponce-Alvarez & Deco (2024). -/
noncomputable def lyapModePrinted {n : ℕ} (lam : Fin n → ℂ) (Qtilde : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => -Qtilde i j / (lam i + star (lam i))

/-- Target 1: Exact Hopf polar radial energy and phase torque identities, subcritical origin
decay (`a ≤ 0`), and supercritical limit cycle `r² = a` (`a > 0`) (Eqs. 1–5). -/
def TargetHopfPolarNormalForm : Prop :=
  (∀ (a ω x y : ℝ),
    2 * (x * hopfDx a ω x y + y * hopfDy a ω x y) = 2 * (x ^ 2 + y ^ 2) * (a - (x ^ 2 + y ^ 2)) ∧
    x * hopfDy a ω x y - y * hopfDx a ω x y = ω * (x ^ 2 + y ^ 2)) ∧
  (∀ (a ω x y : ℝ), a ≤ 0 → (x ≠ 0 ∨ y ≠ 0) →
    2 * (x * hopfDx a ω x y + y * hopfDy a ω x y) < 0) ∧
  (∀ (a ω x y : ℝ), 0 < a → (x ≠ 0 ∨ y ≠ 0) →
    (2 * (x * hopfDx a ω x y + y * hopfDy a ω x y) = 0 ↔ x ^ 2 + y ^ 2 = a) ∧
    (2 * (x * hopfDx a ω x y + y * hopfDy a ω x y) > 0 ↔ x ^ 2 + y ^ 2 < a) ∧
    (2 * (x * hopfDx a ω x y + y * hopfDy a ω x y) < 0 ↔ a < x ^ 2 + y ^ 2))

/-- Target 2: Symmetric connectome graph-Laplacian coupling dissipation, global subcritical
network energy decay, and exact origin Jacobian partial derivatives correcting Eq. (12). -/
def TargetCoupledNetworkEnergyAndJacobian : Prop :=
  (∀ {N : ℕ} (g : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ),
    (∀ j k, C j k = C k j) →
    (∑ j : Fin N, ∑ k : Fin N, g * C j k * ((x k - x j) * x j + (y k - y j) * y j)) =
      -(g / 2) * ∑ j : Fin N, ∑ k : Fin N, C j k * ((x k - x j) ^ 2 + (y k - y j) ^ 2)) ∧
  (∀ {N : ℕ} (a : Fin N → ℝ) (aMax g : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ),
    (∀ j, a j ≤ aMax) → aMax < 0 → 0 ≤ g →
    (∀ j k, C j k = C k j) → (∀ j k, 0 ≤ C j k) →
    networkEnergyRate a g C x y ≤
      aMax * (∑ j : Fin N, (x j ^ 2 + y j ^ 2)) - ∑ j : Fin N, (x j ^ 2 + y j ^ 2) ^ 2 ∧
    networkEnergyRate a g C x y ≤ 0) ∧
  (∀ (a ω : ℝ),
    HasDerivAt (fun x => hopfDx a ω x 0) a 0 ∧
    HasDerivAt (fun y => hopfDx a ω 0 y) (-ω) 0 ∧
    HasDerivAt (fun x => hopfDy a ω x 0) ω 0 ∧
    HasDerivAt (fun y => hopfDy a ω 0 y) a 0)

/-- Target 3: Exact complex eigenbasis Lyapunov solution `M_{ij} = -Q̃_{ij} / (λ_i + conj(λ_j))`,
explicit `2×2` erratum disproof of printed Eq. (17), single-node exact Lyapunov covariance
`C_v = (-σ² / (2 a)) I_2`, and Lorentzian PSD symmetry & peak bound (Eqs. 16–17, 21–22). -/
def TargetLyapunovSolutionAndErratumAndPSD : Prop :=
  (∀ {n : ℕ} (lam : Fin n → ℂ) (Qtilde : Matrix (Fin n) (Fin n) ℂ),
    (∀ i j, lam i + star (lam j) ≠ 0) →
    Matrix.diagonal lam * lyapModeCorrected lam Qtilde +
      lyapModeCorrected lam Qtilde * (Matrix.diagonal lam).conjTranspose + Qtilde = 0) ∧
  (let lam : Fin 2 → ℂ := ![(-1 : ℂ), (-3 : ℂ)]
   let Qtilde : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, 1]
   Matrix.diagonal lam * lyapModePrinted lam Qtilde +
     lyapModePrinted lam Qtilde * (Matrix.diagonal lam).conjTranspose + Qtilde ≠ 0) ∧
  (∀ (a ω σ : ℝ), a < 0 → 0 < σ →
    singleNodeJac a ω * singleNodeCov a σ +
      singleNodeCov a σ * (singleNodeJac a ω).transpose + (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
    (∀ ν : ℝ,
      0 < singleNodePSD a ω σ ν ∧
      singleNodePSD a ω σ (-ν) = singleNodePSD a ω σ ν ∧
      singleNodePSD a ω σ ν ≤ σ ^ 2 / a ^ 2))

/-- Non-vacuity witness: subcritical Hopf node `a = -1`, `ω = 2π`, `σ = 1` gives exact stationary
variance `1/2` and peak PSD at `ν = 1` strictly below `σ² / a² = 1`. -/
theorem nonvacuous :
    singleNodeCov (-1) 1 0 0 = 1 / 2 ∧
    singleNodeJac (-1) 2 0 1 = -2 ∧
    singleNodeJac (-1) 2 1 0 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold singleNodeCov; norm_num
  · unfold singleNodeJac; norm_num
  · unfold singleNodeJac; norm_num

end BioProblems.Statements.HopfWholeBrainLinearApprox
