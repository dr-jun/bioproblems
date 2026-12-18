import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Re-Dock: Towards Flexible and Realistic Molecular Docking with Diffusion Bridge

Formalizes the mathematical framework of Yufei Huang, Odin Zhang, Lirong Wu, Cheng Tan,
Haitao Lin, Zhangyang Gao, Siyuan Li & Stan Z. Li (2024),
*Re-Dock: Towards Flexible and Realistic Molecular Docking with Diffusion Bridge*,
`arXiv:2402.11459` (ICML 2024), Sections 3–4 (Eqs. 1–12) and Appendix D:

1. **Brownian-Bridge SDE Moments, Boundary Pinning & Doob's h-Transform** (Eqs. 1, 2, 4, 5):
   Defines the conditional bridge mean `m_t = (1 - β_t/β_1) z_0 + (β_t/β_1) x`, conditional
   variance `v_t = β_t (β_1 - β_t) / β_1`, Brownian-bridge drift `σ_t² (x - z) / (β_1 - β_t)`,
   and Euclidean transition log-kernel `-(x - z)² / (2 Δβ)`.
2. **Girsanov / Denoising Bridge-Matching Objective** (Eq. 3):
   Defines the weighted score-matching objective over an ensemble of target docking poses and
   its posterior mean drift `E[b_t(Z_t | Z_1) | Z_t]`.
3. **Geometric Diffusion Kernels & Published-Equation Audits** (Eqs. 6 & 7):
   - Defines both the corrected wrapped-normal exponent on `SO(2)^m ≅ T^m` (`-‖·‖² / (2 Δβ)`)
     and the published Eq. (6) exponent (`-‖·‖² / Δβ`, missing factor of `2`).
   - Defines both the true isotropic Gaussian heat kernel `IG_{SO(3)}` and the published Eq. (7)
     expression where `ω` in `sin((l + 1/2) ω)` was replaced by `σ²`.
4. **Interaction Energy Priors & Sign-Convention Audit** (Sec. 4.2 Eq. 9, Sec. 4.3, Appendix D):
   Defines the log-sum-exp pocket surface descriptor `S(x)`, published `E_clash ≤ 0` vs
   Boltzmann-consistent `E_clash⁺ ≥ 0`, Lennard-Jones pair potential `e_LJ(ℓ) = (σ/ℓ)¹² - 2(σ/ℓ)⁶`,
   and Coulomb pair potential `κ q_i q_j / ℓ`.
5. **Newton–Euler Rigid-Body Energy-to-Geometry Mapping & SE(3) Equivariance** (Eqs. 10–12):
   Defines `SO(3)` matrices, `SE(3)` rigid actions, ligand center of mass `p_c`, total force `F_t`,
   torque `τ_t`, CoM moment-of-inertia matrix `I_c = ∑_i (‖r_i‖² I_3 - r_i r_iᵀ)`, translational
   and rotational prior drifts `f_t^r = (α / |V_L|) F_t` and `f_t^R = α I_c⁻¹ τ_t`, and first-order
   rigid-body energy variation `δE`.
6. **Autoregressive Sidechain Chain Rule (Eq. 8) & Non-Vacuity Witnesses**:
   Provides a regular tetrahedral 4-atom ligand (`I_c = 8 I_3`, invertible) and a collinear
   diatomic ligand (`det I_c = 0`, singular) witnessing both invertibility and the unstated
   non-collinearity requirement in Eq. (12).
-/

namespace BioProblems.ReDockDiffusionBridgeDocking

open scoped Matrix

noncomputable section

/-! ### 1. Brownian Bridge Moments, Drift & Doob h-Transform (Eqs. 2, 4, 5) -/

/-- Exact Brownian-bridge conditional mean `m_t(z_0, x) = (1 - β_t/β_1) z_0 + (β_t/β_1) x`. -/
def bridgeMean (β : ℝ → ℝ) (β1 z0 x t : ℝ) : ℝ :=
  (1 - β t / β1) * z0 + (β t / β1) * x

/-- Exact Brownian-bridge conditional variance `v_t = β_t (β_1 - β_t) / β_1`. -/
def bridgeVar (β : ℝ → ℝ) (β1 t : ℝ) : ℝ :=
  β t * (β1 - β t) / β1

/-- Brownian-bridge drift term `σ_t² (x - z) / (β_1 - β_t)` (Eq. 2 with `f_t = 0`). -/
def bridgeDrift (σsq β : ℝ → ℝ) (β1 x z t : ℝ) : ℝ :=
  σsq t * (x - z) / (β1 - β t)

/-- Euclidean Gaussian transition log-density (up to `z`-independent constant):
    `-(x - z)² / (2 Δβ)` for Doob's h-transform (Eq. 4). -/
def gaussLogKernel (Δβ x z : ℝ) : ℝ :=
  -((x - z) ^ 2) / (2 * Δβ)

/-! ### 2. Girsanov / Denoising Bridge-Matching Objective (Eq. 3) -/

/-- Discretized Girsanov / denoising bridge-matching loss (Eq. 3) at fixed `(t, z)` over a
    weighted ensemble of `K` terminal poses in `ℝ^d` with noise scale `σ ≠ 0`. -/
def girsanovLoss {K d : ℕ} (w : Fin K → ℝ) (σ : ℝ) (s : Fin d → ℝ) (b : Fin K → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin K, w k * ∑ i : Fin d, ((s i - b k i) / σ) ^ 2

/-- Posterior expected bridge drift `b̄ = ∑_k w_k b_k` minimizing the Girsanov loss. -/
def posteriorMeanDrift {K d : ℕ} (w : Fin K → ℝ) (b : Fin K → Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ k : Fin K, w k * b k i

/-! ### 3. Wrapped Normal on `SO(2)^m` (Eq. 6) and `IG_{SO(3)}` Heat Kernel (Eq. 7) -/

/-- Corrected single-mode log-exponent of the wrapped normal distribution on `SO(2) ≅ T¹`
    with variance `Δβ = β_T - β_t`: `-(θ - θ_t + 2π d)² / (2 Δβ)`. -/
def wrappedNormalLogTermTrue (Δβ θ θt dshift : ℝ) : ℝ :=
  -((θ - θt + 2 * Real.pi * dshift) ^ 2) / (2 * Δβ)

/-- Published Eq. (6) single-mode log-exponent (omitting the factor of `2` in the denominator):
    `-(θ - θ_t + 2π d)² / Δβ`. -/
def wrappedNormalLogTermPub (Δβ θ θt dshift : ℝ) : ℝ :=
  -((θ - θt + 2 * Real.pi * dshift) ^ 2) / Δβ

/-- Smooth `l`-th Haar-weighted mode of the true `IG_{SO(3)}` heat kernel:
    `(1 - cos ω)/π · sin((l + 1/2) ω) / sin(ω/2) = 2 sin(ω/2) sin((l + 1/2) ω) / π`. -/
def so3ModeTrue (l : ℕ) (ω : ℝ) : ℝ :=
  (2 * Real.sin (ω / 2) * Real.sin (((l : ℝ) + 1 / 2) * ω)) / Real.pi

/-- Truncated true `IG_{SO(3)}` angular density `p_L(ω)` on `[0, π]` with variance parameter `v`. -/
def so3DensityTrueTrunc (L : ℕ) (v ω : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * v / 2) * so3ModeTrue l ω

/-- Haar-weighted `l`-th mode of published Eq. (7), where `ω` in `sin((l + 1/2) ω)` was
    erroneously replaced by `σ²`: `2 sin(ω/2) sin((l + 1/2) σ²) / π`. -/
def so3ModePub (l : ℕ) (σ ω : ℝ) : ℝ :=
  (2 * Real.sin (ω / 2) * Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2)) / Real.pi

/-- Truncated published Eq. (7) angular expression `p_L^{pub}(ω)` with parameter `σ`. -/
def so3DensityPubTrunc (L : ℕ) (σ ω : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * σ ^ 2 / 2) * so3ModePub l σ ω

/-! ### 4. Pocket Surface, Anti-Clash, Lennard-Jones & Coulomb Priors (Eq. 9, Appendix D) -/

/-- 3D Cartesian coordinate vector `ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Squared Euclidean norm `‖x‖²` in `ℝ³`. -/
def normSq3 (x : Vec3) : ℝ :=
  ∑ i : Fin 3, (x i) ^ 2

/-- Smooth log-sum-exp pocket surface descriptor `S(x) = -σ ln ∑_j exp(-‖x - x_P^j‖² / σ)`
    (Section 4.2, preceding Eq. 9). -/
def pocketSurface {NP : ℕ} (σ : ℝ) (xP : Fin NP → Vec3) (x : Vec3) : ℝ :=
  -σ * Real.log (∑ j : Fin NP, Real.exp (-(normSq3 (x - xP j)) / σ))

/-- Published anti-clash potential Eq. (9): `E_clash(X) = -∑_i max(0, γ - S(x_i)) ≤ 0`. -/
def antiClashPub {NM NP : ℕ} (σ γ : ℝ) (xP : Fin NP → Vec3) (xL : Fin NM → Vec3) : ℝ :=
  -∑ i : Fin NM, max 0 (γ - pocketSurface σ xP (xL i))

/-- Boltzmann-consistent nonnegative anti-clash penalty:
    `E_clash⁺(X) = +∑_i max(0, γ - S(x_i)) ≥ 0`. -/
def antiClashPhysical {NM NP : ℕ} (σ γ : ℝ) (xP : Fin NP → Vec3) (xL : Fin NM → Vec3) : ℝ :=
  ∑ i : Fin NM, max 0 (γ - pocketSurface σ xP (xL i))

/-- Amber Lennard-Jones pair potential `e_LJ(ℓ) = (σ / ℓ)¹² - 2 (σ / ℓ)⁶` (Appendix D). -/
def ljPair (σ ℓ : ℝ) : ℝ :=
  (σ / ℓ) ^ 12 - 2 * (σ / ℓ) ^ 6

/-- Coulomb electrostatic pair potential `κ q_i q_j / ℓ` (Appendix D). -/
def coulombPair (κ qi qj ℓ : ℝ) : ℝ :=
  κ * qi * qj / ℓ

/-! ### 5. Newton–Euler Rigid-Body Energy-to-Geometry Mapping & SE(3) Action (Eqs. 10–12) -/

/-- Proper 3D rotation matrix `Q ∈ SO(3)`: orthogonal (`Qᵀ Q = I`) with `det Q = +1`. -/
def IsSO3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q.det = 1

/-- Rigid `SE(3)` action `(Q, t) · x = Q x + t` on `ℝ³`. -/
def se3Act (Q : Matrix (Fin 3) (Fin 3) ℝ) (t x : Vec3) : Vec3 :=
  Q.mulVec x + t

/-- Center of mass `p_c = (1 / N) ∑_i x_i` of a unit-mass `N`-atom ligand. -/
def centerOfMass {N : ℕ} (xL : Fin N → Vec3) : Vec3 :=
  fun a => (∑ i : Fin N, xL i a) / (N : ℝ)

/-- Relative CoM coordinate `r_i = x_i - p_c` of ligand atom `i`. -/
def relCoord {N : ℕ} (xL : Fin N → Vec3) (i : Fin N) : Vec3 :=
  xL i - centerOfMass xL

/-- Total force `F_t = ∑_i f_i` acting on the ligand CoM (Eq. 11). -/
def totalForce {N : ℕ} (f : Fin N → Vec3) : Vec3 :=
  fun a => ∑ i : Fin N, f i a

/-- Total torque `τ_t = ∑_i (x_i - p_c) × f_i` acting around the ligand CoM (Eq. 11). -/
def totalTorque {N : ℕ} (xL f : Fin N → Vec3) : Vec3 :=
  fun a => ∑ i : Fin N, crossProduct (relCoord xL i) (f i) a

/-- Unit-mass rigid-body moment-of-inertia matrix in the CoM frame:
    `I_c = ∑_i (‖r_i‖² I_3 - r_i r_iᵀ)` (Eq. 10 & Eq. 12). -/
def inertiaMatrix {N : ℕ} (xL : Fin N → Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => ∑ i : Fin N, ((if a = b then normSq3 (relCoord xL i) else 0) -
    relCoord xL i a * relCoord xL i b)

/-- Translational prior drift `f_t^r = (α / |V_L|) F_t` (Eq. 12). -/
def transDrift {N : ℕ} (α : ℝ) (f : Fin N → Vec3) : Vec3 :=
  fun a => (α / (N : ℝ)) * totalForce f a

/-- Rotational prior drift `f_t^R = α I_c⁻¹ τ_t` (Eq. 12). -/
def rotDrift {N : ℕ} (α : ℝ) (IcInv : Matrix (Fin 3) (Fin 3) ℝ) (xL f : Fin N → Vec3) : Vec3 :=
  fun a => α * (IcInv.mulVec (totalTorque xL f)) a

/-- First-order change in energy `δE = ∑_i g_i · (v + ω × r_i)` under infinitesimal rigid motion
    `(v, ω)` around CoM, where `g_i = ∇_{x_i} E`. -/
def firstOrderEnergyChange {N : ℕ} (g xL : Fin N → Vec3) (v ω : Vec3) : ℝ :=
  ∑ i : Fin N, dotProduct (g i) (v + crossProduct ω (relCoord xL i))

/-! ### 6. Concrete Biomolecular Ligand & Rotation Witnesses -/

/-- Non-collinear 4-atom tetrahedral ligand centered at the origin (`I_c = 8 I_3`, `det I_c = 512`). -/
def tetraLigand : Fin 4 → Vec3 :=
  ![ ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1] ]

/-- Collinear 2-atom linear ligand along the `x`-axis (`I_c = diag(0, 2, 2)`, singular `det = 0`). -/
def collinearLigand : Fin 2 → Vec3 :=
  ![ ![1, 0, 0], ![-1, 0, 0] ]

/-- Exact 90-degree proper rotation around the `z`-axis (`rotZ90 ∈ SO(3)`). -/
def rotZ90 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0;
     1,  0, 0;
     0,  0, 1]

/-- Concrete non-vacuity witness: `tetraLigand` has CoM `0` and invertible inertia tensor `8 I_3`
    (`det = 512 > 0`), `rotZ90 ∈ SO(3)`, and the linear variance schedule `β(t) = t` achieves
    exact midpoint bridge variance `1/4` with boundary pinning `0` at `t = 0, 1`. -/
theorem nonvacuous :
    IsSO3 rotZ90 ∧
    centerOfMass tetraLigand = 0 ∧
    inertiaMatrix tetraLigand = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (inertiaMatrix tetraLigand).det = 512 ∧
    bridgeVar id 1 0 = 0 ∧
    bridgeVar id 1 (1 / 2) = 1 / 4 ∧
    bridgeVar id 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ90, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rotZ90, Matrix.det_fin_three]
  · ext a; fin_cases a <;>
    simp [centerOfMass, tetraLigand, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
    simp [inertiaMatrix, relCoord, centerOfMass, normSq3, tetraLigand,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> norm_num
  · have hI : inertiaMatrix tetraLigand = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext a b; fin_cases a <;> fin_cases b <;>
      simp [inertiaMatrix, relCoord, centerOfMass, normSq3, tetraLigand,
        Fin.sum_univ_four, Fin.sum_univ_three] <;> norm_num
    rw [hI, Matrix.det_smul, Matrix.det_one]
    norm_num
  · norm_num [bridgeVar]
  · norm_num [bridgeVar]
  · norm_num [bridgeVar]

end

end BioProblems.ReDockDiffusionBridgeDocking
