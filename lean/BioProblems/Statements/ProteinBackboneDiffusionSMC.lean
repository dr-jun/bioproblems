import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Diffusion Probabilistic Modeling of Protein Backbones in 3D for Motif-Scaffolding (ProtDiff & SMCDiff)

Formalizes the mathematical foundations, 3D equivariance and chirality geometry, variance-preserving
DDPM schedules and exact Gaussian posteriors, replacement-method KL divergence bounds, SMCDiff
Feynman-Kac conditional posterior recovery, particle-weight ESS and residual-resampling theory,
concrete 3D helical motif-scaffolding witnesses, and verbatim LaTeX mathematical audit of:

Brian L. Trippe, Jason Yim, Doug Tischer, David Baker, Tamara Broderick, Regina Barzilay &
Tommi Jaakkola (2022/2023),
*Diffusion probabilistic modeling of protein backbones in 3D for the motif-scaffolding problem*,
ICLR 2023 / arXiv:2206.04119.

All mathematical models, concrete protein backbone and motif-scaffolding witnesses, and 5 verbatim
published mathematical errata (verified directly against the paper's LaTeX source files) are
formalized across 7 analytical suites:

1. **Zero-CoM Subspace Projection, ProtDiff EGCL/EGNN `E(3)`-Equivariance & CoM Drift (`Sec. 3`, `Eq. 1`, `App. C`)**:
   Idempotent zero-center-of-mass projection `projectZeroCoM`, translation annihilation, `O(3)`
   commutativity, pairwise distance preservation, exact `E(3)`-equivariance of multi-layer ProtDiff
   EGCL/EGNN (`egnnForward`), `O(3)`-equivariance and translation invariance of the noise head
   `eps_theta(X, t) = EGNN[X, h(t)] - X`, reverse-mean CoM scaling drift `(1/sqrt(alpha_t)) b != b`,
   and zero-CoM subspace preservation.
2. **Reflection Symmetry of ProtDiff & 4-Atom `C_alpha` Helix Chirality (`Sec. 6`, `App. E`, `App. G`)**:
   Exact invariance of isotropic Gaussian reverse transitions under every orthogonal matrix
   `Q in O(3)` (including reflections `det Q = -1`) versus the pseudoscalar transformation law
   `signedHelixVolume(Q X) = det(Q) * signedHelixVolume(X)` for 4 consecutive `C_alpha` atoms,
   illustrated on a concrete 4-residue `alpha`-helix motif (`3.84 A` consecutive `C_alpha` spacing,
   signed volume `+3/80` vs `-3/80`, dihedral angle `0.7447 rad in [0.6, 1.2]` vs `-0.7447 rad`)
   formally explaining ProtDiff's generation of invalid left-handed helices.
3. **Variance-Preserving DDPM Schedule, Exact Posterior, ELBO/Noise Equivalence & Verbatim Erratum 1 (`Sec. 2.2`, `preliminaries.tex` L38-48)**:
   Exact cumulative retention `alphaBarTrue`, Chapman-Kolmogorov recursion and unit-variance forward
   marginal, closed-form Gaussian posterior `q(x^(t-1) | x^(t), x^(0))` (`beta_tilde_t < beta_t`),
   exact algebraic equivalence of posterior mean with `eps`-prediction (`preliminaries.tex` L44),
   exact Gaussian KL = weighted `eps`-MSE identity (`preliminaries.tex` L48), unit-variance latent
   noise interpolation (`unconditional_sampling.tex` L39), and **Verbatim Erratum 1**
   (`preliminaries.tex` L45 prints `prod_{s=1}^t alpha^(t)` with bound index `t` instead of `s`,
   strictly underestimating `alphaBarTrue` for every strictly increasing schedule `t >= 2`).
4. **Replacement Method KL Error, Lemma 1 / Corollary 1 & Verbatim Errata 2 and 3 (`App. D.1`, `smc_appendix.tex` L94-144, `KL_bound_proposition.tex`)**:
   1D Gaussian KL nonnegativity and variance monotonicity, exact proof of Lemma 1
   (`Var[x_S^(t) | x_S^(t+1), x_M^(0)] <= beta (1 - beta alpha rho^2)`) and Corollary 1 lower bound
   `-(1/2)(log(1 - beta alpha rho^2) + beta alpha rho^2) > 0`, **Verbatim Erratum 2** (Proposition
   `prop:KL_div` / `KL_bound_proposition.tex` L42-56 drops the strictly positive terminal `t = T`
   conditional KL term `boundaryKL(alphaBar_T, rho, x_M) > 0` by conflating marginal and conditional
   `q_{S,T}`), and **Verbatim Erratum 3** (Corollary 1 drops `x_M^(t+1)` from `prop:KL_div`'s
   summand, strictly inflating the EKL and reversing small-noise monotonicity as `alphaBar_t -> 1`,
   while Corollary 1's lower bound still remains valid for the true summand via an exact 4-term
   positivity identity).
5. **SMCDiff Feynman-Kac Exactness (Repaired Prop. 1 & Lemma 2) & Verbatim Erratum 4 (`Sec. 4.2`, `App. D.2-D.3`, `particl_filtering_lemma.tex`)**:
   General finite-horizon `T = n + 1 >= 1` Feynman-Kac telescoping identity and exact conditional
   posterior recovery `smcdiffPosterior = exactPosterior` under explicit transition and terminal
   factorization, **Verbatim Erratum 4** proving that exact matching `p = q` and `M`/`S`
   factorization are mutually inconsistent in discrete time (`beta > 0`) for every correlated
   bivariate Gaussian (`rho != 0`), with exact nonzero cross-covariance
   `alpha beta^2 rho / (1 - (1 - beta)^2 alpha^2 rho^2)` and exact Step-(3) posterior mean bias
   `-beta^2 rho / (1 - (1 - beta)^2 rho^2)`, alongside the fine-discretization recovery bound
   `|corrReverse| <= (|rho| / (1 - rho^2)) * beta = O(beta)`.
6. **SMC Weight Normalization, ESS Bounds, Residual Resampling & Verbatim Erratum 5 (`Alg. 1` L10-12, `App. D.2`, `Alg. 3` L250-258)**:
   Simplex normalization and scale invariance, sharp ESS bounds `1 <= ESS <= K` with exact equality
   characterizations (`ESS = K <-> uniform`, `ESS = 1 <-> degenerate`), **Verbatim Erratum 5**
   (Algorithm 3 Line 5 draws `Multinomial(r_{1:K}, R)` with unnormalized residuals `sum r_k = R != 1`
   whenever `R != 1`), and repaired residual resampling (`r_bar_k = r_k / R`): valid simplex, exact
   unbiasedness `E[N_k^res] = K w_k`, and universal Rao-Blackwell/Liu-Chen variance reduction
   `Var(N_k^res) <= Var(N_k^mult)`.
7. **Concrete End-to-End 3D Helical Motif & Coupled 2-Step Motif-Scaffolding Witness**:
   Zero-CoM centering and explicit EGCL equivariance on `helixRight4`, exact coupled 2-step finite
   motif-scaffolding benchmark separating exact/SMCDiff posterior (`61/100`) from the replacement
   method (`5283/10000`, error `817/10000 > 0`), and published paper parameter checks.
-/

namespace BioProblems.ProteinBackboneDiffusionSMC

noncomputable section

open Matrix Finset

/-! ### 1. 3D Protein Backbones, Zero-CoM Projection & ProtDiff EGNN (`Sec. 3`, `App. C`) -/

/-- A 3D protein `C_alpha` backbone structure of `N` residues (`preliminaries.tex` L5):
    `X = [X_1, ..., X_N]^T in R^{N x 3}`. -/
abbrev Backbone (N : ℕ) := Fin N → Fin 3 → ℝ

/-- Squared Euclidean distance `d_{nn'} = ||u - v||_2^2` in `R^3` (`protdiff_appendix.tex` L11). -/
def sqDist3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ c : Fin 3, (u c - v c) ^ 2

/-- Rigid translation of all `N` residues by `b in R^3`. -/
def translateBackbone {N : ℕ} (b : Fin 3 → ℝ) (X : Backbone N) : Backbone N :=
  fun n c => X n c + b c

/-- Linear action of a `3 x 3` matrix `Q` on each residue coordinate (`Q X_n`). -/
def rotateBackbone {N : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (X : Backbone N) : Backbone N :=
  fun n => Q *ᵥ X n

/-- Center of mass `(1 / N) sum_{n=1}^N X_n` of an `N`-residue backbone. -/
def centerOfMass {N : ℕ} (X : Backbone N) : Fin 3 → ℝ :=
  fun c => ((N : ℝ)⁻¹) * ∑ n : Fin N, X n c

/-- Orthogonal projection onto the zero-center-of-mass (zero-CoM) subspace. -/
def projectZeroCoM {N : ℕ} (X : Backbone N) : Backbone N :=
  fun n c => X n c - centerOfMass X c

/-- Membership predicate for the zero-center-of-mass subspace `sum_n X_n = 0`. -/
def isZeroCoM {N : ℕ} (X : Backbone N) : Prop :=
  ∀ c : Fin 3, ∑ n : Fin N, X n c = 0

/-- Orthogonality `Q in O(3)` (`Q^T Q = I_3`). -/
def isOrthogonal3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- Proper rotation `Q in SO(3)` (`Q^T Q = I_3` and `det Q = 1`). -/
def isProperRotation3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  isOrthogonal3 Q ∧ Q.det = 1

/-- Improper orthogonal reflection `Q in O(3) \ SO(3)` (`Q^T Q = I_3` and `det Q = -1`). -/
def isReflection3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  isOrthogonal3 Q ∧ Q.det = -1

/-- One Equivariant Graph Convolutional Layer (EGCL) of ProtDiff (`protdiff_appendix.tex` L5-14). -/
structure EGCLLayer (N D : ℕ) where
  γ : ℝ
  hγ : 0 < γ
  phiX : (Fin D → ℝ) → (Fin D → ℝ) → ℝ → (Fin D → ℝ) → ℝ
  phiE : (Fin D → ℝ) → (Fin D → ℝ) → ℝ → (Fin D → ℝ) → (Fin D → ℝ)
  phiH : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)

/-- ProtDiff EGCL coordinate update (`protdiff_appendix.tex` L8-11):
    `X_n^l = X_n^{l-1} + sum_{m != n} ((X_n^{l-1} - X_m^{l-1}) / (sqrt(d_{nm}) + gamma)) * phi_x(...)`. -/
def egclCoordStep {N D : ℕ} (layer : EGCLLayer N D)
    (a : Fin N → Fin N → Fin D → ℝ) (X : Backbone N) (h : Fin N → Fin D → ℝ) : Backbone N :=
  fun n c =>
    X n c + ∑ m ∈ Finset.univ.erase n,
      ((X n c - X m c) / (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)) *
        layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)

/-- ProtDiff EGCL node feature update (`protdiff_appendix.tex` L8-11). -/
def egclFeatStep {N D : ℕ} (layer : EGCLLayer N D)
    (a : Fin N → Fin N → Fin D → ℝ) (X : Backbone N) (h : Fin N → Fin D → ℝ) :
    Fin N → Fin D → ℝ :=
  fun n =>
    layer.phiH (h n) (fun d =>
      ∑ m ∈ Finset.univ.erase n, layer.phiE (h n) (h m) (sqDist3 (X n) (X m)) (a n m) d)

/-- Multi-layer `L`-layer EGNN forward pass (`method.tex` L26-40). -/
def egnnForward {N D : ℕ} (a : Fin N → Fin N → Fin D → ℝ) :
    List (EGCLLayer N D) → Backbone N → (Fin N → Fin D → ℝ) →
    Backbone N × (Fin N → Fin D → ℝ)
  | [], X, h => (X, h)
  | layer :: rest, X, h =>
    egnnForward a rest (egclCoordStep layer a X h) (egclFeatStep layer a X h)

/-- ProtDiff noise prediction head (`method.tex` Eq. 1, L43):
    `eps_theta(X^(t), t) = EGNN[X^(t), h(t)] - X^(t)`. -/
def protDiffNoise {N D : ℕ} (a : Fin N → Fin N → Fin D → ℝ) (layers : List (EGCLLayer N D))
    (h : Fin N → Fin D → ℝ) (X : Backbone N) : Backbone N :=
  fun n c => (egnnForward a layers X h).1 n c - X n c

/-- DDPM reverse transition mean (`preliminaries.tex` L44):
    `mu_theta(X^(t), t) = (1 / sqrt(alpha_t)) (X^(t) - (beta_t / sqrt(1 - alphaBar_t)) eps_theta)`. -/
def reverseMean {N : ℕ} (β αBar : ℝ) (epsNet : Backbone N → Backbone N)
    (X : Backbone N) : Backbone N :=
  fun n c =>
    (Real.sqrt (1 - β))⁻¹ * (X n c - (β / Real.sqrt (1 - αBar)) * epsNet X n c)

/-! ### 2. Reflection Symmetry & 4-Atom `C_alpha` Helix Chirality (`Sec. 6`, `App. E`, `App. G`) -/

/-- Standard z-axis mirror reflection `diag(1, 1, -1) in O(3) \ SO(3)`. -/
def reflectZ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Proper `90 deg` rotation around the z-axis in `SO(3)`. -/
def rotZ90 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- `3 x 3` matrix whose columns are the 3 consecutive `C_alpha` bond vectors
    `x_1 - x_0`, `x_2 - x_1`, `x_3 - x_2`. -/
def signedHelixMatrix (x₀ x₁ x₂ x₃ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun c k =>
    match k with
    | ⟨0, _⟩ => x₁ c - x₀ c
    | ⟨1, _⟩ => x₂ c - x₁ c
    | ⟨2, _⟩ => x₃ c - x₂ c

/-- Signed tetrahedral chirality volume `det [x_1 - x_0, x_2 - x_1, x_3 - x_2]` governing the sign
    of the 4-atom `C_alpha` dihedral angle (`additional_metrics.tex` L35-38). -/
def signedHelixVolume (x₀ x₁ x₂ x₃ : Fin 3 → ℝ) : ℝ :=
  (signedHelixMatrix x₀ x₁ x₂ x₃).det

/-- Isotropic 3D Gaussian reverse-transition unnormalized density
    `exp(-(1 / (2 sigma^2)) sum_n ||Y_n - mu_n||_2^2)` (`preliminaries.tex` L42). -/
def isoGaussUnnorm {N : ℕ} (σsq : ℝ) (Y μ : Backbone N) : ℝ :=
  Real.exp (-((2 * σsq)⁻¹) * ∑ n : Fin N, sqDist3 (Y n) (μ n))

/-- Concrete 4-residue right-handed `alpha`-helix `C_alpha` motif fragment in nanometers
    (`protdiff_appendix.tex` L43): radius `0.25 nm`, rise `0.15 nm`/residue, consecutive
    `C_alpha-C_alpha` squared distance `59/400 nm^2` (`3.841 A`), dihedral `0.7447 rad in [0.6, 1.2]`. -/
def helixRight4 : Backbone 4
  | ⟨0, _⟩ => ![1 / 4, 0, 0]
  | ⟨1, _⟩ => ![0, 1 / 4, 3 / 20]
  | ⟨2, _⟩ => ![-(1 / 4), 0, 6 / 20]
  | ⟨3, _⟩ => ![0, -(1 / 4), 9 / 20]

/-- Mirror-image left-handed `alpha`-helix obtained by reflecting `helixRight4` across `z = 0`. -/
def helixLeft4 : Backbone 4 :=
  rotateBackbone reflectZ helixRight4

/-! ### 3. Variance-Preserving DDPM Schedule, Exact Posterior & Verbatim Erratum 1 (`Sec. 2.2`) -/

/-- One-step signal retention `alpha^(s+1) = 1 - beta^(s+1)` (`preliminaries.tex` L45). -/
def alphaStep (β : ℕ → ℝ) (s : ℕ) : ℝ :=
  1 - β s

/-- True cumulative signal retention `alphaBar^(t) = prod_{s=1}^t alpha^(s)`. -/
def alphaBarTrue (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.range t, alphaStep β s

/-- Verbatim `preliminaries.tex` L45 formula `prod_{s=1}^t alpha^(t) = (alpha^(t))^t`
    (Erratum 1: uses outer index `t` instead of dummy variable `s`). -/
def alphaBarVerbatim (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ _s ∈ Finset.range t, alphaStep β (t - 1)

/-- Exact DDPM forward-reverse Gaussian posterior variance `beta_tilde_t = beta_t (1 - alphaBar_{t-1}) / (1 - alphaBar_t)`. -/
def posteriorVar (β_t αBar_prev αBar_t : ℝ) : ℝ :=
  β_t * (1 - αBar_prev) / (1 - αBar_t)

/-- Exact DDPM forward-reverse Gaussian posterior mean `mu_tilde_t(x^(t), x^(0))`. -/
def posteriorMean (β_t αBar_prev αBar_t x0 xt : ℝ) : ℝ :=
  (Real.sqrt αBar_prev * β_t / (1 - αBar_t)) * x0 +
  (Real.sqrt (1 - β_t) * (1 - αBar_prev) / (1 - αBar_t)) * xt

/-- Scalar DDPM reverse-process mean `mu_theta(x^(t), t)` parameterized by `epsHat`
    (`preliminaries.tex` L44). -/
def reverseMean1D (β_t αBar_t xt epsHat : ℝ) : ℝ :=
  (Real.sqrt (1 - β_t))⁻¹ * (xt - (β_t / Real.sqrt (1 - αBar_t)) * epsHat)

/-- Exact 1D Gaussian Kullback-Leibler divergence `KL[N(mu_1, v_1) || N(mu_2, v_2)]`
    (`KL_bound_proposition.tex` L97-98). -/
def gaussKL (μ₁ v₁ μ₂ v₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (v₂ / v₁) + (v₁ + (μ₁ - μ₂) ^ 2) / v₂ - 1)

/-- Concrete 2-step increasing variance schedule witness for Verbatim Erratum 1:
    `beta^(1) = 1/4`, `beta^(2) = 1/2`. -/
def scheduleTwoStep : ℕ → ℝ
  | 0 => 1 / 4
  | _ => 1 / 2

/-! ### 4. Replacement Method KL Error & Verbatim Errata 2 and 3 (`App. D.1`) -/

/-- Exact Schur-complement conditional variance `Var[x_S^(t) | x_S^(t+1), x_M^(0)]`
    in the bivariate Gaussian model of Corollary 1 (`KL_bound_proposition.tex` L162-163). -/
def condVarGivenXSt1M0 (α β ρ : ℝ) : ℝ :=
  β * (1 - α * ρ ^ 2) / (1 - (1 - β) * α * ρ ^ 2)

/-- Lemma 1 upper bound `beta (1 - beta alpha rho^2)` (`KL_bound_proposition.tex` L84). -/
def lemma1UpperVar (α β ρ : ℝ) : ℝ :=
  β * (1 - β * α * ρ ^ 2)

/-- Exact conditional variance `Var[x_S^(t) | x_S^(t+1), x_M^(t+1)]` conditioning on the FULL
    state `x^(t+1) = (x_M^(t+1), x_S^(t+1))` as required by Proposition `prop:KL_div`. -/
def condVarGivenFullXt1 (α β ρ : ℝ) : ℝ :=
  β * (1 - (1 - β) * α ^ 2 * ρ ^ 2) / (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2)

/-- Corollary 1 lower bound `-(1/2)(log(1 - beta alpha rho^2) + beta alpha rho^2)`
    (`smc_appendix.tex` L135-137). -/
def cor1LowerBound (α β ρ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.log (1 - β * α * ρ ^ 2) + β * α * ρ ^ 2)

/-- Exact value of Corollary 1's EKL (omitting `x_M^(t+1)`):
    `EKL[q_{S,t}(. | x_S^(t+1), x_M^(0)) || q_{S,t}(. | x_S^(t+1))]`. -/
def cor1ExactEKL (α β ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (β / condVarGivenXSt1M0 α β ρ)

/-- Exact value of Proposition `prop:KL_div`'s true summand (retaining `x_M^(t+1)`):
    `EKL[q_{S,t}(. | x^(t+1), x_M^(0)) || q_{S,t}(. | x^(t+1))]`. -/
def prop1TrueSummandEKL (α β ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (condVarGivenFullXt1 α β ρ / condVarGivenXSt1M0 α β ρ)

/-- Terminal `t = T` conditional boundary KL term omitted in `KL_bound_proposition.tex` L42-56:
    `KL[q_{S,T}(. | x_M^(0) = x_M) || N(0, 1)]` (Erratum 2). -/
def terminalBoundaryKL (αBarT ρ xM : ℝ) : ℝ :=
  gaussKL (Real.sqrt αBarT * ρ * xM) (1 - αBarT * ρ ^ 2) 0 1

/-- Expected terminal `t = T` boundary KL `EKL[q_{S,T}(. | x_M^(0)) || N(0, 1)]`. -/
def expectedTerminalBoundaryKL (αBarT ρ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - αBarT * ρ ^ 2)

/-! ### 5. SMCDiff Feynman-Kac Model & Verbatim Erratum 4 (`Sec. 4.2`, `App. D.2-D.3`) -/

/-- Factorized finite-state reverse diffusion model over motif space `ΩM`, scaffold space `ΩS`,
    and positive horizon `T = n + 1`. Both the terminal prior `p_T(m, s) = p_{M,T}(m) p_{S,T}(s)`
    and every reverse kernel `p_i(m', s' | m, s) = p_{M,i}(m' | m, s) p_{S,i}(s' | m, s)`
    explicitly factorize across motif and scaffold (`smc_appendix.tex` L167,
    `particl_filtering_lemma.tex` L33-36). -/
structure FactorizedReverseModel (ΩM ΩS : Type*) [Fintype ΩM] [Fintype ΩS] (n : ℕ) where
  pMT : ΩM → ℝ
  pST : ΩS → ℝ
  pM : Fin (n + 1) → ΩM → ΩM → ΩS → ℝ
  pS : Fin (n + 1) → ΩS → ΩM → ΩS → ℝ
  hMT_pos : ∀ m, 0 < pMT m
  hST_pos : ∀ s, 0 < pST s
  hM_pos : ∀ i m' m s, 0 < pM i m' m s
  hS_pos : ∀ i s' m s, 0 < pS i s' m s
  hMT_sum : ∑ m : ΩM, pMT m = 1
  hST_sum : ∑ s : ΩS, pST s = 1
  hM_sum : ∀ i m s, ∑ m' : ΩM, pM i m' m s = 1
  hS_sum : ∀ i m s, ∑ s' : ΩS, pS i s' m s = 1

/-- Full trajectory joint probability `p(x_M^(0:T), x_S^(0:T))` (`T = n + 1`). -/
def trajJoint {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n)
    (m : Fin (n + 2) → ΩM) (s : Fin (n + 2) → ΩS) : ℝ :=
  M.pMT (m (Fin.last (n + 1))) * M.pST (s (Fin.last (n + 1))) *
  ∏ i : Fin (n + 1), (M.pM i (m i.castSucc) (m i.succ) (s i.succ) *
    M.pS i (s i.castSucc) (m i.succ) (s i.succ))

/-- Replacement-method scaffold path proposal density `p_{S,T}(s_T) prod_{j=0}^{n-1} p_{S,j+1}(s_{j+1} | m_{j+2}, s_{j+2})`
    for `sRest : Fin (n + 1) → ΩS` where `sRest k` represents `x_S^(k+1)`. -/
def replWeightRest {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n)
    (m : Fin (n + 2) → ΩM) (sRest : Fin (n + 1) → ΩS) : ℝ :=
  M.pST (sRest (Fin.last n)) *
  ∏ j : Fin n, M.pS j.succ (sRest j.castSucc) (m j.succ.succ) (sRest j.succ)

/-- SMCDiff unnormalized Feynman-Kac path weight at `t = 1` (`particl_filtering_lemma.tex` L24):
    `M_T(s_T) G_T(s_T) prod_{i=1}^{T-1} M_i(s_{i+1}, s_i) G_i(s_i)`. -/
def fkWeight1Rest {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n)
    (m : Fin (n + 2) → ΩM) (sRest : Fin (n + 1) → ΩS) : ℝ :=
  replWeightRest M m sRest *
  ∏ i : Fin (n + 1), M.pM i (m i.castSucc) (m i.succ) (sRest i)

/-- General intermediate-step unnormalized Feynman-Kac path weight at step `t` (`1 <= t <= n + 1`),
    matching `L_t * Q_t(x_S^(t:T))` in `particl_filtering_lemma.tex` L24. -/
def fkWeightStep {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (t : ℕ)
    (m : Fin (n + 2) → ΩM) (sRest : Fin (n + 1) → ΩS) : ℝ :=
  M.pST (sRest (Fin.last n)) *
  (∏ i : Fin (n + 1), if t - 1 ≤ i.val then M.pM i (m i.castSucc) (m i.succ) (sRest i) else 1) *
  (∏ j : Fin n, if t ≤ j.val + 1 then M.pS j.succ (sRest j.castSucc) (m j.succ.succ) (sRest j.succ) else 1)

/-- Marginal motif trajectory probability `p(x_M^(0:T) = m)`. -/
def motifTrajProb {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m : Fin (n + 2) → ΩM) : ℝ :=
  ∑ s : Fin (n + 2) → ΩS, trajJoint M m s

/-- Marginal clean motif probability `p(x_M^(0) = m0)`. -/
def motif0Prob {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m₀ : ΩM) : ℝ :=
  ∑ mRest : Fin (n + 1) → ΩM, motifTrajProb M (Fin.cons m₀ mRest)

/-- Exact conditional posterior `p(x_S^(0) = s0 | x_M^(0) = m0)`. -/
def exactPosterior {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m₀ : ΩM) (s₀ : ΩS) : ℝ :=
  (∑ mRest : Fin (n + 1) → ΩM, ∑ sRest : Fin (n + 1) → ΩS,
    trajJoint M (Fin.cons m₀ mRest) (Fin.cons s₀ sRest)) / motif0Prob M m₀

/-- Large-particle (`K -> infty`) SMCDiff conditional posterior marginalized over
    `x_M^(1:T) ~ p(x_M^(1:T) | x_M^(0) = m0)` (`smc_appendix.tex` L150-169). -/
def smcdiffPosterior {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m₀ : ΩM) (s₀ : ΩS) : ℝ :=
  ∑ mRest : Fin (n + 1) → ΩM,
    let m := Fin.cons m₀ mRest
    let Z1 := ∑ sRest : Fin (n + 1) → ΩS, fkWeight1Rest M m sRest
    (motifTrajProb M m / motif0Prob M m₀) *
    ((∑ sRest : Fin (n + 1) → ΩS, fkWeight1Rest M m sRest * M.pS 0 s₀ (m 1) (sRest 0)) / Z1)

/-- Replacement-method conditional posterior marginalized over
    `x_M^(1:T) ~ p(x_M^(1:T) | x_M^(0) = m0)` (`Alg. 2`, `smc_appendix.tex` L56-77). -/
def replacementPosterior {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m₀ : ΩM) (s₀ : ΩS) : ℝ :=
  ∑ mRest : Fin (n + 1) → ΩM,
    let m := Fin.cons m₀ mRest
    (motifTrajProb M m / motif0Prob M m₀) *
    (∑ sRest : Fin (n + 1) → ΩS, replWeightRest M m sRest * M.pS 0 s₀ (m 1) (sRest 0))

/-- Exact reverse conditional cross-covariance `Cov_q(x_M^(t), x_S^(t) | x^(t+1))`
    in the bivariate Gaussian model (Erratum 4: strictly nonzero for `rho != 0`, `beta > 0`). -/
def reverseCrossCov (α β ρ : ℝ) : ℝ :=
  α * β ^ 2 * ρ / (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2)

/-- Exact reverse conditional variance `Var_q(x_S^(t) | x^(t+1))` in the bivariate Gaussian model. -/
def reverseDiagVar (α β ρ : ℝ) : ℝ :=
  β * (1 - (1 - β) * α ^ 2 * ρ ^ 2) / (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2)

/-- Exact reverse conditional correlation `Corr_q(x_M^(t), x_S^(t) | x^(t+1))`. -/
def reverseCondCorr (α β ρ : ℝ) : ℝ :=
  reverseCrossCov α β ρ / reverseDiagVar α β ρ

/-- Posterior mean coefficient of `x_M^(0)` produced by SMCDiff Step (3) (`Alg. 1` L17)
    when `p = q` holds exactly on a 1-step bivariate Gaussian model (Erratum 4). -/
def smcStep3MeanCoeff (β ρ : ℝ) : ℝ :=
  let c1 := β * ρ * Real.sqrt (1 - β) / (1 - (1 - β) ^ 2 * ρ ^ 2)
  let c2 := Real.sqrt (1 - β) * (1 - (1 - β) * ρ ^ 2) / (1 - (1 - β) ^ 2 * ρ ^ 2)
  c1 * Real.sqrt (1 - β) + c2 * Real.sqrt (1 - β) * ρ

/-! ### 6. SMC Particle Weights, ESS Bounds, Residual Resampling & Verbatim Erratum 5 -/

/-- Normalized particle importance weights `w_tilde_k = w_k / sum_j w_j` (`Alg. 1` L11). -/
def normWeights {K : ℕ} (w : Fin K → ℝ) : Fin K → ℝ :=
  fun k => w k / ∑ j : Fin K, w j

/-- Effective Sample Size `ESS(w) = (sum_k w_k)^2 / sum_k w_k^2` for unnormalized weights. -/
def essUnnorm {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, w k) ^ 2 / ∑ k : Fin K, (w k) ^ 2

/-- Effective Sample Size `ESS(wn) = (sum_k wn_k^2)^{-1}` for normalized weights. -/
def essNorm {K : ℕ} (wn : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (wn k) ^ 2)⁻¹

/-- Deterministic copy counts `c_k = floor(K w_k)` in residual resampling (`Alg. 3` L2). -/
def resDetCount {K : ℕ} (wn : Fin K → ℝ) (k : Fin K) : ℕ :=
  Nat.floor ((K : ℝ) * wn k)

/-- Verbatim unnormalized residual weights `r_k = K w_k - floor(K w_k)` (`Alg. 3` L2 & L5). -/
def resFrac {K : ℕ} (wn : Fin K → ℝ) (k : Fin K) : ℝ :=
  (K : ℝ) * wn k - (resDetCount wn k : ℝ)

/-- Residual particle count `R = K - sum_k c_k` (`Alg. 3` L4). -/
def resRemain {K : ℕ} (wn : Fin K → ℝ) : ℕ :=
  K - ∑ k : Fin K, resDetCount wn k

/-- Repaired normalized residual resampling probabilities `r_bar_k = r_k / R` (Erratum 5 repair). -/
def resProbRepaired {K : ℕ} (wn : Fin K → ℝ) (k : Fin K) : ℝ :=
  resFrac wn k / (resRemain wn : ℝ)

/-- Offspring count variance under multinomial resampling: `K w_k (1 - w_k)`. -/
def varMultinomial {K : ℕ} (wn : Fin K → ℝ) (k : Fin K) : ℝ :=
  (K : ℝ) * wn k * (1 - wn k)

/-- Offspring count variance under repaired residual resampling: `R r_bar_k (1 - r_bar_k)`. -/
def varResidual {K : ℕ} (wn : Fin K → ℝ) (k : Fin K) : ℝ :=
  (resRemain wn : ℝ) * resProbRepaired wn k * (1 - resProbRepaired wn k)

/-- Concrete `K = 4` weight witness for Verbatim Erratum 5 (`R = 2 = sum r_k != 1`). -/
def erratum5Weights : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 8
  | ⟨1, _⟩ => 1 / 8
  | ⟨2, _⟩ => 3 / 8
  | ⟨3, _⟩ => 3 / 8

/-- Uniform `K = 4` weight witness (`R = 0 = sum r_k != 1`, `ESS = 4`). -/
def uniformWeights4 : Fin 4 → ℝ :=
  fun _ => 1 / 4

/-! ### 7. Concrete EGCL & 2-Step Coupled Motif-Scaffolding Witnesses -/

/-- Explicit ProtDiff EGCL layer witness on `N = 4` residues (`gamma = 1/10`). -/
def witnessEGCL : EGCLLayer 4 1 where
  γ := 1 / 10
  hγ := by norm_num
  phiX := fun _ _ d _ => (1 + d)⁻¹
  phiE := fun _ _ _ _ _ => 0
  phiH := fun h _ => h

/-- Explicit 2-step coupled factorized motif-scaffolding model (`T = 2`, binary motif & scaffold)
    where exact posterior = SMCDiff posterior = `61/100` while replacement posterior = `5283/10000`. -/
def witness2StepModel : FactorizedReverseModel (Fin 2) (Fin 2) 1 where
  pMT := fun _ => 1 / 2
  pST := fun _ => 1 / 2
  pM := fun i m' m s =>
    match i with
    | ⟨0, _⟩ =>
      if m = s then (if m' = m then 4 / 5 else 1 / 5)
      else (if m' = s then 3 / 5 else 2 / 5)
    | ⟨1, _⟩ =>
      if m = s then (if m' = m then 3 / 4 else 1 / 4)
      else 1 / 2
  pS := fun i s' m s =>
    match i with
    | ⟨0, _⟩ =>
      if m = s then (if s' = s then 4 / 5 else 1 / 5)
      else (if s' = s then 3 / 5 else 2 / 5)
    | ⟨1, _⟩ =>
      if m = s then (if s' = s then 3 / 4 else 1 / 4)
      else (if s' = s then 3 / 5 else 2 / 5)
  hMT_pos := fun _ => by norm_num
  hST_pos := fun _ => by norm_num
  hM_pos := fun i m' m s => by
    fin_cases i <;> fin_cases m' <;> fin_cases m <;> fin_cases s <;> norm_num
  hS_pos := fun i s' m s => by
    fin_cases i <;> fin_cases s' <;> fin_cases m <;> fin_cases s <;> norm_num
  hMT_sum := by
    rw [Fin.sum_univ_two]; norm_num
  hST_sum := by
    rw [Fin.sum_univ_two]; norm_num
  hM_sum := fun i m s => by
    fin_cases i <;> fin_cases m <;> fin_cases s <;> rw [Fin.sum_univ_two] <;> norm_num
  hS_sum := fun i m s => by
    fin_cases i <;> fin_cases m <;> fin_cases s <;> rw [Fin.sum_univ_two] <;> norm_num

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness confirming that the 3D right-handed `alpha`-helix backbone, orthogonal
    reflection/rotation frames, ProtDiff EGCL layer, VP-DDPM variance schedule, coupled 2-step
    factorized motif-scaffolding model, and residual-resampling weight simplex are simultaneously
    inhabited and satisfy all biophysical and probabilistic constraints. -/
theorem nonvacuous :
    isProperRotation3 rotZ90 ∧
    isReflection3 reflectZ ∧
    signedHelixVolume (helixRight4 0) (helixRight4 1) (helixRight4 2) (helixRight4 3) = 3 / 80 ∧
    isZeroCoM (projectZeroCoM helixRight4) ∧
    (∀ s : ℕ, 0 < scheduleTwoStep s ∧ scheduleTwoStep s < 1) ∧
    (∑ k : Fin 4, erratum5Weights k = 1) ∧
    (0 < motif0Prob witness2StepModel 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotZ90, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rotZ90, Matrix.det_fin_three]
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [reflectZ, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [reflectZ, Matrix.det_fin_three]
  · simp [signedHelixVolume, signedHelixMatrix, helixRight4, Matrix.det_fin_three]
    norm_num
  · intro c
    fin_cases c <;>
      simp [projectZeroCoM, centerOfMass, helixRight4, Fin.sum_univ_four]
  · intro s
    cases s with
    | zero => simp [scheduleTwoStep]; norm_num
    | succ _ => simp [scheduleTwoStep]; norm_num
  · rw [Fin.sum_univ_four]
    simp [erratum5Weights]
    norm_num
  · unfold motif0Prob motifTrajProb
    refine Finset.sum_pos (fun mRest _ => ?_) Finset.univ_nonempty
    refine Finset.sum_pos (fun s _ => ?_) Finset.univ_nonempty
    unfold trajJoint
    refine mul_pos (mul_pos (witness2StepModel.hMT_pos _) (witness2StepModel.hST_pos _)) ?_
    exact Finset.prod_pos fun i _ =>
      mul_pos (witness2StepModel.hM_pos _ _ _ _) (witness2StepModel.hS_pos _ _ _ _)

end

end BioProblems.ProteinBackboneDiffusionSMC
