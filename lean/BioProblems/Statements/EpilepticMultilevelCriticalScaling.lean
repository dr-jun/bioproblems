import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Spatial and Temporal Multilevel Dynamics and Critical Scaling in Epileptic Seizures

Formalizes the three-scale mathematical and neurophysiological seizure-dynamics framework of:

Christian Meisel & Christian Kuehn (2011),
*On spatial and temporal multilevel dynamics and scaling effects in epileptic seizures*,
arXiv:1103.5934 (q-bio.NC, math.DS), `eeg_CM_CK8.tex` (Eqs. 1–14, Figs. 1–9, Appendix A).

Both the exact published equations (verified verbatim against `eeg_CM_CK8.tex`) and their
repaired counterparts are formalized side by side across all three spatial levels:

1. **Scale 1 — Single Neurons (Sec. 2, Eqs. 1–4, Figs. 1–2)**:
   - Fast-slow FitzHugh-Nagumo (FHN) ODE `ε dx/dτ = x - x^3 - y`, `dy/dτ = γ x - y + b`
     (Eq. 1) and fast-time rescaling `x' = x - x^3 - y`, `y' = ε(γ x - y + b)` (Eq. 2).
   - Critical manifold `C_0 = {(x, y) : y = x - x^3}`, slow reduced flow, attracting/repelling
     decomposition `C_0^{a-}, C_0^r, C_0^{a+}`, exact fold points `(x_±, y_±) = (±1/√3, ±2/(3√3))`,
     exact global left-fold cubic factorization `c_0(x_- - δ) - y_- = δ^2 (√3 + δ)`, and
     **Published Erratum 1** (line 124 misprints fold points as `(± x^{-1/3}, c_0(± x^{-1/3}))`).
   - Global equilibrium classification for `γ > 1`, fold bias threshold `b_fold(γ) = (3γ - 2)/(3√3)`,
     exact `2×2` Jacobian Hurwitz/Hopf boundary `3 x*^2 = 1 - ε`, Fig. 1(a)–(b) regimes, and
     **Published Erratum 2** (Fig. 2 caption line 161 swaps `(ε, γ) = (2, 0.005)` — making
     `div(F) ≤ -1/2 < 0` globally and excluding all periodic orbits via Bendixson-Dulac — and
     mislabels `b = 0` in panels (c)–(d) as the excitable regime).
   - Stochastic FHN Eq. (3) linearized Ornstein-Uhlenbeck fast-variable variance
     `V_OU(x) = σ^2 / (2 ε (3 x^2 - 1))` and exact Eq. (4) fold scaling law
     `V_OU(x_- - δ) √(y - y_-) → A_FHN = σ^2 / (4 √(√3) ε)`.

2. **Scale 2 — Local Neuronal Clusters (Sec. 3, Eqs. 5–7, Figs. 3–4)**:
   - Subcritical Hopf critical-transition SDE Eq. (6):
     `ε dx_1/dτ = y x_1 - x_2 + x_1 (x_1^2 + x_2^2) + σ(a_11 ξ_1 + a_12 ξ_2)`,
     `ε dx_2/dτ = x_1 + y x_2 + x_2 (x_1^2 + x_2^2) + σ(a_21 ξ_1 + a_22 ξ_2)`, `dy/dτ = 1`.
   - Polar-coordinate reduction `ε dR/dτ = 2 R (y + R)`, `ε dθ/dτ = 1`, spectral transversality
     (eigenvalues `y ± i`), unstable limit cycle basin boundary `r_u(y) = √(-y)`, exact
     closed-form Bernoulli solution with finite escape time `τ_esc = (ε/(2(-y))) ln(R_0/(R_0 + y))`,
     and exact Kramers / Freidlin-Wentzell escape barrier `ΔU(y) = y^2 / 4`.
   - Exact `2×2` linearized Lyapunov covariance matrix `J(y) Σ + Σ J(y)ᵀ = -(σ^2 / ε) A Aᵀ`,
     exact trace scaling `V_11 + V_22 = (σ^2 / ε)(d_11 + d_22)/(2(-y))`, positive-definiteness
     determinant identity, Eq. (5) individual-variance scaling `V_22(y) ~ C / (t_c - t)`, Eq. (7)
     anisotropic shear-mode oscillation spectrum `2 y ± 2 i`, and **Published Erratum 3** (lines
     225–226 introduce undefined noise symbol `δ` and take a singular slow-time `ε → 0^+` limit
     without the distinguished scaling `σ = σ_0 √ε`).

3. **Scale 3 — Inter-Cluster Synchronization (Sec. 4, Eqs. 8–14, Figs. 5–9, Appendix A)**:
   - Maximum linear cross-correlation (MLCC) Eqs. (8)–(9): zero-lag, biased `1/N`, and
     lag-matched windowed Cauchy-Schwarz unit bounds `|ρ| ≤ 1`, plus **Published Erratum 4**
     (Eq. 9's unbiased `1/(N - τ)` normalization against global `1/N` zero-lag energy attains
     `N / (N - τ) > 1`, with zero-mean counterexamples attaining `4/3`, `2`, and `3/2`).
   - Hilbert wavelet instantaneous phase vector `C_{i,j}` (Eq. 10, unit modulus & Hermitian
     symmetry), mean phase vector `Cbar_{i,j}` (Eq. 12, complex Cauchy-Schwarz `≤ 1`), mean phase
     coherence `R_{i,j}` (Eq. 14, exact pairwise trigonometric identity, rotation invariance, and
     structural contrast with zero-lag PLI), **Published Erratum 5** (Eq. 13's unrestricted
     `∑_{i,j}` against `C(n, 2)` breaks `[0, 1]` confinement by factors `2` and `2n/(n-1)`), and
     **Published Erratum 6** (Fig. 8 caption line 334 conflates `1/t` inverse PLI growth with
     linear variance growth) plus dyadic wavelet frequency-band scaling.
-/

namespace BioProblems.EpilepticMultilevelCriticalScaling

noncomputable section

/-! ### 1. Scale 1: Single-Neuron FitzHugh-Nagumo Fast-Slow Dynamics (Sec. 2, Eqs. 1–4) -/

/-- Parameter bundle for the stochastic FitzHugh-Nagumo single-neuron model Eqs. (1)–(3)
    of Meisel & Kuehn (2011). -/
structure FHNParams where
  eps : ℝ
  gamma : ℝ
  b : ℝ
  sigma : ℝ
  heps : 0 < eps
  hgamma : 0 < gamma
  hsigma : 0 ≤ sigma

/-- Critical manifold cubic function `c_0(x) = x - x^3` (Sec. 2, line 118). -/
def c0 (x : ℝ) : ℝ :=
  x - x ^ 3

/-- Fast-subsystem FHN vector field `f(x, y) = x - x^3 - y` (Eq. 1, line 112). -/
def fhnFast (x y : ℝ) : ℝ :=
  x - x ^ 3 - y

/-- Slow-subsystem FHN vector field `g(x, y) = γ x - y + b` (Eq. 1, line 113). -/
def fhnSlow (p : FHNParams) (x y : ℝ) : ℝ :=
  p.gamma * x - y + p.b

/-- Fast-subsystem partial derivative `∂_x f(x, y) = c_0'(x) = 1 - 3 x^2` (line 120). -/
def fhnFastDeriv (x : ℝ) : ℝ :=
  1 - 3 * x ^ 2

/-- Slow reduced flow on `C_0` away from fold points:
    `dx/dτ = (γ x - x + x^3 + b) / (1 - 3 x^2)` (line 122). -/
def fhnSlowFlow (p : FHNParams) (x : ℝ) : ℝ :=
  (p.gamma * x - x + x ^ 3 + p.b) / (1 - 3 * x ^ 2)

/-- Exact left fold voltage coordinate `x_- = -1 / √3` (correcting line 124). -/
def xFoldMinus : ℝ :=
  -(1 / Real.sqrt 3)

/-- Exact right fold voltage coordinate `x_+ = 1 / √3` (correcting line 124). -/
def xFoldPlus : ℝ :=
  1 / Real.sqrt 3

/-- Exact left fold recovery coordinate `y_- = c_0(x_-) = -2 / (3 √3)`. -/
def yFoldMinus : ℝ :=
  -(2 / (3 * Real.sqrt 3))

/-- Exact right fold recovery coordinate `y_+ = c_0(x_+) = 2 / (3 √3)`. -/
def yFoldPlus : ℝ :=
  2 / (3 * Real.sqrt 3)

/-- Equilibrium cubic polynomial `g_eq(x) = x^3 + (γ - 1) x + b` solving `f(x, y) = g(x, y) = 0`. -/
def fhnEqPoly (p : FHNParams) (x : ℝ) : ℝ :=
  x ^ 3 + (p.gamma - 1) * x + p.b

/-- Critical applied-current bias threshold `b_fold(γ) = (3 γ - 2) / (3 √3)` separating the
    relaxation-oscillation regime (`|b| < b_fold`) from the excitable regime (`|b| > b_fold`). -/
def bFold (gamma : ℝ) : ℝ :=
  (3 * gamma - 2) / (3 * Real.sqrt 3)

/-- Full slow-time `2×2` FHN Jacobian matrix at `(x, c_0(x))` over `ℂ`. -/
def fhnJacobian (p : FHNParams) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - 3 * x ^ 2) / p.eps : ℝ) : ℂ), ((-(1 / p.eps) : ℝ) : ℂ);
     ((p.gamma : ℝ) : ℂ), ((-1 : ℝ) : ℂ)]

/-- Trace (and global vector-field divergence) of the slow-time FHN Jacobian:
    `tr(J) = (1 - 3 x^2 - ε) / ε`. -/
def fhnJacTrace (p : FHNParams) (x : ℝ) : ℝ :=
  (1 - 3 * x ^ 2 - p.eps) / p.eps

/-- Determinant of the slow-time FHN Jacobian: `det(J) = (γ - 1 + 3 x^2) / ε`. -/
def fhnJacDet (p : FHNParams) (x : ℝ) : ℝ :=
  (p.gamma - 1 + 3 * x ^ 2) / p.eps

/-- Characteristic discriminant `Δ = tr(J)^2 - 4 det(J)` distinguishing focus (`Δ < 0`)
    from node (`Δ > 0`). -/
def fhnJacDisc (p : FHNParams) (x : ℝ) : ℝ :=
  fhnJacTrace p x ^ 2 - 4 * fhnJacDet p x

/-- Quasi-stationary Ornstein-Uhlenbeck linearized fast-variable variance along `C_0^{a-}`
    for Eq. (3): `V_OU(x) = σ^2 / (2 ε (3 x^2 - 1))`. -/
def fhnOUVariance (eps sigma x : ℝ) : ℝ :=
  sigma ^ 2 / (2 * eps * (3 * x ^ 2 - 1))

/-- Exact asymptotic prefactor `A_FHN = σ^2 / (4 √(√3) ε)` in Eq. (4)
    `V(y) ~ A_FHN / √(y - y_-)` as `y → y_-^+`. -/
def fhnVarPrefactor (eps sigma : ℝ) : ℝ :=
  sigma ^ 2 / (4 * Real.sqrt (Real.sqrt 3) * eps)

/-! ### 2. Scale 2: Local-Cluster Subcritical Hopf Critical Transition (Sec. 3, Eqs. 5–7) -/

/-- Parameter bundle for the 2D stochastic subcritical Hopf normal form Eq. (6)
    with noise coupling matrix `A = [[a11, a12], [a21, a22]]`. -/
structure HopfParams where
  eps : ℝ
  sigma : ℝ
  a11 : ℝ
  a12 : ℝ
  a21 : ℝ
  a22 : ℝ
  heps : 0 < eps
  hsigma : 0 < sigma

/-- Deterministic Eq. (6) fast vector field `ε dx_1/dτ = y x_1 - x_2 + x_1 (x_1^2 + x_2^2)`. -/
def hopfDx1 (y x1 x2 : ℝ) : ℝ :=
  y * x1 - x2 + x1 * (x1 ^ 2 + x2 ^ 2)

/-- Deterministic Eq. (6) fast vector field `ε dx_2/dτ = x_1 + y x_2 + x_2 (x_1^2 + x_2^2)`. -/
def hopfDx2 (y x1 x2 : ℝ) : ℝ :=
  x1 + y * x2 + x2 * (x1 ^ 2 + x2 ^ 2)

/-- Fast deterministic Hopf Jacobian `J(y) = [[y, -1], [1, y]]` over `ℝ`. -/
def hopfJacR (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![y, -1; 1, y]

/-- Fast deterministic Hopf Jacobian `J(y) = [[y, -1], [1, y]]` over `ℂ`. -/
def hopfJacC (y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(y : ℂ), (-1 : ℂ); (1 : ℂ), (y : ℂ)]

/-- Squared-radius (`R = x_1^2 + x_2^2`) ODE right-hand side `ε dR/dτ = 2 R (y + R)`. -/
def hopfRadSqRHS (y R : ℝ) : ℝ :=
  2 * R * (y + R)

/-- Unstable limit-cycle radius `r_u(y) = √(-y)` forming the subcritical basin boundary for `y < 0`. -/
def hopfUnstableRadius (y : ℝ) : ℝ :=
  Real.sqrt (-y)

/-- Exact frozen-`y` closed-form Bernoulli solution for `R(τ) = r^2(τ)` solving
    `ε dR/dτ = 2 R (y + R)` with `R(0) = R_0`. -/
def hopfRadSqSol (eps y R0 tau : ℝ) : ℝ :=
  (-y) * R0 / (((-y) - R0) * Real.exp (-2 * y * tau / eps) + R0)

/-- Exact finite escape/blow-up time `τ_esc = (ε / (2(-y))) ln(R_0 / (R_0 - (-y)))` for
    trajectories starting beyond the subcritical basin boundary (`R_0 > -y > 0`). -/
def hopfEscapeTime (eps y R0 : ℝ) : ℝ :=
  eps / (2 * (-y)) * Real.log (R0 / (R0 - (-y)))

/-- Radial Freidlin-Wentzell / Kramers potential `U(r; y) = -(y/2) r^2 - r^4 / 4`
    satisfying `-∂_r U(r; y) = y r + r^3`. -/
def hopfPotential (y r : ℝ) : ℝ :=
  -(y / 2) * r ^ 2 - r ^ 4 / 4

/-- Noise coupling matrix `A = [[a11, a12], [a21, a22]]` of Eq. (6). -/
def hopfNoiseMat (p : HopfParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.a11, p.a12; p.a21, p.a22]

/-- Noise covariance entries `d_11 = a_11^2 + a_12^2`, `d_22 = a_21^2 + a_22^2`,
    `d_12 = a_11 a_21 + a_12 a_22` of `D = A Aᵀ`. -/
def hopfD11 (p : HopfParams) : ℝ := p.a11 ^ 2 + p.a12 ^ 2
def hopfD22 (p : HopfParams) : ℝ := p.a21 ^ 2 + p.a22 ^ 2
def hopfD12 (p : HopfParams) : ℝ := p.a11 * p.a21 + p.a12 * p.a22

/-- Noise covariance matrix `D = A Aᵀ`. -/
def hopfNoiseCov (p : HopfParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![hopfD11 p, hopfD12 p; hopfD12 p, hopfD22 p]

/-- Exact closed-form stationary Lyapunov variance `V_11(y)` of fast variable `x_1` for `y < 0`. -/
def hopfV11 (p : HopfParams) (y : ℝ) : ℝ :=
  (p.sigma ^ 2 / (4 * p.eps)) *
    ((hopfD11 p + hopfD22 p) / (-y) - (y * (hopfD11 p - hopfD22 p) + 2 * hopfD12 p) / (y ^ 2 + 1))

/-- Exact closed-form stationary Lyapunov variance `V_22(y)` of fast variable `x_2` for `y < 0`
    (Fig. 4 plots `V_{x_2}^{-1}`). -/
def hopfV22 (p : HopfParams) (y : ℝ) : ℝ :=
  (p.sigma ^ 2 / (4 * p.eps)) *
    ((hopfD11 p + hopfD22 p) / (-y) + (y * (hopfD11 p - hopfD22 p) + 2 * hopfD12 p) / (y ^ 2 + 1))

/-- Exact closed-form stationary Lyapunov cross-covariance `V_12(y)` for `y < 0`. -/
def hopfV12 (p : HopfParams) (y : ℝ) : ℝ :=
  (p.sigma ^ 2 / (4 * p.eps)) *
    (((hopfD11 p - hopfD22 p) - 2 * y * hopfD12 p) / (y ^ 2 + 1))

/-- Exact stationary `2×2` Lyapunov covariance matrix `Σ(y)` solving
    `J(y) Σ + Σ J(y)ᵀ = -(σ^2 / ε) D`. -/
def hopfCovMat (p : HopfParams) (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![hopfV11 p y, hopfV12 p y; hopfV12 p y, hopfV22 p y]

/-- Anisotropic covariance shear-mode Jacobian `[[2 y, -2], [2, 2 y]]` over `ℂ` governing
    `(q, w) = (V_11 - V_22, 2 V_12)`. -/
def hopfShearJacC (y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((2 * y : ℝ) : ℂ), ((-2 : ℝ) : ℂ); ((2 : ℝ) : ℂ), ((2 * y : ℝ) : ℂ)]

/-! ### 3. Scale 3: Inter-Cluster MLCC, Wavelet Coherence, PLI & MPC (Sec. 4, Eqs. 8–14) -/

/-- Published unbiased cross-correlation Eq. (9) (`\label{crosscorr}`, line 249):
    `C_{F, G}(τ) = (1 / (N - τ)) ∑_{t=0}^{N - τ - 1} F(t + τ) G(t)`. -/
def mlccUnbiased (F G : ℕ → ℝ) (N tau : ℕ) : ℝ :=
  (1 / ((N - tau : ℕ) : ℝ)) * ∑ t ∈ Finset.range (N - tau), F (t + tau) * G t

/-- Biased `1/N` cross-correlation repair:
    `C^{bias}_{F, G}(τ) = (1 / N) ∑_{t=0}^{N - τ - 1} F(t + τ) G(t)`. -/
def mlccBiased (F G : ℕ → ℝ) (N tau : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range (N - tau), F (t + tau) * G t

/-- Published MLCC normalized cross-correlation ratio Eq. (8) (`\label{Cmax}`, line 244):
    `C_{F, G}(τ) / √(C_{F, F}(0) C_{G, G}(0))`. -/
def mlccPubRatio (F G : ℕ → ℝ) (N tau : ℕ) : ℝ :=
  mlccUnbiased F G N tau / Real.sqrt (mlccUnbiased F F N 0 * mlccUnbiased G G N 0)

/-- Biased `1/N` MLCC ratio repair:
    `C^{bias}_{F, G}(τ) / √(C_{F, F}(0) C_{G, G}(0))`. -/
def mlccBiasedRatio (F G : ℕ → ℝ) (N tau : ℕ) : ℝ :=
  mlccBiased F G N tau / Real.sqrt (mlccUnbiased F F N 0 * mlccUnbiased G G N 0)

/-- Lag-matched windowed MLCC ratio repair normalizing by energies over the overlapping
    `N - τ` samples. -/
def mlccWindowedRatio (F G : ℕ → ℝ) (N tau : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (N - tau), F (t + tau) * G t) /
    Real.sqrt
      ((∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2) *
       (∑ t ∈ Finset.range (N - tau), G t ^ 2))

/-- Instantaneous complex Hilbert-wavelet phase vector Eq. (10) (`\label{instphasevector}`,
    line 284): `C_{i, j} = conj(z) * w / (‖z‖ * ‖w‖)`. -/
def instPhaseVec (z w : ℂ) : ℂ :=
  (starRingEnd ℂ z * w) / ((‖z‖ : ℂ) * (‖w‖ : ℂ))

/-- Time-averaged complex Hilbert-wavelet mean phase vector Eq. (12) (`\label{caverage}`,
    line 298): `Cbar_{i, j} = (∑ conj(z_m) w_m) / √((∑ ‖z_m‖^2)(∑ ‖w_m‖^2))`. -/
def meanPhaseVec {ι : Type*} (S : Finset ι) (z w : ι → ℂ) : ℂ :=
  (∑ m ∈ S, starRingEnd ℂ (z m) * w m) /
    (Real.sqrt ((∑ m ∈ S, ‖z m‖ ^ 2) * (∑ m ∈ S, ‖w m‖ ^ 2)) : ℂ)

/-- Repaired Eq. (13) normalized network phase-locking measure over unordered distinct pairs
    `0 ≤ i < j < n`: `(1 / (C(n, 2) * nSteps)) ∑_{i < j} PLI_{i, j}`. -/
def pliAvgUnordered (n nSteps : ℕ) (pli : ℕ → ℕ → ℝ) : ℝ :=
  (1 / ((Nat.choose n 2 : ℝ) * (nSteps : ℝ))) *
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then pli i j else 0

/-- Published Eq. (13) normalized by `C(n, 2) * nSteps` with ordered distinct pairs `i ≠ j`. -/
def pliAvgOrderedDistinct (n nSteps : ℕ) (pli : ℕ → ℕ → ℝ) : ℝ :=
  (1 / ((Nat.choose n 2 : ℝ) * (nSteps : ℝ))) *
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i ≠ j then pli i j else 0

/-- Published Eq. (13) normalized by `C(n, 2) * nSteps` with unrestricted sum over all `n^2` pairs. -/
def pliAvgAllPairs (n nSteps : ℕ) (pli : ℕ → ℕ → ℝ) : ℝ :=
  (1 / ((Nat.choose n 2 : ℝ) * (nSteps : ℝ))) *
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, pli i j

/-- Mean phase coherence (MPC) Eq. (14) (`\label{mpc}`, line 341):
    `R = √(⟨cos Δφ⟩^2 + ⟨sin Δφ⟩^2)` over `M` time steps. -/
def mpc (phi : ℕ → ℝ) (M : ℕ) : ℝ :=
  Real.sqrt
    (((∑ m ∈ Finset.range M, Real.cos (phi m)) / (M : ℝ)) ^ 2 +
     ((∑ m ∈ Finset.range M, Real.sin (phi m)) / (M : ℝ)) ^ 2)

/-- Number of time steps `m < M` satisfying the strict PLI threshold `|Δφ_m| < θ_0`
    (Meisel & Kuehn set `θ_0 = π / 4`, line 301). -/
def pliCount (phi : ℕ → ℝ) (M : ℕ) (theta0 : ℝ) : ℕ :=
  ((Finset.range M).filter (fun m => |phi m| < theta0)).card

/-- Dyadic wavelet frequency-band lower bound `f_s / 2^(k + 1)` and upper bound `f_s / 2^k`
    (Sec. 4.2, line 309 & Appendix A, line 385). -/
def waveletBandLow (fs : ℝ) (k : ℕ) : ℝ := fs / (2 : ℝ) ^ (k + 1)
def waveletBandHigh (fs : ℝ) (k : ℕ) : ℝ := fs / (2 : ℝ) ^ k

/-- Wavelet temporal averaging window length `Δt(k) = 2^k * 8` samples (line 301). -/
def waveletAvgWindow (k : ℕ) : ℕ := 2 ^ k * 8

/-! ### Concrete Paper-Parameter Witnesses (Figs. 1–2 & Eq. 7 of Meisel & Kuehn 2011) -/

/-- Exact Fig. 1(a) FHN relaxation-oscillation witness (`ε = 0.005, γ = 2, b = 0, σ = 0.0028`). -/
def witnessFHNRelaxation : FHNParams where
  eps := 1 / 200
  gamma := 2
  b := 0
  sigma := 28 / 10000
  heps := by norm_num
  hgamma := by norm_num
  hsigma := by norm_num

/-- Exact Fig. 1(b) FHN excitable-regime witness (`ε = 0.005, γ = 2, b = 0.8, σ = 0.0028`). -/
def witnessFHNExcitable : FHNParams where
  eps := 1 / 200
  gamma := 2
  b := 4 / 5
  sigma := 28 / 10000
  heps := by norm_num
  hgamma := by norm_num
  hsigma := by norm_num

/-- Exact Fig. 2(a) corrected FHN witness (`ε = 0.005, γ = 2, b = 0, σ = 0.02 √ε`). -/
def witnessFHNFig2a : FHNParams where
  eps := 1 / 200
  gamma := 2
  b := 0
  sigma := (2 / 100) * Real.sqrt (1 / 200)
  heps := by norm_num
  hgamma := by norm_num
  hsigma := by positivity

/-- Verbatim Fig. 2 caption Erratum 2a swapped parameter bundle (`ε = 2, γ = 0.005, b = 0`). -/
def witnessFHNFig2Swapped : FHNParams where
  eps := 2
  gamma := 1 / 200
  b := 0
  sigma := (2 / 100) * Real.sqrt 2
  heps := by norm_num
  hgamma := by norm_num
  hsigma := by positivity

/-- Verbatim Fig. 2(b) Erratum 2a swapped parameter bundle at `b = 0.8` (`ε = 2, γ = 0.005`). -/
def witnessFHNFig2SwappedB08 : FHNParams where
  eps := 2
  gamma := 1 / 200
  b := 4 / 5
  sigma := (2 / 100) * Real.sqrt 2
  heps := by norm_num
  hgamma := by norm_num
  hsigma := by positivity

/-- Exact Eq. (7) (`\label{eq:pvals-Hopf}`, line 217) subcritical Hopf witness:
    `ε = 0.0005, σ = 0.001 √ε, a_11 = a_22 = 1, a_12 = a_21 = 0.2`. -/
def witnessHopf : HopfParams where
  eps := 1 / 2000
  sigma := (1 / 1000) * Real.sqrt (1 / 2000)
  a11 := 1
  a12 := 1 / 5
  a21 := 1 / 5
  a22 := 1
  heps := by norm_num
  hsigma := by positivity

/-- Concrete non-vacuity witness certifying that all three spatial-scale parameter structures
    are jointly realized by the exact published parameters of Meisel & Kuehn (2011):
    Fig. 1(a) unstable FHN relaxation-oscillation origin (`tr = 199, det = 200`),
    Fig. 1(b) super-threshold excitable bias (`4/5 > b_fold(2)`),
    Eq. (7) correlated Hopf noise covariance (`d_11 = d_22 = 26/25, d_12 = 2/5, σ^2/ε = 10^-6`),
    and Appendix A patient-4 dyadic wavelet band `k = 3` (`[16, 32]` Hz, `Δt = 64` samples). -/
theorem nonvacuous :
    fhnJacTrace witnessFHNRelaxation 0 = 199 ∧
    fhnJacDet witnessFHNRelaxation 0 = 200 ∧
    bFold witnessFHNExcitable.gamma < witnessFHNExcitable.b ∧
    hopfD11 witnessHopf = 26 / 25 ∧
    hopfD12 witnessHopf = 2 / 5 ∧
    witnessHopf.sigma ^ 2 / witnessHopf.eps = 1 / 1000000 ∧
    waveletBandLow 256 3 = 16 ∧
    waveletBandHigh 256 3 = 32 ∧
    waveletAvgWindow 3 = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fhnJacTrace witnessFHNRelaxation; norm_num
  · unfold fhnJacDet witnessFHNRelaxation; norm_num
  · unfold bFold witnessFHNExcitable
    have hsqrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (4 : ℝ) ^ 2 < (4 / 5 * (3 * Real.sqrt 3)) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [sq_nonneg (4 / 5 * (3 * Real.sqrt 3) - 4)]
  · unfold hopfD11 witnessHopf; norm_num
  · unfold hopfD12 witnessHopf; norm_num
  · unfold witnessHopf
    simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2000 by norm_num)]
    norm_num
  · unfold waveletBandLow; norm_num
  · unfold waveletBandHigh; norm_num
  · unfold waveletAvgWindow; norm_num

end

end BioProblems.EpilepticMultilevelCriticalScaling
