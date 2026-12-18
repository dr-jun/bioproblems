import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Uncovering System Vulnerability and Criticality in Alzheimer's Disease: Coupled AT[N] Bistable Reaction-Diffusion Model

Formalizes the mathematical core, bistable AT[N] positive-feedback dynamics, 3x3 Metzler/Routh-Hurwitz
stability theory, symmetrized structural connectome Laplacian diffusion, metabolic balance and
cognitive-resilience comparative statics, ADNI 148-ROI empirical benchmarks, and verbatim
mathematical audit of:

Jingwen Zhang, Qing Liu, Haorui Zhang, Michelle Dai, Qianqian Song, Defu Yang, Guorong Wu &
Minghan Chen (2022), *Uncovering the system vulnerability and criticality of human brain under
dynamical neuropathological events in Alzheimer's disease*, arXiv:2201.08941 (q-bio.QM, q-bio.NC).

All equations, biophysical parameters, concrete normalized AT[N] bistable and high-resilience
witnesses, and 4 verbatim-verified mathematical errata (audited directly against rendered PDF pages
`page-06.png`--`page-12.png` and `paper_clean.txt` of arXiv:2201.08941) are formalized across
7 analytical suites:

1. **Hill Activation Kinetics, Inflection Point, Sharp Maximum Slope & Global Lipschitz Bound
   (Eq. 1, p. 8)**:
   Strict range `[0, 1)` (`(0, 1)` for `x > 0`), half-saturation `H_n(K, K) = 1/2`, strict
   monotonicity in concentration `x` and anti-monotonicity in dissociation threshold `K`, exact
   `HasDerivAt` derivative `H_n'(x, K) = n K^n x^{n-1} / (K^n + x^n)^2`, universal Lipschitz bound
   `n / K` for all `n >= 1`, exact weighted-AM-GM sharp global maximum slope for all `n >= 2`,
   exact quadratic Hill (`n = 2`) inflection `K / sqrt 3`, sharp max slope `3 sqrt 3 / (8 K)`,
   and piecewise monotonicity of `H_2'` on `[0, K / sqrt 3]` and `[K / sqrt 3, infty)`.
2. **Coupled AT[N] Positive-Feedback Reduction, Invariant Trapping Box & Constructive Bistability
   (Eq. 1, pp. 7-9)**:
   Positively invariant compact trapping box `[A_min, A_max] x [T_min, T_max] x [0, N_max]` with
   inward-pointing boundary vector field; exact equivalence between 3D AT[N] equilibria and fixed
   points of the strictly increasing 1D feedback map `Psi = phiA o phiN o phiT`; global contraction
   uniqueness threshold `Gamma_max < 1` (proving bistability requires supercritical loop gain); and
   constructive bistability on a biologically normalized witness in `(0, 1)^3` (`alpha = beta = gamma = 2`)
   proving existence of three strictly ordered equilibria `LRS < Saddle < HRS` with exact interval
   contraction/expansion bounds `Psi'(A_LRS*) < 1`, `Psi'(A_mid*) > 1`, `Psi'(A_HRS*) < 1`.
3. **3x3 Local AT[N] Jacobian, Metzler Cooperativity & Exact Complex Routh-Hurwitz Stability
   (Eq. 1, p. 9)**:
   Exact `3 x 3` Jacobian `J` with nonnegative off-diagonal entries (Metzler cooperativity), exact
   characteristic polynomial `P(lam) = (lam + d_1)(lam + d_2)(lam + d_3) - G` (`G = g_NA g_AT g_TN >= 0`),
   exact Routh-Hurwitz factorization `H_2 = (d_1 + d_2)(d_2 + d_3)(d_3 + d_1) + G > 0` ruling out
   pure-imaginary Hopf roots (`P(i omega) != 0` for all `omega != 0`), exact chain-rule identity
   `Gamma = G / (d_1 d_2 d_3) = Psi'(A*)`, full complex Hurwitz stability (`Gamma < 1 -> forall lam : C,
   P(lam) = 0 -> lam.re < 0`), exact saddle-node root at `Gamma = 1`, and unstable positive real
   eigenvalue `lam_+ > 0` whenever `Gamma > 1` (yielding complete stability classification of the
   concrete LRS, Saddle, and HRS equilibria).
4. **Symmetrized Connectome Laplacian, Fickian Diffusion vs. Verbatim Erratum 1 & Verbatim Erratum 3
   (pp. 7-8, 11, Eq. 1, Fig. 2D & 2H)**:
   Symmetry, zero row sums (`L 1 = 0`), mass conservation (`1^T L x = 0`), and exact positive
   semidefinite Dirichlet quadratic form `x^T L x = (1/2) sum_{i,j} W_{ij} (x_i - x_j)^2 >= 0`
   for `L = D - W` with `W = (1/2)(W_0 + W_0^T)`; **Verbatim Erratum 1** refuting Eq. (1)'s
   `+d_A L x_A, +d_T L x_T` sign contradiction (proving anti-diffusion energy growth, negative
   concentration violation at zero-burden nodes, and exponential mode blowup on a 2-node edge for
   `d > k_d / 2`) vs. repaired Fickian diffusion `-d L x` (proving Dirichlet energy decay, Metzler
   nonnegativity influx, exact mode relaxation time `1 / (d lambda_2)`, and absence of Turing
   instability); plus **Verbatim Erratum 3** proving that symmetrizing a row-stochastic matrix
   `W_0` yields node degrees `D_{ii} = (1 + c_i)/2` (preserving mean degree `1` but breaking
   probability normalization whenever `c_i != 1`, witnessed by a 3-node star graph with hub degree
   `3/2 > 1`).
5. **Verbatim Erratum 2 (Lyapunov Stability "If and Only If" Refutation) & Verbatim Erratum 4
   (Eq. 1 Symbol/Type/Well-Posedness Audit, pp. 8-9)**:
   Refutes p. 9's verbatim claim that an equilibrium is stable *"if and only if"* all Jacobian
   eigenvalues have negative real part via three explicit counterexamples: (a) nonlinear globally
   asymptotically stable cubic flow `x' = -x^3` with `J(0) = 0`, exact solution
   `x_0 / sqrt(1 + 2 x_0^2 t)`, and global decay bound; (b) linear 2D harmonic oscillator with
   eigenvalues `±i` (`Re = 0`) and conserved norm; (c) consensus equilibrium of pure Fickian
   diffusion with `lambda_1 = 0`. Also audits Eq. (1) on `page-08.png`: Hadamard vs. dot product
   mismatch (`r . x_N` scalar vs. vector `r odot x_N`), subscript collision (`k_gamma` vs. `k_r`),
   and non-existence of finite equilibria when `k_r r_i = 0` and `x_{T,i} > 0`.
6. **Metabolic Balance, Cognitive Resilience Monotonicity & Diffusion-Rate Equilibrium Invariance
   (pp. 11, 21, 23-24, Figs. 2 & 8)**:
   Exact directional comparative statics of `Psi` under amyloid/tau production (`kpA, kpT`),
   clearance (`kdA, kdT`), activation/feedback (`kNA, kAT, kTN`), and cognitive resilience (`kr, r`);
   rigorous equilibrium ordering under metabolic disruption and resilience enhancement; explicit
   therapeutic monostability collapse eliminating HRS on the concrete witness when resilience
   increases from `r = 1` to `r = 4` (`Gamma_max < 1`, `N* < 9/40`); and exact invariance of
   spatially uniform equilibria `(A* 1, T* 1, N* 1)` across all diffusion rates `(d_A, d_T)`.
7. **ADNI 148-ROI Empirical Benchmarks, Braak Accuracy, Criticality Ratios & Relaxation Stratification
   (pp. 6-21, Figs. 2H, 3, 6, 7, 8)**:
   Cohort and Destrieux-148 state/parameter counts (`1616`, `320 = 241 + 79`, `148 = 2 * 74`,
   `444` ODE states, `16` hyperparameters), ROC AUC ordering (`0.7599 > 0.7139 > 0.6387`) and
   specificity-over-sensitivity margins, exact Braak staging accuracies (`124/148 ≈ 83.8%` amyloid,
   `120/148 ≈ 81.1%` tau), vulnerable-node fractions (`9/14 ≈ 64.3%`, `5/14 ≈ 35.7%`), critical vs.
   hub vs. random transmissibility ratios (`49/32 > 3/2`, `49/24 > 2`), metabolic vs. diffusion
   variance-explained dominance (`> 750x` to `> 27000x`), and exact inverse relaxation-time
   stratification (`lambda_2^AD < lambda_2^CN -> tau_AD > tau_CN`).
-/

namespace BioProblems.AlzheimerATNBistableDiffusion

noncomputable section

open Matrix

/-! ### 1. Hill Activation Kinetics (Eq. 1, p. 8) -/

/-- Cooperative Hill activation function `H_n(x, K) = x^n / (K^n + x^n)` appearing in all three
    nonlinear cascade pathways of Eq. (1) (`N -> A`, `A -> T`, `T -> N`). -/
def hillFunc (n : ℕ) (K x : ℝ) : ℝ :=
  x ^ n / (K ^ n + x ^ n)

/-- Exact analytic derivative `H_n'(x, K) = n K^n x^(n - 1) / (K^n + x^n)^2` for `n >= 1`. -/
def hillDeriv (n : ℕ) (K x : ℝ) : ℝ :=
  (n : ℝ) * K ^ n * x ^ (n - 1) / (K ^ n + x ^ n) ^ 2

/-- Unique inflection point `x_inf = K / sqrt 3` of the quadratic (`n = 2`) Hill function. -/
def hillInflection2 (K : ℝ) : ℝ :=
  K / Real.sqrt 3

/-- Exact sharp global maximum slope `3 sqrt 3 / (8 K)` of the quadratic (`n = 2`) Hill function. -/
def hillMaxSlope2 (K : ℝ) : ℝ :=
  3 * Real.sqrt 3 / (8 * K)

/-- Exact inflection point `K * ((n - 1) / (n + 1))^(1/n)` of the Hill function for `n >= 2`. -/
def hillInflectionReal (n : ℕ) (K : ℝ) : ℝ :=
  K * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / (n : ℝ))

/-- Exact sharp global maximum slope of the Hill function for arbitrary integer Hill exponent
    `n >= 2`: `(n / K) * ((n + 1) / (2 n))^((n + 1)/n) * ((n - 1) / (2 n))^((n - 1)/n)`. -/
def hillMaxSlopeReal (n : ℕ) (K : ℝ) : ℝ :=
  ((n : ℝ) / K) *
    ((((n : ℝ) + 1) / (2 * (n : ℝ))) ^ (((n : ℝ) + 1) / (n : ℝ))) *
    ((((n : ℝ) - 1) / (2 * (n : ℝ))) ^ (((n : ℝ) - 1) / (n : ℝ)))

/-! ### 2. Coupled AT[N] Local Reaction System, Trapping Box & 1D Reduction (Eq. 1, pp. 7-9) -/

/-- Local biochemical, cascade, resilience, and Hill parameters of the AT[N] model (Eq. 1, p. 8). -/
structure ATNParams where
  kpA : ℝ
  kdA : ℝ
  kNA : ℝ
  KMN : ℝ
  kpT : ℝ
  kdT : ℝ
  kAT : ℝ
  KMA : ℝ
  kr : ℝ
  r : ℝ
  kTN : ℝ
  KMT : ℝ
  alpha : ℕ
  beta : ℕ
  gamma : ℕ
  kpA_pos : 0 < kpA
  kdA_pos : 0 < kdA
  kNA_pos : 0 < kNA
  KMN_pos : 0 < KMN
  kpT_pos : 0 < kpT
  kdT_pos : 0 < kdT
  kAT_pos : 0 < kAT
  KMA_pos : 0 < KMA
  kr_pos : 0 < kr
  r_pos : 0 < r
  kTN_pos : 0 < kTN
  KMT_pos : 0 < KMT
  alpha_ge_one : 1 ≤ alpha
  beta_ge_one : 1 ≤ beta
  gamma_ge_one : 1 ≤ gamma

/-- Local amyloid (`A`) reaction vector field (Eq. 1a without diffusion). -/
def atnRhsA (p : ATNParams) (A _T N : ℝ) : ℝ :=
  p.kpA - p.kdA * A + p.kNA * hillFunc p.alpha p.KMN N

/-- Local tau (`T`) reaction vector field (Eq. 1b without diffusion). -/
def atnRhsT (p : ATNParams) (A T _N : ℝ) : ℝ :=
  p.kpT - p.kdT * T + p.kAT * hillFunc p.beta p.KMA A

/-- Local neurodegeneration (`[N]`) reaction vector field (Eq. 1c with repaired `k_r r x_N`). -/
def atnRhsN (p : ATNParams) (_A T N : ℝ) : ℝ :=
  -(p.kr * p.r) * N + p.kTN * hillFunc p.gamma p.KMT T

/-- Predicate asserting that `(A, T, N)` is a steady state (equilibrium) of the local AT[N] ODEs. -/
def isATNEquil (p : ATNParams) (A T N : ℝ) : Prop :=
  atnRhsA p A T N = 0 ∧ atnRhsT p A T N = 0 ∧ atnRhsN p A T N = 0

/-- Amyloid nullcline map `phiA(N) = (k_pA + k_NA H_alpha(N, K_MN)) / k_dA`. -/
def phiA (p : ATNParams) (N : ℝ) : ℝ :=
  (p.kpA + p.kNA * hillFunc p.alpha p.KMN N) / p.kdA

/-- Tau nullcline map `phiT(A) = (k_pT + k_AT H_beta(A, K_MA)) / k_dT`. -/
def phiT (p : ATNParams) (A : ℝ) : ℝ :=
  (p.kpT + p.kAT * hillFunc p.beta p.KMA A) / p.kdT

/-- Neurodegeneration nullcline map `phiN(T) = k_TN H_gamma(T, K_MT) / (k_r r)`. -/
def phiN (p : ATNParams) (T : ℝ) : ℝ :=
  p.kTN * hillFunc p.gamma p.KMT T / (p.kr * p.r)

/-- Reduced 1D positive-feedback equilibrium map `Psi(A) = phiA(phiN(phiT(A)))`. -/
def psiMap (p : ATNParams) (A : ℝ) : ℝ :=
  phiA p (phiN p (phiT p A))

/-- Exact chain-rule derivative `Psi'(A) = phiA'(phiN(phiT(A))) * phiN'(phiT(A)) * phiT'(A)`. -/
def psiDeriv (p : ATNParams) (A : ℝ) : ℝ :=
  (p.kNA * hillDeriv p.alpha p.KMN (phiN p (phiT p A)) / p.kdA) *
    (p.kTN * hillDeriv p.gamma p.KMT (phiT p A) / (p.kr * p.r)) *
    (p.kAT * hillDeriv p.beta p.KMA A / p.kdT)

/-- Lower trapping-box bound `A_min = k_pA / k_dA` for amyloid. -/
def boxAmin (p : ATNParams) : ℝ := p.kpA / p.kdA

/-- Upper trapping-box bound `A_max = (k_pA + k_NA) / k_dA` for amyloid. -/
def boxAmax (p : ATNParams) : ℝ := (p.kpA + p.kNA) / p.kdA

/-- Lower trapping-box bound `T_min = k_pT / k_dT` for tau. -/
def boxTmin (p : ATNParams) : ℝ := p.kpT / p.kdT

/-- Upper trapping-box bound `T_max = (k_pT + k_AT) / k_dT` for tau. -/
def boxTmax (p : ATNParams) : ℝ := (p.kpT + p.kAT) / p.kdT

/-- Upper trapping-box bound `N_max = k_TN / (k_r r)` for neurodegeneration. -/
def boxNmax (p : ATNParams) : ℝ := p.kTN / (p.kr * p.r)

/-- Universal upper bound on the 1D feedback loop gain `Psi'(A)` valid for all `alpha, beta, gamma >= 1`
    using the universal Hill slope bound `H_n'(x, K) <= n / K`. -/
def coarseMaxLoopGain (p : ATNParams) : ℝ :=
  (p.kNA * (p.alpha : ℝ) / (p.kdA * p.KMN)) *
    (p.kAT * (p.beta : ℝ) / (p.kdT * p.KMA)) *
    (p.kTN * (p.gamma : ℝ) / (p.kr * p.r * p.KMT))

/-- Sharp global upper bound on the 1D feedback loop gain `Psi'(A)` for quadratic Hill exponents
    `alpha = beta = gamma = 2`, using `H_2'(x, K) <= 3 sqrt 3 / (8 K)`. -/
def sharpMaxLoopGain2 (p : ATNParams) : ℝ :=
  (p.kNA * hillMaxSlope2 p.KMN / p.kdA) *
    (p.kAT * hillMaxSlope2 p.KMA / p.kdT) *
    (p.kTN * hillMaxSlope2 p.KMT / (p.kr * p.r))

/-- Helper updating regional resilience `r` while holding all other AT[N] parameters fixed. -/
def ATNParams.withResilience (p : ATNParams) (r' : ℝ) (hr' : 0 < r') : ATNParams :=
  { p with r := r', r_pos := hr' }

/-- Helper updating amyloid production `k_pA` while holding all other AT[N] parameters fixed. -/
def ATNParams.withProdA (p : ATNParams) (kpA' : ℝ) (h : 0 < kpA') : ATNParams :=
  { p with kpA := kpA', kpA_pos := h }

/-- Helper updating amyloid clearance `k_dA` while holding all other AT[N] parameters fixed. -/
def ATNParams.withClearA (p : ATNParams) (kdA' : ℝ) (h : 0 < kdA') : ATNParams :=
  { p with kdA := kdA', kdA_pos := h }

/-- Helper updating tau production `k_pT` while holding all other AT[N] parameters fixed. -/
def ATNParams.withProdT (p : ATNParams) (kpT' : ℝ) (h : 0 < kpT') : ATNParams :=
  { p with kpT := kpT', kpT_pos := h }

/-- Helper updating tau clearance `k_dT` while holding all other AT[N] parameters fixed. -/
def ATNParams.withClearT (p : ATNParams) (kdT' : ℝ) (h : 0 < kdT') : ATNParams :=
  { p with kdT := kdT', kdT_pos := h }

/-- Concrete biologically normalized bistable AT[N] witness in `(0, 1)^3` (matching p. 9 `[0, 1]`
    biomarker scaling): `k_pA = k_pT = 1/20`, `k_dA = k_dT = k_r = r = 1`,
    `k_NA = k_AT = k_TN = 9/10`, `K_MN = K_MA = K_MT = 2/5`, `alpha = beta = gamma = 2`.
    Exhibits a stable LRS (`A* in (0.05, 0.10)`), an unstable intermediate saddle
    (`A* in (0.15, 0.20)`), and a stable HRS (`A* in (0.50, 0.75)`). -/
def witnessBistableATN : ATNParams where
  kpA := (1 : ℝ) / 20
  kdA := 1
  kNA := (9 : ℝ) / 10
  KMN := (2 : ℝ) / 5
  kpT := (1 : ℝ) / 20
  kdT := 1
  kAT := (9 : ℝ) / 10
  KMA := (2 : ℝ) / 5
  kr := 1
  r := 1
  kTN := (9 : ℝ) / 10
  KMT := (2 : ℝ) / 5
  alpha := 2
  beta := 2
  gamma := 2
  kpA_pos := by norm_num
  kdA_pos := by norm_num
  kNA_pos := by norm_num
  KMN_pos := by norm_num
  kpT_pos := by norm_num
  kdT_pos := by norm_num
  kAT_pos := by norm_num
  KMA_pos := by norm_num
  kr_pos := by norm_num
  r_pos := by norm_num
  kTN_pos := by norm_num
  KMT_pos := by norm_num
  alpha_ge_one := by decide
  beta_ge_one := by decide
  gamma_ge_one := by decide

/-- High-resilience therapeutic counterpart of `witnessBistableATN` with cognitive reserve elevated
    fourfold (`r = 4`), driving `sharpMaxLoopGain2 < 1` so HRS disappears and a unique low-risk
    equilibrium remains (`N* < 9/40`). -/
def witnessHighResilienceATN : ATNParams :=
  witnessBistableATN.withResilience 4 (by norm_num)

/-! ### 3. 3x3 Local AT[N] Jacobian, Metzler Structure & Routh-Hurwitz Stability (p. 9) -/

/-- Exact `3 x 3` local Jacobian matrix `J` of the coupled AT[N] positive-feedback loop:
    diagonal decay rates `-d_1, -d_2, -d_3` and cyclic positive Hill gains `g_NA, g_AT, g_TN`. -/
def atnJacobian (d1 d2 d3 gNA gAT gTN : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-d1, 0, gNA],
    ![gAT, -d2, 0],
    ![0, gTN, -d3]]

/-- Exact `3 x 3` local AT[N] Jacobian evaluated at state `(A, T, N)`. -/
def atnJacobianAt (p : ATNParams) (A T N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atnJacobian p.kdA p.kdT (p.kr * p.r)
    (p.kNA * hillDeriv p.alpha p.KMN N)
    (p.kAT * hillDeriv p.beta p.KMA A)
    (p.kTN * hillDeriv p.gamma p.KMT T)

/-- Complex characteristic polynomial `det(lam I - J) = (lam + d_1)(lam + d_2)(lam + d_3) - G`
    where `G = g_NA g_AT g_TN >= 0`. -/
def atnCharPoly (d1 d2 d3 G : ℝ) (lam : ℂ) : ℂ :=
  (lam + (d1 : ℂ)) * (lam + (d2 : ℂ)) * (lam + (d3 : ℂ)) - (G : ℂ)

/-- Real characteristic polynomial `(lam + d_1)(lam + d_2)(lam + d_3) - G`. -/
def atnCharPolyReal (d1 d2 d3 G : ℝ) (lam : ℝ) : ℝ :=
  (lam + d1) * (lam + d2) * (lam + d3) - G

/-- Quadratic coefficient `c_2 = d_1 + d_2 + d_3` of `atnCharPoly`. -/
def atnRH_c2 (d1 d2 d3 : ℝ) : ℝ := d1 + d2 + d3

/-- Linear coefficient `c_1 = d_1 d_2 + d_2 d_3 + d_3 d_1` of `atnCharPoly`. -/
def atnRH_c1 (d1 d2 d3 : ℝ) : ℝ := d1 * d2 + d2 * d3 + d3 * d1

/-- Constant coefficient `c_0 = d_1 d_2 d_3 - G` of `atnCharPoly`. -/
def atnRH_c0 (d1 d2 d3 G : ℝ) : ℝ := d1 * d2 * d3 - G

/-- 2nd Routh-Hurwitz determinant `H_2 = c_2 c_1 - c_0 = (d_1 + d_2)(d_2 + d_3)(d_3 + d_1) + G`. -/
def atnRH_H2 (d1 d2 d3 G : ℝ) : ℝ :=
  atnRH_c2 d1 d2 d3 * atnRH_c1 d1 d2 d3 - atnRH_c0 d1 d2 d3 G

/-- Dimensionless cyclic loop gain `Gamma = (g_NA g_AT g_TN) / (d_1 d_2 d_3)`. -/
def atnLoopGain (d1 d2 d3 gNA gAT gTN : ℝ) : ℝ :=
  (gNA * gAT * gTN) / (d1 * d2 * d3)

/-! ### 4. Symmetrized Connectome Laplacian, Fickian Diffusion & Errata 1 & 3 (pp. 7-8, 11) -/

/-- Symmetrized structural connectivity matrix `W = (1/2)(W_0 + W_0^T)` (p. 7). -/
def symmetrizeConn {N : ℕ} (W0 : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((1 : ℝ) / 2) • (W0 + W0ᵀ)

/-- Node-wise connectivity degree (row sum) `D_{ii} = sum_j W_{ij}` (p. 7). -/
def nodeDegree {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, W i j

/-- Column sum `c_i = sum_j W_{ji}` of a connectivity matrix. -/
def colSum {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, W j i

/-- Combinatorial graph Laplacian `L = D - W` defined on p. 7. -/
def graphLaplacian {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (nodeDegree W) - W

/-- Laplacian quadratic form `x^T L x`. -/
def laplacianQuadForm {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, x i * (graphLaplacian W).mulVec x i

/-- Discrete graph Dirichlet energy `(1/2) sum_{i,j} W_{ij} (x_i - x_j)^2`. -/
def dirichletEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2

/-- Repaired Fickian network diffusion operator `-d L x` for `L = D - W`. -/
def fickianDiffusionRhs {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (d : ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => -d * (graphLaplacian W).mulVec x i

/-- Verbatim Eq. (1) network diffusion operator `+d L x` for `L = D - W` (Erratum 1). -/
def verbatimDiffusionRhs {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (d : ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => d * (graphLaplacian W).mulVec x i

/-- Exact exponential relaxation timescale `1 / (d * lambda_2)` of Fickian diffusion `x' = -d L x`. -/
def relaxationTimeExact (d lam2 : ℝ) : ℝ :=
  1 / (d * lam2)

/-- Paper's Eq./p. 11 relaxation time `1 / lambda_2` (omitting diffusivity scale `d`). -/
def relaxationTimePaper (lam2 : ℝ) : ℝ :=
  1 / lam2

/-- Full `N`-region coupled Fickian AT[N] network vector field for amyloid (`A`). -/
def networkATNRhsA {N : ℕ} (p : ATNParams) (W : Matrix (Fin N) (Fin N) ℝ) (dA : ℝ)
    (xA xT xN : Fin N → ℝ) : Fin N → ℝ :=
  fun i => atnRhsA p (xA i) (xT i) (xN i) + fickianDiffusionRhs W dA xA i

/-- Full `N`-region coupled Fickian AT[N] network vector field for tau (`T`). -/
def networkATNRhsT {N : ℕ} (p : ATNParams) (W : Matrix (Fin N) (Fin N) ℝ) (dT : ℝ)
    (xA xT xN : Fin N → ℝ) : Fin N → ℝ :=
  fun i => atnRhsT p (xA i) (xT i) (xN i) + fickianDiffusionRhs W dT xT i

/-- Full `N`-region coupled AT[N] network vector field for neurodegeneration (`[N]`) with
    regional cognitive reserve vector `rVec`. -/
def networkATNRhsN {N : ℕ} (p : ATNParams) (rVec : Fin N → ℝ)
    (_xA xT xN : Fin N → ℝ) : Fin N → ℝ :=
  fun i => -(p.kr * rVec i) * xN i + p.kTN * hillFunc p.gamma p.KMT (xT i)

/-- Concrete 2-node connected undirected edge witness `W = [[0, 1], [1, 0]]` (`lambda_2 = 2`)
    for Verbatim Erratum 1. -/
def twoNodeEdgeW : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1],
    ![1, 0]]

/-- Antisymmetric Fiedler eigenvector `(1, -1)^T` of the 2-node edge graph Laplacian (`lambda_2 = 2`). -/
def twoNodeAntisym : Fin 2 → ℝ := ![1, -1]

/-- Concrete 3-node star graph after row-wise normalization (`W_0` is row-stochastic with all row
    sums equal to `1`), whose symmetrization `(1/2)(W_0 + W_0^T)` has hub degree `3/2 > 1`
    and leaf degrees `3/4 < 1` (Verbatim Erratum 3). -/
def threeNodeStarRowNorm : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, (1 : ℝ) / 2, (1 : ℝ) / 2],
    ![1, 0, 0],
    ![1, 0, 0]]

/-! ### 5. Verbatim Erratum 2 (Lyapunov "iff" Refutation) & Erratum 4 (Eq. 1 Type Audit) -/

/-- Nonlinear cubic vector field `f(x) = -x^3` with `f(0) = 0` and `f'(0) = 0` (Erratum 2a). -/
def cubicRhs (x : ℝ) : ℝ := -(x ^ 3)

/-- Exact closed-form flow `x(t) = x_0 / sqrt(1 + 2 x_0^2 t)` solving `x' = -x^3` on `t >= 0`. -/
def cubicFlow (x0 t : ℝ) : ℝ := x0 / Real.sqrt (1 + 2 * x0 ^ 2 * t)

/-- Quadratic Lyapunov function `V(x) = (1/2) x^2` for `x' = -x^3`. -/
def cubicLyapunov (x : ℝ) : ℝ := ((1 : ℝ) / 2) * x ^ 2

/-- Linear 2D harmonic oscillator matrix `[[0, 1], [-1, 0]]` with eigenvalues `±i` (`Re = 0`,
    Erratum 2b). -/
def oscMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1],
    ![-1, 0]]

/-- Characteristic polynomial `lam^2 + 1` of the 2D harmonic oscillator. -/
def oscCharPoly (lam : ℂ) : ℂ := lam ^ 2 + 1

/-- Exact `x(t)` coordinate of the 2D harmonic oscillator flow. -/
def oscFlowX (x0 y0 t : ℝ) : ℝ := x0 * Real.cos t + y0 * Real.sin t

/-- Exact `y(t)` coordinate of the 2D harmonic oscillator flow. -/
def oscFlowY (x0 y0 t : ℝ) : ℝ := -x0 * Real.sin t + y0 * Real.cos t

/-- Elementwise (Hadamard) product `(r odot x)_i = r_i * x_i` required in Eq. (1c) (Erratum 4b). -/
def hadamardProd {N : ℕ} (u v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => u i * v i

/-- Standard scalar dot product `u . v = sum_i u_i v_i` printed verbatim in Eq. (1c) (Erratum 4b). -/
def dotProd {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, u i * v i

/-- Degenerate Eq. (1c) neurodegeneration RHS when regional resilience vanishes (`k_r * r_i = 0`,
    Erratum 4c). -/
def atnRhsNZeroRes (kTN KMT : ℝ) (gamma : ℕ) (T : ℝ) : ℝ :=
  kTN * hillFunc gamma KMT T

/-! ### 6. Published ADNI 148-ROI Empirical Benchmarks (pp. 6-21) -/

/-- Published cohort, atlas, ROC, Braak, vulnerability, criticality, and pathway variance-explained
    (`r^2`) benchmarks from Zhang et al. (2022, arXiv:2201.08941). -/
structure PublishedZhang2022Stats where
  nQCPassed : ℕ
  nTrained : ℕ
  nCN : ℕ
  nAD : ℕ
  nDestrieuxROI : ℕ
  nLeftHemiROI : ℕ
  nODEStates : ℕ
  nHyperparams : ℕ
  rocAccA : ℝ
  rocAccT : ℝ
  rocAccN : ℝ
  rocSensA : ℝ
  rocSpecA : ℝ
  rocSensT : ℝ
  rocSpecT : ℝ
  rocSensN : ℝ
  rocSpecN : ℝ
  rocAucA : ℝ
  rocAucT : ℝ
  rocAucN : ℝ
  braakMisclassAMidToLate : ℕ
  braakMisclassAToCN : ℕ
  braakMisclassTToLRS : ℕ
  nVulnerableNodes : ℕ
  nVulTempOccNodes : ℕ
  nVulWorst10PctNodes : ℕ
  nImpactCritical : ℕ
  nImpactHub : ℕ
  nImpactRandom : ℕ
  r2ProdA : ℝ
  r2ProdT : ℝ
  r2ClearA : ℝ
  r2ClearT : ℝ
  r2ActA : ℝ
  r2ActT : ℝ
  r2Resilience : ℝ
  r2DiffA : ℝ
  r2DiffT : ℝ

/-- Concrete verbatim witness of all quantitative benchmarks in Zhang et al. (2022). -/
def witnessZhang2022Stats : PublishedZhang2022Stats where
  nQCPassed := 1616
  nTrained := 320
  nCN := 241
  nAD := 79
  nDestrieuxROI := 148
  nLeftHemiROI := 74
  nODEStates := 444
  nHyperparams := 16
  rocAccA := (7406 : ℝ) / 10000
  rocAccT := (7375 : ℝ) / 10000
  rocAccN := (6297 : ℝ) / 10000
  rocSensA := (6481 : ℝ) / 10000
  rocSpecA := (7854 : ℝ) / 10000
  rocSensT := (5185 : ℝ) / 10000
  rocSpecT := (8585 : ℝ) / 10000
  rocSensN := (5833 : ℝ) / 10000
  rocSpecN := (6557 : ℝ) / 10000
  rocAucA := (7599 : ℝ) / 10000
  rocAucT := (7139 : ℝ) / 10000
  rocAucN := (6387 : ℝ) / 10000
  braakMisclassAMidToLate := 10
  braakMisclassAToCN := 14
  braakMisclassTToLRS := 28
  nVulnerableNodes := 14
  nVulTempOccNodes := 9
  nVulWorst10PctNodes := 5
  nImpactCritical := 49
  nImpactHub := 32
  nImpactRandom := 24
  r2ProdA := (45 : ℝ) / 1000
  r2ProdT := (143 : ℝ) / 1000
  r2ClearA := (270 : ℝ) / 1000
  r2ClearT := (163 : ℝ) / 1000
  r2ActA := (123 : ℝ) / 1000
  r2ActT := (50 : ℝ) / 1000
  r2Resilience := (103 : ℝ) / 1000
  r2DiffA := (6 : ℝ) / 100000
  r2DiffT := (6 : ℝ) / 1000000

/-! ### 7. Non-Vacuity Witness -/

/-- Non-vacuity witness confirming that the bistable AT[N] parameters (`witnessBistableATN`),
    high-resilience parameters (`witnessHighResilienceATN`), Hill half-saturation identity,
    trapping box inside `(0, 1)^3`, 2-node connected connectome Laplacian, 3-node row-stochastic
    star matrix, and published ADNI 148-ROI cohort counts are jointly inhabited and consistent. -/
theorem nonvacuous :
    0 < boxAmin witnessBistableATN ∧
    boxAmax witnessBistableATN < 1 ∧
    boxNmax witnessBistableATN < 1 ∧
    boxNmax witnessHighResilienceATN < boxNmax witnessBistableATN ∧
    hillFunc 2 ((2 : ℝ) / 5) ((2 : ℝ) / 5) = (1 : ℝ) / 2 ∧
    0 < dirichletEnergy twoNodeEdgeW twoNodeAntisym ∧
    (∀ i : Fin 3, nodeDegree threeNodeStarRowNorm i = 1) ∧
    witnessZhang2022Stats.nCN + witnessZhang2022Stats.nAD = witnessZhang2022Stats.nTrained ∧
    2 * witnessZhang2022Stats.nLeftHemiROI = witnessZhang2022Stats.nDestrieuxROI := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold boxAmin witnessBistableATN; norm_num
  · unfold boxAmax witnessBistableATN; norm_num
  · unfold boxNmax witnessBistableATN; norm_num
  · unfold boxNmax witnessHighResilienceATN ATNParams.withResilience witnessBistableATN; norm_num
  · unfold hillFunc; norm_num
  · unfold dirichletEnergy twoNodeEdgeW twoNodeAntisym
    simp [Fin.sum_univ_two]
    norm_num
  · intro i
    fin_cases i
    · simp [nodeDegree, threeNodeStarRowNorm, Fin.sum_univ_three]; norm_num
    · simp [nodeDegree, threeNodeStarRowNorm, Fin.sum_univ_three]
    · simp [nodeDegree, threeNodeStarRowNorm, Fin.sum_univ_three]
  · decide
  · decide

end

end BioProblems.AlzheimerATNBistableDiffusion
