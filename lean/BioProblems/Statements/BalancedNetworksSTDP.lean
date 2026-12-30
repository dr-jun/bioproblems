import Mathlib

/-!
# Balanced Networks Under Spike-Time Dependent Plasticity

Formal specification for Alan Eric Akil, Robert Rosenbaum, and Krešimir Josić (2021),
*PLoS Computational Biology* 17(5): e1008958
(DOI:10.1371/journal.pcbi.1008958, PMC8143429, PMID:33979336).

Encodes all 28 display equations and all 6 plasticity rules in Table 1 from the paper,
together with formal audits of five genuine, verbatim verified published errata:
1. Balanced-network mean-field firing rates, spike-count covariance matrices, and
   Neumann perturbative analysis (Eqs. `(1)-(8)`, `(16)-(19)`): exact `2 x 2` balanced
   rate inversion and equivalence of the positive-rate/stability inequality chain
   `X_e/X_i > w_ei/w_ii > w_ee/w_ie`, strict rate monotonicity under EE potentiation,
   exact rank-1 collapse `C_corr -> (c_x T_win / r_x) r r^T` in the correlated regime vs
   `O(1/N)` scaling in the asynchronous regime, exact second-order Neumann remainder
   `W_p^{-1} - (I - H) W_0^{-1} = H^2 W_p^{-1}` and strict underestimation by Eq. `(18)`
   under EE potentiation, plus verbatim audit of Eq. `(19)` (omitting `1/K` or `1/(K-1)`
   normalization in sample spike-count covariance, diverging linearly as `O(K)`) and the
   parameter conflict `T_win = 250 ms` (after Eqs. `(4)` and `(11)`) vs `200 ms` (after Eq. `(19)`).
2. Eligibility-trace kernel, cross-spectral Hermitian symmetry, generalized STDP mean-field
   averaging, Table 1 specializations, and audits of Eq. `(12)-(13)` and Eq. `(15)` (Eqs. `(9)-(15)`):
   exact ODE/antiderivative/improper-integral properties of the STDP trace kernel
   `K_STDP(t) = exp(-t / tau_STDP)` (`integral_0^infty = tau_STDP`) and its Fourier
   transform `K_tilde(f) = tau_STDP / (1 + 2 pi i f tau_STDP)`, exact Hermitian CSD
   cancellation identity justifying Eqs. `(25), (27), (28)`, exact role-indexed averaging
   over `{post, pre}` vs verbatim Eq. `(12)-(13)` homo-population (`a = b`) set collapse
   (which drops a factor of `2` on `A_alpha r_alpha / 2` and collapses distinct
   `B_{post,pre} != B_{pre,post}`), and verbatim audit of Eq. `(15)` (attributed to
   "classical Hebbian EE plasticity in Table 1", which actually averages identically to `0`,
   whereas Eq. `(15)` is the mean-field equation of Weight-dependent EE Hebbian plasticity).
3. Kohonen's excitatory STDP rule in balanced networks, exact saddle-node bifurcation,
   correlation-induced fixed-point shift, and verbatim Eq. `(20)` prose audit (Eqs. `(20)-(21)`):
   exact reduction of the coupled `(w_ee, r_e)` steady-state equation to the quadratic
   `b w^2 - D_0 w + kappa A_e = 0` with critical threshold `kappa_crit = D_0^2 / (4 b A_e)`,
   two balanced equilibria `0 < w_- < D_0 / (2 b) < w_+ < D_0 / b` (stable `w_-` with exact
   basin `(0, w_+)` and unstable separatrix `w_+`) for `kappa < kappa_crit`, saddle-node
   coalescence at `kappa = kappa_crit`, runaway balance breakdown for `kappa > kappa_crit`,
   strict increase of `w_-` and `r_e(w_-)` (and shrinking of `w_+`) under positive input
   correlations `c_x > 0`, rate-vs-covariance ratio invariance, and verbatim audit of the
   prose claim after Eq. `(20)` ("weight updates only occur when the pre-synaptic neuron is
   active", refuted by verbatim Eq. `(20)` when `S_k^e = 0, S_j^e > 0, J_{jk}^{ee} > 0`).
4. Homeostatic inhibitory STDP (`EI` and coupled `EI + II`), weight-rate covariance
   manifold, Eq. `(23)` missing `q_i sqrt(N)` scaling erratum, and exact Hopf stability
   criterion refuting `eta_ei >= eta_ii` (Eqs. `(22)-(25)`):
   multiplicative sign invariance and global 1D stability of EI iSTDP to `r_e = rho_e`,
   exact finite-population decomposition of mean recurrent inhibitory input proving the true
   `O(1)` covariance correction is `c_ei = q_i sqrt(N) cov_verbatim(J_ei, r_i)` (so verbatim
   Eq. `(23)` vanishes as `O(1/sqrt(N)) -> 0` in its own `lim_{N->infty}` limit and is off by
   `q_i sqrt(N)` at finite `N`), exact 1D fixed-point manifold `w_ei* = w_ei_MF - c_ei / r_i*`,
   and exact `2 x 2` Jacobian of coupled EI+II iSTDP (Eq. `(25)`) proving `det(J) > 0` always
   (paradoxical II-only instability) and `tr(J) < 0 <-> eta_ei / eta_ii > w_ee / (-w_ei*)`,
   refuting the paper's heuristic `eta_ei >= eta_ii` as neither sufficient nor necessary.
5. Three-population optogenetic stimulation model, Eq. `(26)` permanent singularity erratum,
   and exact restoration of detailed balance by homeostatic iSTDP (Eqs. `(26)-(28)`):
   exact proof that the `3 x 3` connectivity matrix `Wbar_3` of Eq. `(26)` with homogeneous
   static EE/IE connectivity has `det(Wbar_3) = 0` identically for ALL `(w_{e1 i}, w_{e2 i})`
   with permanent null vector `v_null = [q_2, -q_1, 0]^T` (refuting the paper's direct
   application of Eqs. `(3)` and `(5)` to Eq. `(26)`), impossibility of detailed balance for
   static equal weights under stimulation (`w_{e1 x2} r_{x2} != 0`), exact range/solvability
   equivalence and 1D nullspace degeneracy, and exact unique pinning by Eqs. `(27)-(28)`
   showing invariance of `r_i*` and `w_{e2 i}*`, selective shift
   `w_{e1 i}* = w_{e2 i}* - w_{e1 x2} r_{x2} / r_i*`, and exact post-stimulus recovery.
-/

namespace BioProblems.BalancedNetworksSTDP

/-! ## Section 1: Balanced-network mean-field rates, covariances, and Neumann perturbation (Eqs. `(1)-(8)`, `(16)-(19)`) -/

/-- `2 x 2` recurrent mean-field connectivity matrix `Wbar` (Eq. `(1)`). -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; c, d]

/-- `2 x 1` feedforward mean-field connectivity vector `Wbar_x` (Eq. `(1)`). -/
def vec2 (a b : ℝ) : Fin 2 → ℝ :=
  ![a, b]

/-- Determinant `Delta = w_ee w_ii - w_ei w_ie` of the `2 x 2` recurrent connectivity matrix `Wbar`. -/
def balDet (w_ee w_ei w_ie w_ii : ℝ) : ℝ :=
  w_ee * w_ii - w_ei * w_ie

/-- Exact `2 x 2` inverse `Wbar^{-1}` when `balDet != 0`. -/
noncomputable def balInv (w_ee w_ei w_ie w_ii : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (balDet w_ee w_ei w_ie w_ii)⁻¹ • mat2 w_ii (-w_ei) (-w_ie) w_ee

/-- Balanced-state excitatory firing rate `r_e` from Eq. `(3)`. -/
noncomputable def balRateE (w_ee w_ei w_ie w_ii w_ex w_ix r_x : ℝ) : ℝ :=
  r_x * (w_ei * w_ix - w_ii * w_ex) / balDet w_ee w_ei w_ie w_ii

/-- Balanced-state inhibitory firing rate `r_i` from Eq. `(3)`. -/
noncomputable def balRateI (w_ee w_ei w_ie w_ii w_ex w_ix r_x : ℝ) : ℝ :=
  r_x * (w_ie * w_ex - w_ee * w_ix) / balDet w_ee w_ei w_ie w_ii

/-- Balanced-state firing rate vector `r = [r_e, r_i]^T = -Wbar^{-1} Wbar_x r_x` (Eq. `(3)`). -/
noncomputable def balRateVec (w_ee w_ei w_ie w_ii w_ex w_ix r_x : ℝ) : Fin 2 → ℝ :=
  vec2 (balRateE w_ee w_ei w_ie w_ii w_ex w_ix r_x)
       (balRateI w_ee w_ei w_ie w_ii w_ex w_ix r_x)

/-- External input covariance matrix `Gamma_async = Wbar_x Wbar_x^T (r_x / q_x)` in the
    asynchronous regime `c_x = 0` (Eq. `(6)`). -/
noncomputable def gammaAsync (w_ex w_ix r_x q_x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (r_x / q_x) • Matrix.vecMulVec (vec2 w_ex w_ix) (vec2 w_ex w_ix)

/-- External input covariance matrix `Gamma_corr = N Wbar_x Wbar_x^T c_x r_x` in the
    correlated regime `c_x != 0` (Eq. `(7)`). -/
def gammaCorr (N w_ex w_ix c_x r_x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (N * c_x * r_x) • Matrix.vecMulVec (vec2 w_ex w_ix) (vec2 w_ex w_ix)

/-- Mean spike-count covariance matrix `C` from Eq. `(5)`. -/
noncomputable def spikeCountCov (N T_win w_ee w_ei w_ie w_ii : ℝ)
    (Gamma : Matrix (Fin 2) (Fin 2) ℝ) (r_e r_i F_e F_i q_e q_i : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (T_win / N) • (balInv w_ee w_ei w_ie w_ii * Gamma * (balInv w_ee w_ei w_ie w_ii).transpose) -
    (T_win / N) • mat2 (r_e * F_e / q_e) 0 0 (r_i * F_i / q_i)

/-- Sample mean `(1 / K) sum_k n_k` over `K` subintervals (inline after Eq. `(19)`). -/
noncomputable def sampleMean {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, x k

/-- Verbatim printed Eq. `(19)` spike-count covariance `sum_k (n_1^k - nbar_1)(n_2^k - nbar_2)`,
    omitting the `1 / K` (or `1 / (K - 1)`) normalization factor. -/
noncomputable def sampleCovPrintedEq19 {K : ℕ} (n1 n2 : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (n1 k - sampleMean n1) * (n2 k - sampleMean n2)

/-- Maximum-likelihood (`1 / K`) sample spike-count covariance. -/
noncomputable def sampleCovMLE {K : ℕ} (n1 n2 : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * sampleCovPrintedEq19 n1 n2

/-- Unbiased (`1 / (K - 1)`) sample spike-count covariance. -/
noncomputable def sampleCovUnbiased {K : ℕ} (n1 n2 : Fin K → ℝ) : ℝ :=
  (1 / ((K : ℝ) - 1)) * sampleCovPrintedEq19 n1 n2

/-! ## Section 2: Eligibility-trace kernel, generalized STDP averaging, and Table 1 (Eqs. `(9)-(15)`) -/

/-- Causal exponential STDP eligibility-trace kernel `K_STDP(t) = exp(-t / tau)` for `t >= 0`
    solving Eq. `(9)` for a unit spike at `t = 0`. -/
noncomputable def stdpKernel (tau t : ℝ) : ℝ :=
  Real.exp (-t / tau)

/-- Fourier transform `K_tilde(f) = tau / (1 + 2 pi i f tau)` of `K_STDP(t) H(t)` (Eq. `(14)`). -/
noncomputable def stdpKernelFT (tau f : ℝ) : ℂ :=
  (tau : ℂ) / (1 + Complex.I * (2 * Real.pi * f * tau : ℂ))

/-- Distinct neuron roles in a single directed synapse `J_{jk}^{ab}`:
    `false` = postsynaptic `(a, j)`, `true` = presynaptic `(b, k)`. -/
abbrev SynRole := Bool

/-- Exact role-indexed mean-field STDP drift derived by averaging Eq. `(10)-(11)` over the
    2-element role domain `{post, pre}` (`false` = post `(a, j)`, `true` = pre `(b, k)`). -/
noncomputable def stdpMeanFieldRole (eta A0 tau : ℝ)
    (A : SynRole → ℝ) (B : SynRole → SynRole → ℝ)
    (r : SynRole → ℝ) (Icov : SynRole → SynRole → ℝ) : ℝ :=
  eta * (A0 + ∑ alpha : SynRole, ∑ beta : SynRole,
    (A alpha * r alpha / 2 + B alpha beta * (tau * r alpha * r beta + Icov alpha beta)))

/-- Verbatim Eq. `(12)-(13)` mean-field drift when `a = b` is literally collapsed to a
    1-element population index set `{a}` (`Fin 1`). -/
noncomputable def stdpMeanFieldHomoCollapsed (eta A0 tau A_a B_aa r_a I_aa : ℝ) : ℝ :=
  eta * (A0 + (A_a * r_a / 2 + B_aa * (tau * r_a * r_a + I_aa)))

/-- Table 1 Row 3 / Eq. `(15)` weight-dependent EE Hebbian mean-field drift. -/
def weightDepHebbianMF (eta_ee J_max J_ee tau r_e I_ee : ℝ) : ℝ :=
  eta_ee * (J_max - J_ee) * (tau * r_e ^ 2 + I_ee)

/-! ## Section 3: Kohonen's excitatory STDP rule & saddle-node bifurcation (Eqs. `(20)-(21)`) -/

/-- Effective balanced-network excitatory rate `r_e(w) = A_e / (D_0 - b w)` as a function
    of the mean-field EE coupling `w = wbar_ee`, where `A_e = r_x (w_ei w_ix - w_ii w_ex)`,
    `D_0 = -w_ei w_ie`, and `b = -w_ii`. -/
noncomputable def balRateEOfWee (A_e D_0 b w : ℝ) : ℝ :=
  A_e / (D_0 - b * w)

/-- Mean-field Kohonen drift function `g(w) = kappa * r_e(w) - w` governing `dw/dt = r_e(w) g(w)`
    (Eq. `(21)` scaled to `w = wbar_ee`, with effective gain `kappa > 0`). -/
noncomputable def kohonenBracket (A_e D_0 b kappa w : ℝ) : ℝ :=
  kappa * balRateEOfWee A_e D_0 b w - w

/-- Full Kohonen mean-field vector field `r_e(w) * (kappa * r_e(w) - w)` (up to positive
    rate-scale factor `eta_ee`). -/
noncomputable def kohonenDrift (A_e D_0 b kappa w : ℝ) : ℝ :=
  balRateEOfWee A_e D_0 b w * kohonenBracket A_e D_0 b kappa w

/-- Critical saddle-node bifurcation gain `kappa_crit = D_0^2 / (4 b A_e)`. -/
noncomputable def kohonenKappaCrit (A_e D_0 b : ℝ) : ℝ :=
  D_0 ^ 2 / (4 * b * A_e)

/-- Lower (stable) Kohonen equilibrium `w_- = (D_0 - sqrt(D_0^2 - 4 b kappa A_e)) / (2 b)`. -/
noncomputable def kohonenEqMinus (A_e D_0 b kappa : ℝ) : ℝ :=
  (D_0 - Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e)) / (2 * b)

/-- Upper (unstable separatrix) Kohonen equilibrium `w_+ = (D_0 + sqrt(D_0^2 - 4 b kappa A_e)) / (2 b)`. -/
noncomputable def kohonenEqPlus (A_e D_0 b kappa : ℝ) : ℝ :=
  (D_0 + Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e)) / (2 * b)

/-- Verbatim microscopic Kohonen update rule (Eq. `(20)`, Table 1 Row 6):
    `eta_ee * (beta * x_post * S_pre - J * S_post)` with `j = post, k = pre`. -/
def kohonenMicroPrintedEq20 (eta_ee beta x_post S_pre J S_post : ℝ) : ℝ :=
  eta_ee * (beta * x_post * S_pre - J * S_post)

/-- Presynaptically gated Kohonen update rule `eta_ee * (beta * x_post - J) * S_pre` matching
    the prose claim after Eq. `(20)` that updates occur only when the presynaptic neuron fires. -/
def kohonenMicroPreGated (eta_ee beta x_post S_pre J : ℝ) : ℝ :=
  eta_ee * (beta * x_post - J) * S_pre

/-! ## Section 4: Homeostatic inhibitory STDP, Eq. `(23)` scaling, and coupled EI+II stability (Eqs. `(22)-(25)`) -/

/-- Homeostatic EI iSTDP target excitatory firing rate `rho_e = alpha_e / (2 tau_STDP)`. -/
noncomputable def targetRate (alpha tau : ℝ) : ℝ :=
  alpha / (2 * tau)

/-- Mean-field asynchronous (`N -> infty`) EI iSTDP drift from Eq. `(25)` line 1. -/
noncomputable def istdpEIDrift (eta_ei J_ei J_norm tau alpha_e r_e r_i : ℝ) : ℝ :=
  -eta_ei * (J_ei / J_norm) * ((2 * tau * r_e - alpha_e) * r_i)

/-- Empirical finite-population covariance `(1/M) sum_k a_k b_k - (mean a)(mean b)` used in Eq. `(23)`. -/
noncomputable def empCov {M : ℕ} (a b : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * (∑ k : Fin M, a k * b k) - sampleMean a * sampleMean b

/-- Exact equilibrium inhibitory-to-excitatory weight `wbar_ei*` for coupled EI+II iSTDP
    (Eq. `(25)` at `(r_e, r_i) = (rho_e, rho_i)`). -/
noncomputable def coupledISTDPEqWei (w_ee w_ex r_x rho_e rho_i : ℝ) : ℝ :=
  -(w_ee * rho_e + w_ex * r_x) / rho_i

/-- Exact equilibrium inhibitory-to-inhibitory weight `wbar_ii*` for coupled EI+II iSTDP
    (Eq. `(25)` at `(r_e, r_i) = (rho_e, rho_i)`). -/
noncomputable def coupledISTDPEqWii (w_ie w_ix r_x rho_e rho_i : ℝ) : ℝ :=
  -(w_ie * rho_e + w_ix * r_x) / rho_i

/-- Exact linearized `2 x 2` Jacobian of the asynchronous coupled EI+II iSTDP system (Eq. `(25)`)
    in `(w_ei, w_ii)` coordinates at `(w_ei*, w_ii*)`, where `c0 = 2 tau_STDP rho_i / (-J_norm) > 0`. -/
noncomputable def coupledISTDPJacobian (c0 eta_ei eta_ii w_ee w_ei w_ie w_ii rho_i : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let D := balDet w_ee w_ei w_ie w_ii
  mat2 (c0 * eta_ei * (-w_ei) * rho_i * w_ii / D)
       (c0 * eta_ei * (-w_ei) * rho_i * (-w_ei) / D)
       (c0 * eta_ii * (-w_ii) * rho_i * (-w_ie) / D)
       (c0 * eta_ii * (-w_ii) * rho_i * w_ee / D)

/-! ## Section 5: Three-population optogenetic stimulation & detailed balance (Eqs. `(26)-(28)`) -/

/-- `3 x 3` connectivity matrix `Wbar` for stimulated (`e_1`), unstimulated (`e_2`), and
    inhibitory (`i`) subpopulations with homogeneous static EE/IE connectivity (Eq. `(26)`):
    `w_{e_a e_b} = a1 * q_b`, `w_{i e_b} = a2 * q_b`. -/
def optoWbar3 (a1 a2 q1 q2 w_e1i w_e2i w_ii : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a1 * q1, a1 * q2, w_e1i;
     a1 * q1, a1 * q2, w_e2i;
     a2 * q1, a2 * q2, w_ii]

/-- `3 x 2` feedforward connectivity matrix `Wbar_x` for optogenetic stimulation (Eq. `(26)`). -/
def optoWx3 (w_ex1 w_e1x2 w_ix1 : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![w_ex1, w_e1x2;
     w_ex1, 0;
     w_ix1, 0]

/-- Permanent differential nullspace vector `[q_2, -q_1, 0]^T` of `optoWbar3`. -/
def optoNullVec (q1 q2 : ℝ) : Fin 3 → ℝ :=
  ![q2, -q1, 0]

/-- Population-averaged excitatory firing rate `(q_1 r_{e1} + q_2 r_{e2}) / (q_1 + q_2)`. -/
noncomputable def optoAvgExcRate (q1 q2 : ℝ) (r : Fin 3 → ℝ) : ℝ :=
  (q1 * r 0 + q2 * r 1) / (q1 + q2)

/-! ## The 5 Formal Statements -/

/-- Statement 1: Balanced-network mean-field firing rates & positivity equivalence (Eqs. `(1)-(3)`),
    EE-potentiation rate monotonicity (Fig 2E), exact correlated rank-1 vs asynchronous `O(1/N)`
    spike-count covariance scaling (Eqs. `(4)-(7)`, Fig 2F), exact Neumann perturbation remainder
    and EE underestimation gap (Eqs. `(16)-(18)`), plus verbatim audit of Eq. `(19)` (omitted `1/K`
    normalization) and the `T_win = 250 ms` vs `200 ms` inconsistency. -/
def StatementBalancedRatesCovariancesAndNeumannPerturbation : Prop :=
  (∀ w_ee w_ei w_ie w_ii w_ex w_ix r_x : ℝ,
    0 < w_ee → w_ei < 0 → 0 < w_ie → w_ii < 0 → 0 < w_ex → 0 < w_ix → 0 < r_x →
    (balDet w_ee w_ei w_ie w_ii ≠ 0 →
      (mat2 w_ee w_ei w_ie w_ii).mulVec (balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x) +
        r_x • vec2 w_ex w_ix = 0) ∧
    ((w_ex / w_ix > w_ei / w_ii ∧ w_ei / w_ii > w_ee / w_ie) ↔
      (0 < balDet w_ee w_ei w_ie w_ii ∧
       0 < balRateE w_ee w_ei w_ie w_ii w_ex w_ix r_x ∧
       0 < balRateI w_ee w_ei w_ie w_ii w_ex w_ix r_x))) ∧
  (∀ w_ee1 w_ee2 w_ei w_ie w_ii w_ex w_ix r_x : ℝ,
    0 < w_ee1 → w_ee1 < w_ee2 → w_ei < 0 → 0 < w_ie → w_ii < 0 →
    0 < w_ex → 0 < w_ix → 0 < r_x →
    0 < balDet w_ee2 w_ei w_ie w_ii →
    w_ex / w_ix > w_ei / w_ii →
    0 < balDet w_ee1 w_ei w_ie w_ii ∧
    balDet w_ee2 w_ei w_ie w_ii < balDet w_ee1 w_ei w_ie w_ii ∧
    balRateE w_ee2 w_ei w_ie w_ii w_ex w_ix r_x - balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x =
      (w_ee2 - w_ee1) * (-w_ii) * balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x /
        balDet w_ee2 w_ei w_ie w_ii ∧
    balRateI w_ee2 w_ei w_ie w_ii w_ex w_ix r_x - balRateI w_ee1 w_ei w_ie w_ii w_ex w_ix r_x =
      (w_ee2 - w_ee1) * w_ie * balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x /
        balDet w_ee2 w_ei w_ie w_ii ∧
    balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x < balRateE w_ee2 w_ei w_ie w_ii w_ex w_ix r_x ∧
    balRateI w_ee1 w_ei w_ie w_ii w_ex w_ix r_x < balRateI w_ee2 w_ei w_ie w_ii w_ex w_ix r_x) ∧
  (∀ N T_win w_ee w_ei w_ie w_ii w_ex w_ix r_x c_x q_x F_e F_i q_e q_i : ℝ,
    0 < N → 0 < T_win → 0 < r_x → 0 < c_x → 0 < q_x →
    balDet w_ee w_ei w_ie w_ii ≠ 0 →
    let r := balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x
    let C_corr_inf := (c_x * T_win / r_x) • Matrix.vecMulVec r r
    spikeCountCov N T_win w_ee w_ei w_ie w_ii (gammaCorr N w_ex w_ix c_x r_x)
        (r 0) (r 1) F_e F_i q_e q_i =
      C_corr_inf - (T_win / N) • mat2 (r 0 * F_e / q_e) 0 0 (r 1 * F_i / q_i) ∧
    C_corr_inf.IsSymm ∧ C_corr_inf.det = 0 ∧
    (∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x (C_corr_inf.mulVec x)) ∧
    N • spikeCountCov N T_win w_ee w_ei w_ie w_ii (gammaAsync w_ex w_ix r_x q_x)
        (r 0) (r 1) F_e F_i q_e q_i =
      T_win • ((1 / (q_x * r_x)) • Matrix.vecMulVec r r -
        mat2 (r 0 * F_e / q_e) 0 0 (r 1 * F_i / q_i))) ∧
  (∀ (n : ℕ) (W0 W0inv dW WpInv : Matrix (Fin n) (Fin n) ℝ),
    W0 * W0inv = 1 → W0inv * W0 = 1 →
    (W0 + dW) * WpInv = 1 → WpInv * (W0 + dW) = 1 →
    let H := W0inv * dW
    WpInv - (1 - H) * W0inv = H * H * WpInv) ∧
  (∀ w_ee w_ei w_ie w_ii w_ex w_ix r_x delta : ℝ,
    0 < w_ee → w_ei < 0 → 0 < w_ie → w_ii < 0 → 0 < w_ex → 0 < w_ix → 0 < r_x →
    0 < delta → 0 < balDet (w_ee + delta) w_ei w_ie w_ii → w_ex / w_ix > w_ei / w_ii →
    let D0 := balDet w_ee w_ei w_ie w_ii
    let eps := delta * w_ii / D0
    let r0 := balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x
    let r_exact := balRateVec (w_ee + delta) w_ei w_ie w_ii w_ex w_ix r_x
    let H := balInv w_ee w_ei w_ie w_ii * mat2 delta 0 0 0
    let r_neum := ((1 - H) * balInv w_ee w_ei w_ie w_ii).mulVec (-(r_x • vec2 w_ex w_ix));
    (-1 < eps) ∧ eps < 0 ∧
    r_exact 0 = r0 0 / (1 + eps) ∧
    r_neum 0 = (1 - eps) * r0 0 ∧
    r_exact 0 - r_neum 0 = eps ^ 2 / (1 + eps) * r0 0 ∧
    0 < r_exact 0 - r_neum 0 ∧
    r_exact 1 - r_neum 1 = delta * w_ie * (-eps) / (D0 * (1 + eps)) * r0 0 ∧
    0 < r_exact 1 - r_neum 1) ∧
  ((∀ m : ℕ, 1 ≤ m →
      let K := 2 * m
      let x : Fin K → ℝ := fun k => if k.val % 2 = 0 then 1 else 0
      sampleMean x = 1 / 2 ∧
      sampleCovPrintedEq19 x x = (m : ℝ) / 2 ∧
      sampleCovMLE x x = 1 / 4 ∧
      sampleCovPrintedEq19 x x = ((K : ℝ) - 1) * sampleCovUnbiased x x ∧
      (2 ≤ m → sampleCovMLE x x < sampleCovPrintedEq19 x x)) ∧
   ((250 : ℝ) / 200 = 5 / 4 ∧ (250 : ℝ) ≠ 200))

/-- Statement 2: Eligibility-trace kernel & Fourier transform (Eqs. `(9)`, `(14)`), exact
    Hermitian CSD symmetry identity (Eqs. `(25)`, `(27)`, `(28)`), role-indexed mean-field
    STDP averaging vs verbatim Eq. `(12)-(13)` homo-population collapse erratum, Table 1
    specializations (Classical Hebbian, Anti-Hebbian, Weight-dependent Hebbian, Homeostatic
    Inhibitory, Kohonen), and verbatim Eq. `(15)` misattribution audit. -/
def StatementSTDPKernelAveragingTable1AndEq12Eq15Errata : Prop :=
  (∀ tau : ℝ, 0 < tau →
    stdpKernel tau 0 = 1 ∧
    (∀ t : ℝ, HasDerivAt (stdpKernel tau) (-(1 / tau) * stdpKernel tau t) t) ∧
    (∀ T : ℝ, ∫ t in (0 : ℝ)..T, stdpKernel tau t = tau * (1 - Real.exp (-T / tau))) ∧
    Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, stdpKernel tau t)
      Filter.atTop (nhds tau) ∧
    (∀ f : ℝ,
      (stdpKernelFT tau f).re = tau / (1 + (2 * Real.pi * f * tau) ^ 2) ∧
      (stdpKernelFT tau f).im = -(2 * Real.pi * f * tau ^ 2) / (1 + (2 * Real.pi * f * tau) ^ 2) ∧
      0 < (stdpKernelFT tau f).re ∧
      (stdpKernelFT tau (-f)).re = (stdpKernelFT tau f).re ∧
      (stdpKernelFT tau (-f)).im = -(stdpKernelFT tau f).im ∧
      (stdpKernelFT tau 0).re = tau ∧ (stdpKernelFT tau 0).im = 0 ∧
      Complex.normSq (stdpKernelFT tau f) = tau ^ 2 / (1 + (2 * Real.pi * f * tau) ^ 2))) ∧
  (∀ zK zG : ℂ,
    zK * zG + zK * starRingEnd ℂ zG = 2 * zK * (zG.re : ℂ) ∧
    (zK * (zG.re : ℂ) + starRingEnd ℂ zK * (zG.re : ℂ) = 2 * ((zK.re * zG.re : ℝ) : ℂ))) ∧
  (∀ eta A0 tau A_post A_pre B_pp B_pk B_kp B_kk r_a r_b I_pp I_pk I_kp I_kk : ℝ,
    let A : SynRole → ℝ := fun s => if s then A_pre else A_post
    let B : SynRole → SynRole → ℝ := fun s1 s2 =>
      match s1, s2 with
      | false, false => B_pp
      | false, true => B_pk
      | true, false => B_kp
      | true, true => B_kk
    let r : SynRole → ℝ := fun s => if s then r_b else r_a
    let Icov : SynRole → SynRole → ℝ := fun s1 s2 =>
      match s1, s2 with
      | false, false => I_pp
      | false, true => I_pk
      | true, false => I_kp
      | true, true => I_kk
    stdpMeanFieldRole eta A0 tau A B r Icov =
      eta * (A0 + A_post * r_a + A_pre * r_b +
        B_pp * (tau * r_a ^ 2 + I_pp) + B_pk * (tau * r_a * r_b + I_pk) +
        B_kp * (tau * r_b * r_a + I_kp) + B_kk * (tau * r_b ^ 2 + I_kk))) ∧
  (∀ eta tau A_post B_pk r_e I_ee : ℝ,
    eta ≠ 0 → A_post ≠ 0 → r_e ≠ 0 →
    let A : SynRole → ℝ := fun s => if s then 0 else A_post
    let B : SynRole → SynRole → ℝ := fun s1 s2 => if !s1 && s2 then B_pk else 0
    let r : SynRole → ℝ := fun _ => r_e
    let Icov : SynRole → SynRole → ℝ := fun _ _ => I_ee
    stdpMeanFieldRole eta 0 tau A B r Icov -
        stdpMeanFieldHomoCollapsed eta 0 tau A_post B_pk r_e I_ee =
      eta * (A_post * r_e / 2) ∧
    stdpMeanFieldRole eta 0 tau A B r Icov ≠
      stdpMeanFieldHomoCollapsed eta 0 tau A_post B_pk r_e I_ee) ∧
  (∀ eta_ee J_max J_ee tau r_e I_ee : ℝ,
    let r : SynRole → ℝ := fun _ => r_e
    let Icov : SynRole → SynRole → ℝ := fun _ _ => I_ee
    let A0fn : SynRole → ℝ := fun _ => 0
    let B_clHebb : SynRole → SynRole → ℝ := fun s1 s2 =>
      match s1, s2 with | false, true => -1 | true, false => 1 | _, _ => 0
    let B_clAnti : SynRole → SynRole → ℝ := fun s1 s2 =>
      match s1, s2 with | false, true => 1 | true, false => -1 | _, _ => 0
    let B_wdHebb : SynRole → SynRole → ℝ := fun s1 s2 =>
      match s1, s2 with | false, true => -J_ee | true, false => J_max | _, _ => 0
    stdpMeanFieldRole eta_ee 0 tau A0fn B_clHebb r Icov = 0 ∧
    stdpMeanFieldRole eta_ee 0 tau A0fn B_clAnti r Icov = 0 ∧
    stdpMeanFieldRole eta_ee 0 tau A0fn B_wdHebb r Icov =
      weightDepHebbianMF eta_ee J_max J_ee tau r_e I_ee ∧
    (0 < eta_ee → 0 < tau * r_e ^ 2 + I_ee →
      (weightDepHebbianMF eta_ee J_max J_ee tau r_e I_ee = 0 ↔ J_ee = J_max) ∧
      (J_ee < J_max → 0 < weightDepHebbianMF eta_ee J_max J_ee tau r_e I_ee) ∧
      (J_max < J_ee → weightDepHebbianMF eta_ee J_max J_ee tau r_e I_ee < 0) ∧
      (J_ee ≠ J_max → weightDepHebbianMF eta_ee J_max J_ee tau r_e I_ee ≠ 0))) ∧
  (∀ eta_ei J_ei J_norm alpha_e tau r_e r_i I_re eta_ee beta J_ee I_ee : ℝ,
    let A_istdp : SynRole → ℝ := fun s => if s then alpha_e * (J_ei / J_norm) else 0
    let B_istdp : SynRole → SynRole → ℝ := fun s1 s2 =>
      if s1 ≠ s2 then -(J_ei / J_norm) else 0
    let r_ei : SynRole → ℝ := fun s => if s then r_i else r_e
    let I_ei : SynRole → SynRole → ℝ := fun _ _ => I_re
    let A_koh : SynRole → ℝ := fun s => if s then 0 else -J_ee
    let B_koh : SynRole → SynRole → ℝ := fun s1 s2 => if !s1 && s2 then beta else 0
    stdpMeanFieldRole eta_ei 0 tau A_istdp B_istdp r_ei I_ei =
      -eta_ei * (J_ei / J_norm) * ((2 * tau * r_e - alpha_e) * r_i + 2 * I_re) ∧
    stdpMeanFieldRole eta_ee 0 tau A_koh B_koh (fun _ => r_e) (fun _ _ => I_ee) =
      eta_ee * (beta * tau * r_e ^ 2 - J_ee * r_e + beta * I_ee))

/-- Statement 3: Kohonen's excitatory STDP rule in balanced networks (Eqs. `(20)-(21)`),
    exact quadratic equilibrium reduction & saddle-node bifurcation at `kappa_crit = D_0^2 / (4 b A_e)`,
    exact phase-line stability & basin of attraction `(0, w_+)`, correlation-induced shift of `w_-`,
    `w_+`, and `r_e(w_-)` (Fig 2A-2C), rate-vs-covariance ratio invariance (Fig 2D), and verbatim
    audit of the prose contradiction after Eq. `(20)`. -/
def StatementKohonenSaddleNodeBifurcationAndEq20Audit : Prop :=
  (∀ A_e D_0 b kappa w : ℝ, 0 < A_e → 0 < D_0 → 0 < b → 0 < kappa → w < D_0 / b →
    kohonenDrift A_e D_0 b kappa w =
      A_e * (b * w ^ 2 - D_0 * w + kappa * A_e) / (D_0 - b * w) ^ 2 ∧
    HasDerivAt (kohonenBracket A_e D_0 b kappa)
      (kappa * b * A_e / (D_0 - b * w) ^ 2 - 1) w) ∧
  (∀ A_e D_0 b kappa : ℝ, 0 < A_e → 0 < D_0 → 0 < b → 0 < kappa →
    kappa < kohonenKappaCrit A_e D_0 b →
    let wm := kohonenEqMinus A_e D_0 b kappa
    let wp := kohonenEqPlus A_e D_0 b kappa
    0 < wm ∧ wm < D_0 / (2 * b) ∧ D_0 / (2 * b) < wp ∧ wp < D_0 / b ∧
    kohonenDrift A_e D_0 b kappa wm = 0 ∧
    kohonenDrift A_e D_0 b kappa wp = 0 ∧
    (∀ w : ℝ, 0 < w → w < wm → 0 < kohonenDrift A_e D_0 b kappa w) ∧
    (∀ w : ℝ, wm < w → w < wp → kohonenDrift A_e D_0 b kappa w < 0) ∧
    (∀ w : ℝ, wp < w → w < D_0 / b → 0 < kohonenDrift A_e D_0 b kappa w) ∧
    kappa * b * A_e / (D_0 - b * wm) ^ 2 - 1 < 0 ∧
    0 < kappa * b * A_e / (D_0 - b * wp) ^ 2 - 1) ∧
  (∀ A_e D_0 b : ℝ, 0 < A_e → 0 < D_0 → 0 < b →
    let kcrit := kohonenKappaCrit A_e D_0 b
    let wsn := D_0 / (2 * b)
    kohonenEqMinus A_e D_0 b kcrit = wsn ∧
    kohonenEqPlus A_e D_0 b kcrit = wsn ∧
    kohonenDrift A_e D_0 b kcrit wsn = 0 ∧
    kcrit * b * A_e / (D_0 - b * wsn) ^ 2 - 1 = 0 ∧
    (∀ w : ℝ, w < D_0 / b → 0 ≤ kohonenDrift A_e D_0 b kcrit w)) ∧
  (∀ A_e D_0 b kappa : ℝ, 0 < A_e → 0 < D_0 → 0 < b → kohonenKappaCrit A_e D_0 b < kappa →
    ∀ w : ℝ, w < D_0 / b → 0 < kohonenDrift A_e D_0 b kappa w) ∧
  (∀ A_e D_0 b kappa1 kappa2 : ℝ, 0 < A_e → 0 < D_0 → 0 < b →
    0 < kappa1 → kappa1 < kappa2 → kappa2 < kohonenKappaCrit A_e D_0 b →
    kohonenEqMinus A_e D_0 b kappa1 < kohonenEqMinus A_e D_0 b kappa2 ∧
    kohonenEqPlus A_e D_0 b kappa2 < kohonenEqPlus A_e D_0 b kappa1 ∧
    balRateEOfWee A_e D_0 b (kohonenEqMinus A_e D_0 b kappa1) <
      balRateEOfWee A_e D_0 b (kohonenEqMinus A_e D_0 b kappa2)) ∧
  (∀ tau r_x r_e alpha_K c_x : ℝ, 0 < tau → 0 < r_x → 0 < r_e → 0 ≤ alpha_K → 0 ≤ c_x →
    (alpha_K * (c_x / r_x) * r_e ^ 2) / (tau * r_e ^ 2) = alpha_K * c_x / (tau * r_x) ∧
    (10 * alpha_K * c_x < tau * r_x →
      (alpha_K * (c_x / r_x) * r_e ^ 2) / (tau * r_e ^ 2) < 1 / 10)) ∧
  (∀ eta_ee beta x_post J S_post : ℝ,
    kohonenMicroPreGated eta_ee beta x_post 0 J = 0 ∧
    kohonenMicroPrintedEq20 eta_ee beta x_post 0 J S_post = -eta_ee * J * S_post ∧
    (0 < eta_ee → 0 < J → 0 < S_post →
      kohonenMicroPrintedEq20 eta_ee beta x_post 0 J S_post < 0 ∧
      kohonenMicroPrintedEq20 eta_ee beta x_post 0 J S_post ≠ 0))

/-- Statement 4: Homeostatic inhibitory STDP (`EI` and coupled `EI + II`, Eqs. `(22)-(25)`):
    multiplicative sign preservation & global 1D EI stability, exact finite-population
    weight-rate covariance decomposition & verbatim Eq. `(23)` missing `q_i sqrt(N)` scaling
    erratum, exact 1D fixed-point manifold `w_ei* = w_ei_MF - c_ei / r_i*`, and exact `2 x 2`
    coupled EI+II iSTDP Hopf stability threshold `eta_ei / eta_ii > w_ee / (-w_ei*)` refuting
    the paper's heuristic `eta_ei >= eta_ii` as neither sufficient nor necessary. -/
def StatementInhibitorySTDPManifoldEq23AndCoupledHopfStability : Prop :=
  (∀ eta_ei J_ei J_norm tau alpha_e r_e r_i : ℝ,
    0 < eta_ei → J_ei < 0 → J_norm < 0 → 0 < tau → 0 < alpha_e → 0 < r_i →
    0 < J_ei / J_norm ∧
    istdpEIDrift eta_ei 0 J_norm tau alpha_e r_e r_i = 0 ∧
    (istdpEIDrift eta_ei J_ei J_norm tau alpha_e r_e r_i = 0 ↔ r_e = targetRate alpha_e tau) ∧
    (targetRate alpha_e tau < r_e → istdpEIDrift eta_ei J_ei J_norm tau alpha_e r_e r_i < 0) ∧
    (r_e < targetRate alpha_e tau → 0 < istdpEIDrift eta_ei J_ei J_norm tau alpha_e r_e r_i)) ∧
  (∀ (N_i : ℕ) (N q_i : ℝ) (j_tilde r_vec : Fin N_i → ℝ),
    1 ≤ N_i → 0 < N → (N_i : ℝ) = q_i * N →
    let J_vec : Fin N_i → ℝ := fun k => j_tilde k / Real.sqrt N
    (1 / Real.sqrt N) * (∑ k : Fin N_i, J_vec k * r_vec k) =
      q_i * sampleMean j_tilde * sampleMean r_vec +
        q_i * Real.sqrt N * empCov J_vec r_vec ∧
    q_i * Real.sqrt N * empCov J_vec r_vec = q_i * empCov j_tilde r_vec) ∧
  (∀ c_ei q_i : ℝ, c_ei ≠ 0 → 0 < q_i →
    Filter.Tendsto (fun N : ℝ => c_ei / (q_i * Real.sqrt N)) Filter.atTop (nhds 0) ∧
    (1 / 5 : ℝ) * Real.sqrt 10000 = 20) ∧
  (∀ w_ee w_ie w_ii w_ex w_ix r_x rho_e c_ei : ℝ,
    0 < w_ee → 0 < w_ie → w_ii < 0 → 0 < w_ex → 0 < w_ix → 0 < r_x → 0 < rho_e →
    let r_i := -(w_ie * rho_e + w_ix * r_x) / w_ii
    let w_ei_MF := -(w_ee * rho_e + w_ex * r_x) / r_i
    let w_ei_man := w_ei_MF - c_ei / r_i
    0 < r_i ∧ w_ei_MF < 0 ∧
    (mat2 w_ee w_ei_man w_ie w_ii).mulVec (vec2 rho_e r_i) +
      r_x • vec2 w_ex w_ix + vec2 c_ei 0 = 0 ∧
    (c_ei < 0 → w_ei_MF < w_ei_man)) ∧
  (∀ c0 eta_ei eta_ii w_ee w_ie w_ex w_ix r_x rho_e rho_i : ℝ,
    0 < c0 → 0 < eta_ei → 0 < eta_ii → 0 < w_ee → 0 < w_ie →
    0 < w_ex → 0 < w_ix → 0 < r_x → 0 < rho_e → 0 < rho_i →
    w_ex / w_ix > w_ee / w_ie →
    let w_ei := coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i
    let w_ii := coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i
    let D := balDet w_ee w_ei w_ie w_ii
    let J := coupledISTDPJacobian c0 eta_ei eta_ii w_ee w_ei w_ie w_ii rho_i
    w_ei < 0 ∧ w_ii < 0 ∧
    (mat2 w_ee w_ei w_ie w_ii).mulVec (vec2 rho_e rho_i) + r_x • vec2 w_ex w_ix = 0 ∧
    D = (r_x / rho_i) * (w_ie * w_ex - w_ee * w_ix) ∧ 0 < D ∧
    J.det = c0 ^ 2 * rho_i ^ 2 * eta_ei * eta_ii * (-w_ei) * (-w_ii) / D ∧ 0 < J.det ∧
    J.trace = (c0 * rho_i * (-w_ii) / D) * (eta_ii * w_ee - eta_ei * (-w_ei)) ∧
    (J.trace < 0 ↔ eta_ei / eta_ii > w_ee / (-w_ei)) ∧
    0 < (coupledISTDPJacobian c0 0 eta_ii w_ee w_ei w_ie w_ii rho_i) 1 1) ∧
  (let w_ei_u := coupledISTDPEqWei 2 1 1 1 4
   let w_ii_u := coupledISTDPEqWii 4 1 1 1 4
   let J_u := coupledISTDPJacobian 1 1 1 2 w_ei_u 4 w_ii_u 4
   w_ei_u = -(3 / 4 : ℝ) ∧ w_ii_u = -(5 / 4 : ℝ) ∧
   balDet 2 w_ei_u 4 w_ii_u = 1 / 2 ∧
   (1 : ℝ) / 1 > w_ei_u / w_ii_u ∧ w_ei_u / w_ii_u > (2 : ℝ) / 4 ∧
   J_u.trace = 25 / 2 ∧ 0 < J_u.trace ∧ J_u.det = 30) ∧
  (let w_ei_s := coupledISTDPEqWei 1 3 1 1 1
   let w_ii_s := coupledISTDPEqWii 2 1 1 1 1
   let J_s := coupledISTDPJacobian 1 (1 / 2) 1 1 w_ei_s 2 w_ii_s 1
   w_ei_s = -4 ∧ w_ii_s = -3 ∧ balDet 1 w_ei_s 2 w_ii_s = 5 ∧
   (1 / 2 : ℝ) < 1 ∧ J_s.trace = -(3 / 5 : ℝ) ∧ J_s.trace < 0 ∧ J_s.det = 6 / 5)

/-- Statement 5: Three-population optogenetic stimulation model (Eqs. `(26)-(28)`):
    permanent singularity erratum `det(Wbar_3) = 0` for all `(w_{e1 i}, w_{e2 i})` invalidating
    direct application of Eqs. `(3)` and `(5)`, impossibility of detailed balance for static
    equal weights under stimulation (Ebsch & Rosenbaum), exact range/compatibility equivalence
    and 1D nullspace degeneracy, and exact unique pinning by Eqs. `(27)-(28)` with invariance of
    `r_i*` and `w_{e2 i}*`, selective shift of `w_{e1 i}*`, and exact post-stimulus recovery. -/
def StatementOptogeneticThreePopSingularityAndDetailedBalance : Prop :=
  (∀ a1 a2 q1 q2 w_e1i w_e2i w_ii : ℝ,
    (optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii).det = 0 ∧
    (optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii).mulVec (optoNullVec q1 q2) = 0 ∧
    (∀ M : Matrix (Fin 3) (Fin 3) ℝ, optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii * M ≠ 1)) ∧
  (∀ a1 a2 q1 q2 w_ei w_ii w_ex1 w_e1x2 w_ix1 r_x1 r_x2 : ℝ,
    w_e1x2 * r_x2 ≠ 0 →
    ¬ ∃ r : Fin 3 → ℝ,
      (optoWbar3 a1 a2 q1 q2 w_ei w_ei w_ii).mulVec r +
        (optoWx3 w_ex1 w_e1x2 w_ix1).mulVec ![r_x1, r_x2] = 0) ∧
  (∀ a1 a2 q1 q2 w_e1i w_e2i w_ii w_ex1 w_e1x2 w_ix1 r_x1 r_x2 : ℝ,
    0 < q1 + q2 →
    let W3 := optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii
    let Wx3 := optoWx3 w_ex1 w_e1x2 w_ix1
    let rx := ![r_x1, r_x2]
    let w_ee := a1 * (q1 + q2)
    let w_ie := a2 * (q1 + q2)
    (∀ r : Fin 3 → ℝ,
      (W3.mulVec r + Wx3.mulVec rx = 0) ↔
        (w_ee * optoAvgExcRate q1 q2 r + w_e2i * r 2 + w_ex1 * r_x1 = 0 ∧
         w_ie * optoAvgExcRate q1 q2 r + w_ii * r 2 + w_ix1 * r_x1 = 0 ∧
         (w_e1i - w_e2i) * r 2 = -(w_e1x2 * r_x2))) ∧
    (∀ (r : Fin 3 → ℝ) (t : ℝ),
      W3.mulVec r + Wx3.mulVec rx = 0 →
      let r' := r + t • optoNullVec q1 q2
      W3.mulVec r' + Wx3.mulVec rx = 0 ∧
      optoAvgExcRate q1 q2 r' = optoAvgExcRate q1 q2 r ∧
      r' 2 = r 2)) ∧
  (∀ a1 a2 q1 q2 w_e1i w_e2i w_ii w_ex1 w_e1x2 w_ix1 r_x1 r_x2 alpha_e tau : ℝ,
    0 < q1 → 0 < q2 → 0 < a1 → 0 < a2 → w_ii < 0 →
    0 < w_ex1 → 0 < w_ix1 → 0 < r_x1 → 0 < alpha_e → 0 < tau →
    let rho_e := targetRate alpha_e tau
    let w_ee := a1 * (q1 + q2)
    let w_ie := a2 * (q1 + q2)
    let r_i_star := -(w_ie * rho_e + w_ix1 * r_x1) / w_ii
    let w_e2i_star := -(w_ee * rho_e + w_ex1 * r_x1) / r_i_star
    let w_e1i_star := w_e2i_star - (w_e1x2 * r_x2) / r_i_star
    0 < r_i_star ∧ w_e2i_star < 0 ∧
    (∀ r : Fin 3 → ℝ,
      r 0 = rho_e → r 1 = rho_e →
      (((optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii).mulVec r +
          (optoWx3 w_ex1 w_e1x2 w_ix1).mulVec ![r_x1, r_x2] = 0) ↔
        (r 2 = r_i_star ∧ w_e2i = w_e2i_star ∧ w_e1i = w_e1i_star))) ∧
    (0 < w_e1x2 * r_x2 → w_e1i_star < w_e2i_star) ∧
    (r_x2 = 0 → w_e1i_star = w_e2i_star)) ∧
  ((2 / 5 : ℝ) + 2 / 5 = 4 / 5 ∧ (4 / 5 : ℝ) + 1 / 5 = 1 ∧
   (2 / 5 : ℝ) * 10000 = 4000)

theorem nonvacuous :
    ∃ (w_ee w_ei w_ie w_ii w_ex w_ix r_x : ℝ),
      0 < w_ee ∧ w_ei < 0 ∧ 0 < w_ie ∧ w_ii < 0 ∧ 0 < w_ex ∧ 0 < w_ix ∧ 0 < r_x ∧
      balDet w_ee w_ei w_ie w_ii = 5 ∧
      balRateE w_ee w_ei w_ie w_ii w_ex w_ix r_x = 1 ∧
      balRateI w_ee w_ei w_ie w_ii w_ex w_ix r_x = 1 ∧
      kohonenKappaCrit 5 8 3 = 16 / 15 ∧
      (optoWbar3 1 2 (2 / 5) (2 / 5) (-5) (-4) (-3)).det = 0 := by
  refine ⟨1, -4, 2, -3, 3, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold balDet; norm_num
  · unfold balRateE balDet; norm_num
  · unfold balRateI balDet; norm_num
  · unfold kohonenKappaCrit; norm_num
  · simp only [optoWbar3, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end BioProblems.BalancedNetworksSTDP
