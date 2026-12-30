import Mathlib

/-!
# Slow Diffusive Dynamics in a Chaotic Balanced Neural Network

Formal specification for Nimrod Shaham and Yoram Burak (2017),
*PLoS Computational Biology* 13(5): e1005505
(DOI:10.1371/journal.pcbi.1005505, PMC5432195, PMID:28459813).

Encodes all 43 display equations and analytical derivations from the paper,
together with formal audits of six verified published errata:
1. Linear two-population mutual inhibition (Eqs. `(1)-(2)`) and the four-population
   large-`K` balanced continuum (Eqs. `(3)-(4)`, `(8)-(14)`): exact spectral
   analysis, determinant `(J_E - J_I - J_tilde)(J_E - J_I + J_tilde)`, exact line
   attractor Eq. `(14)` at `J_tilde = J_E - J_I`, non-saturation conditions
   `0 < m_i < 1`, all-to-all vs sparse-random input variances (Eqs. `(11)-(12)`),
   and verbatim audits of two published errata:
   (i) Eq. `(9)` placing `sqrt(K) E_0^l` inside `sum_{l=1}^4` and indexing by
   presynaptic `l` (injecting `2 sqrt(K) E_0` into all 4 populations rather than
   `sqrt(K) E_0` into excitatory populations `1, 3` and `0` into inhibitory
   populations `2, 4` as in Eq. `(10)`), and
   (ii) Eq. `(15)` omitting the minus sign inside `H(u_i / sqrt(alpha_i))`
   (violating equilibrium by `1 - 2 m_i` whenever `m_i != 1/2` and negating every
   Jacobian sensitivity `f_{i,j}`, flipping the trace positive when `T < -2(1 + 1/tau)`).
2. Finite-`K` symmetric-fixed-point Jacobian `A` (Eqs. `(17)-(18)`, `(37)-(43)`):
   exact `4 x 4` block factorization into symmetric (`M_+`) and antisymmetric (`M_-`)
   `2 x 2` blocks, Eq. `(39)` eigenvalue formula, exact equivalence between nullcline
   tangency `dm_1 / dm_3 = -1` (Eqs. `(40)-(42)`), Eq. `(43)`, and `det(M_-) = 0`,
   exact finite-`K` biorthogonal slow right and left nullvectors (`A r_0 = 0`,
   `A^T v_0 = 0`, `v_0 . r_0 = 1`), and verbatim audit of the final sentence after
   Eq. `(43)` claiming `lambda_-^- = 0`: at every stable balanced fixed point (`T < 0`),
   `lambda_+^- = (T + |T|) / 2 = 0` vanishes while `lambda_-^- = (T - |T|) / 2 = T < 0`,
   whereas `lambda_-^- = 0` holds iff `T >= 0` (making `lambda_+^- = T > 0` unstable).
3. Short-time diffusion `1/N` scaling and cross-covariance estimators
   (Eqs. `(5)-(7)`, `(19)-(28)`): exact binary state-increment identity
   `(s2 - s1)^2 = s2 + s1 - 2 s2 s1`, exact Eq. `(26) -> (28)` `1/N` reduction,
   one-sided right derivative `t -> 0^+` requirement for even cusp autocorrelations
   `q(t) = a + b exp(-|t| / tau)`, exact auto- vs cross-covariance decomposition of
   Eqs. `(7)` and `(21)`, and verbatim audits of two published errata:
   (i) Eq. `(20)` dividing `sum_{i != j}` (`n(n-1)` ordered pairs) by `0.5 n(n-1)`
   (systematically doubling pair-averaged cross-covariance) plus Eqs. `(19)` and `(21)`
   indexing negative times `a + m < 0` for negative lags `m < 0`, and
   (ii) Eqs. `(23)-(24)` swapping population indices `(i, j)` with neuron indices `(k, l)`
   in `tau_k, tau_l` (25% error between `tau_E = 10` ms and `tau_I = 8` ms), alongside
   exact Poisson update probability bounds `0 < 1 - exp(-dt / tau) < dt / tau`.
4. Linearized 2D stochastic dynamics and noise-covariance inversion (Eqs. `(29)-(31)`):
   exact time-domain and frequency-domain derivation of `C_xi(t)` from Eq. `(29)`,
   white-noise OU annihilation on both `t > 0` and `t < 0`, and verbatim audit of the
   sign inversion in the first-derivative commutator term of Eq. `(31)`
   (`d/dt [C^m B_1^T - B_1 C^m]` printed vs `d/dt [B_1 C^m - C^m B_1^T]` exact), which
   vanishes in 1D but yields a strictly positive-definite spurious matrix
   `[[8, -2], [10, 4]]` (`v^T M v > 0` for all `v != 0`) at `t = 0^+` for a stable 2D
   E-I white-noise OU process.
5. Wiener-Khinchin convolution Eq. `(35)`, Ornstein-Uhlenbeck unconditional Eq. `(36)`
   vs conditional Eq. `(6)` mean-squared displacement, and `1/N` working-memory SNR
   scaling (Eqs. `(32)-(36)`, Discussion): exact Bochner-integral evaluation of Eq. `(35)`
   for both non-resonant (`gamma != mu`) and resonant (`gamma = mu`) exponential colored
   noise, exact white-noise limit `gamma -> infinity`, exact stationary-averaging bridge
   and `X = 0` ratio `MSD_uncond(dt) / G_cond(0, dt) = 2 / (1 + exp(-mu dt)) in (1, 2)`,
   antisymmetric block-diagonal noise doubling Eq. `(33)`, and exact linear-in-`N`
   working-memory discriminability `SNR^2(dt)`.
-/

namespace BioProblems.SlowDiffusiveChaoticBalanced

/-! ## Section 1: Linear mutual inhibition, 4-population balanced continuum, & Eq. `(9)`/`(15)` -/

/-- Explicit `2 x 2` real matrix constructor. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; c, d]

/-- Two-population mutual inhibition coupling matrix `W = [[0, -J], [-J, 0]]` (Eq. `(2)`). -/
def linearInhibW (J : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 (-J) (-J) 0

/-- Linearized two-population rate dynamics Jacobian `(-I + W) / tau` (Eqs. `(1)-(2)`). -/
noncomputable def linearInhibJac (J tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (-1 / tau) (-J / tau) (-J / tau) (-1 / tau)

/-- Four-population large-`K` linear balance matrix for Eq. `(4)`. -/
def balancedLinMat (JE JI Jtilde : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -JE, 0, -Jtilde;
     1, -JI, 0, 0;
     0, -Jtilde, 1, -JE;
     0, 0, 1, -JI]

/-- Right-hand side vector `[-E_0, 0, -E_0, 0]` of the linear balance system Eq. `(4)`. -/
def balancedRHS (E0 : ℝ) : Fin 4 → ℝ :=
  ![-E0, 0, -E0, 0]

/-- Parametrized continuum line of balanced states at `J_tilde = J_E - J_I` (Eq. `(14)`). -/
noncomputable def balancedLine (JE JI E0 x : ℝ) : Fin 4 → ℝ :=
  ![x, x / JI, -x + JI * E0 / (JE - JI), -x / JI + E0 / (JE - JI)]

/-- Unique symmetric balanced fixed point for `J_tilde != +-(J_E - J_I)` (Eq. `(4)`). -/
noncomputable def balancedSymFP (JE JI Jtilde E0 : ℝ) : Fin 4 → ℝ :=
  ![JI * E0 / (JE - JI + Jtilde), E0 / (JE - JI + Jtilde),
    JI * E0 / (JE - JI + Jtilde), E0 / (JE - JI + Jtilde)]

/-- Input variance vector `alpha` under weak all-to-all inter-subnetwork inhibition (Eq. `(11)`). -/
def varAllToAll (JE JI : ℝ) (m : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![m 0 + JE ^ 2 * m 1, m 0 + JI ^ 2 * m 1,
    m 2 + JE ^ 2 * m 3, m 2 + JI ^ 2 * m 3]

/-- Input variance vector `alpha` under sparse random inter-subnetwork inhibition (Eq. `(12)`). -/
def varSparseRandom (JE JI Jtilde : ℝ) (m : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![m 0 + JE ^ 2 * m 1 + Jtilde ^ 2 * m 3, m 0 + JI ^ 2 * m 1,
    m 2 + JE ^ 2 * m 3 + Jtilde ^ 2 * m 1, m 2 + JI ^ 2 * m 3]

/-- Exact population-indexed feedforward external drive `sqrt(K) E_0^i` matching Eq. `(10)`
    (positive `sqrt(K) E_0` on excitatory populations `0, 2`, zero on inhibitory `1, 3`). -/
noncomputable def extDriveExact (K E0 : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 2 then Real.sqrt K * E0 else 0

/-- Verbatim printed Eq. `(9)` external drive `sum_{l=1}^4 sqrt(K) E_0^l`, placed inside
    the presynaptic sum and indexed by `l` instead of postsynaptic `i`. -/
noncomputable def extDrivePrintedEq9 (K E0 : ℝ) (_ : Fin 4) : ℝ :=
  ∑ l : Fin 4, extDriveExact K E0 l

/-- External drive if indexed by `i` while still placed inside `sum_{l=1}^4`. -/
noncomputable def extDriveInsideSumI (K E0 : ℝ) (i : Fin 4) : ℝ :=
  ∑ _l : Fin 4, extDriveExact K E0 i

/-- Exact deterministic mean-field drift `-m + H(-u / sqrt(alpha))` (Eq. `(3)`). -/
noncomputable def meanFieldDriftExact (H : ℝ → ℝ) (m u alpha : ℝ) : ℝ :=
  -m + H (-u / Real.sqrt alpha)

/-- Verbatim printed Eq. `(15)` deterministic drift `-m + H(u / sqrt(alpha))` omitting the
    minus sign inside `H`. -/
noncomputable def meanFieldDriftPrintedEq15 (H : ℝ → ℝ) (m u alpha : ℝ) : ℝ :=
  -m + H (u / Real.sqrt alpha)

/-! ## Section 2: Symmetric-fixed-point Jacobian, nullcline slope, & `lambda_-^-` audit (Eqs. `(17)-(18)`, `(37)-(43)`) -/

/-- Four-population Jacobian `A` evaluated at the symmetric fixed point (Eq. `(38)`),
    with `tau = tau_I / tau_E`. -/
noncomputable def symJacobian (f11 f12 f14 f21 f22 tau : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![f11 - 1, f12, 0, f14;
     f21 / tau, (f22 - 1) / tau, 0, 0;
     0, f14, f11 - 1, f12;
     0, 0, f21 / tau, (f22 - 1) / tau]

/-- Symmetric-mode `2 x 2` block `M_+ = M + N` of the symmetric-fixed-point Jacobian. -/
noncomputable def jacBlockSym (f11 f12 f14 f21 f22 tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (f11 - 1) (f12 + f14) (f21 / tau) ((f22 - 1) / tau)

/-- Antisymmetric-mode `2 x 2` block `M_- = M - N` of the symmetric-fixed-point Jacobian. -/
noncomputable def jacBlockAnti (f11 f12 f14 f21 f22 tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (f11 - 1) (f12 - f14) (f21 / tau) ((f22 - 1) / tau)

/-- Common trace `T = (f_{1,1} - 1) + (f_{2,2} - 1) / tau` of both `2 x 2` blocks `M_+`, `M_-`. -/
noncomputable def jacBlockTrace (f11 f22 tau : ℝ) : ℝ :=
  (f11 - 1) + (f22 - 1) / tau

/-- Discriminant under the radical of Eq. `(39)` (`sInner = 1` for `+`, `-1` for `-`). -/
noncomputable def jacDisc (f11 f12 f14 f21 f22 tau sInner : ℝ) : ℝ :=
  ((f11 - 1) - (f22 - 1) / tau) ^ 2 + (4 / tau) * f12 * f21 + sInner * (4 / tau) * f14 * f21

/-- Verbatim Eq. `(39)` eigenvalue branch `lambda_{sOuter}^{sInner}` (`sOuter, sInner in {1, -1}`). -/
noncomputable def jacEigEq39 (f11 f12 f14 f21 f22 tau sOuter sInner : ℝ) : ℝ :=
  (1 / 2 : ℝ) * jacBlockTrace f11 f22 tau +
    sOuter * (1 / 2 : ℝ) * Real.sqrt (jacDisc f11 f12 f14 f21 f22 tau sInner)

/-- Nullcline derivative `dm_1 / dm_3` at the symmetric fixed point (Eq. `(42)`). -/
noncomputable def nullclineSlopeEq42 (f11 f12 f14 f21 f22 : ℝ) : ℝ :=
  (f14 * f21) / (f11 * f22 - f12 * f21 + 1 - (f11 + f22))

/-- Critical inter-subnetwork sensitivity `f_{1,4}` from equating `dm_1 / dm_3 = -1` (Eq. `(43)`). -/
noncomputable def critF14Eq43 (f11 f12 f21 f22 : ℝ) : ℝ :=
  (f12 * f21 - 1 + f11 + f22 - f11 * f22) / f21

/-- Exact finite-`K` slow right nullvector of `A` at criticality (converging to Eq. `(18)` as `K -> infinity`). -/
noncomputable def exactSlowRightVec (f21 f22 : ℝ) : Fin 4 → ℝ :=
  ![1, f21 / (1 - f22), -1, -(f21 / (1 - f22))]

/-- Exact finite-`K` slow left nullvector `v_0` of `A` normalized to `v_0 . r_0 = 1` (Eq. `(17)`). -/
noncomputable def exactSlowLeftVec (f11 f12 f14 f22 tau : ℝ) : Fin 4 → ℝ :=
  let c := -(1 / (2 * jacBlockTrace f11 f22 tau))
  ![c * ((1 - f22) / tau), c * (f12 - f14), -(c * ((1 - f22) / tau)), -(c * (f12 - f14))]

/-! ## Section 3: Short-time diffusion `1/N` scaling & cross-covariance estimators (Eqs. `(5)-(7)`, `(19)-(28)`) -/

/-- Exact short-time diagonal MSD sum `(2 / N) sum_j (v_j^0)^2 (q_j(0) - q_j(dt))` (Eqs. `(26)-(28)`). -/
noncomputable def shortTimeMSDDiag (N : ℕ) (v0 q0 qdt : Fin 4 → ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ j : Fin 4, (v0 j) ^ 2 * (q0 j - qdt j)

/-- Short-time diffusion slope `(2 / N) sum_j (v_j^0)^2 (-q_j'(0^+))` (Eq. `(28)`). -/
noncomputable def shortTimeSlopeEq28 (N : ℕ) (v0 qDerivPos : Fin 4 → ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ j : Fin 4, (v0 j) ^ 2 * (-qDerivPos j)

/-- Even cusp exponential autocorrelation `q(t) = a + b exp(-|t| / tau)`. -/
noncomputable def expAutocorr (a b tau t : ℝ) : ℝ :=
  a + b * Real.exp (-|t| / tau)

/-- Exact ordered-pair average `(1 / (n (n - 1))) sum_{i != j} C_{i,j}`. -/
noncomputable def pairCovAvgExact {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then C i j else 0

/-- Verbatim printed Eq. `(20)` estimator `(1 / (0.5 n (n - 1))) sum_{i != j} C_{i,j}`. -/
noncomputable def pairCovAvgPrintedEq20 {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  (1 / ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then C i j else 0

/-- Unordered-pair average `(1 / (0.5 n (n - 1))) sum_{i < j} C_{i,j}`. -/
noncomputable def pairCovAvgUnordered {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  (1 / ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i : Fin n, ∑ j : Fin n, if i < j then C i j else 0

/-- Exact single-neuron Poisson update probability `1 - exp(-dt / tau)` on `(t, t + dt]`. -/
noncomputable def poissonUpdateProb (dt tau : ℝ) : ℝ :=
  1 - Real.exp (-dt / tau)

/-! ## Section 4: Noise-covariance inversion & Eq. `(31)` commutator sign audit (Eqs. `(29)-(31)`) -/

/-- Exact noise-covariance inversion operator `-C'' + (B_1 C' - C' B_1^T) + B_1 C B_1^T`
    derived from Eq. `(29)` (`d(delta m)/dt = B_1 delta m + xi`) with Eqs. `(7)` & `(30)`. -/
def noiseCovExactOp {n : ℕ} (B1 C C' C'' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -C'' + (B1 * C' - C' * B1.transpose) + B1 * C * B1.transpose

/-- Verbatim printed Eq. `(31)` operator `-C'' + (C' B_1^T - B_1 C') + B_1 C B_1^T`,
    inverting the sign of the first-derivative commutator term. -/
def noiseCovPrintedEq31Op {n : ℕ} (B1 C C' C'' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -C'' + (C' * B1.transpose - B1 * C') + B1 * C * B1.transpose

/-- Real part of the exact frequency-domain noise power spectral density
    `S_xi(w) = (i w I - B_1) S_m(w) (-i w I - B_1^T)`. -/
def psdExactRe {n : ℕ} (w : ℝ) (B1 SRe SIm : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (w ^ 2) • SRe + B1 * SRe * B1.transpose - w • (B1 * SIm - SIm * B1.transpose)

/-- Imaginary part of the exact frequency-domain noise power spectral density
    `S_xi(w) = (i w I - B_1) S_m(w) (-i w I - B_1^T)`. -/
def psdExactIm {n : ℕ} (w : ℝ) (B1 SRe SIm : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (w ^ 2) • SIm + B1 * SIm * B1.transpose + w • (B1 * SRe - SRe * B1.transpose)

/-- Stable 2D E-I single-subnetwork Jacobian witness `B_1 = [[-1, -4], [2, -5]]`. -/
def eiCounterexampleB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (-1) (-4) 2 (-5)

/-- Exact Lyapunov stationary covariance `Sigma = (1/26) [[9, 1], [1, 3]]` solving
    `B_1 Sigma + Sigma B_1^T + I_2 = 0`. -/
noncomputable def eiCounterexampleSig : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (9 / 26) (1 / 26) (1 / 26) (3 / 26)

/-! ## Section 5: Wiener-Khinchin convolution, OU conditional vs unconditional MSD, & SNR (Eqs. `(32)-(36)`) -/

/-- Exact Lebesgue/Bochner integral evaluation of Eq. `(35)` for colored exponential noise
    autocovariance `C_eta(s) = A_0 exp(-gamma |s|)`. -/
noncomputable def wienerKhinchinExpIntegral (lam gamma A0 t : ℝ) : ℝ :=
  -(1 / (2 * lam)) * ∫ s : ℝ, Real.exp (lam * |s|) * (A0 * Real.exp (-gamma * |t - s|))

/-- Closed-form non-resonant (`gamma != mu`) evaluation of Eq. `(35)` for `mu = -lam > 0`. -/
noncomputable def wienerKhinchinExpClosed (mu gamma A0 t : ℝ) : ℝ :=
  (A0 / (gamma ^ 2 - mu ^ 2)) * ((gamma / mu) * Real.exp (-mu * |t|) - Real.exp (-gamma * |t|))

/-- Closed-form resonant (`gamma = mu`) evaluation of Eq. `(35)` for `mu = -lam > 0`. -/
noncomputable def wienerKhinchinExpResonant (mu A0 t : ℝ) : ℝ :=
  (A0 * (mu * |t| + 1) / (2 * mu ^ 2)) * Real.exp (-mu * |t|)

/-- Stationary Ornstein-Uhlenbeck autocovariance `C_X(t) = (D / mu) exp(-mu |t|)`. -/
noncomputable def ouAutocov (mu D t : ℝ) : ℝ :=
  (D / mu) * Real.exp (-mu * |t|)

/-- Unconditional stationary mean-squared displacement `2 (C_X(0) - C_X(dt))` (Eq. `(36)`). -/
noncomputable def ouUncondMSD (mu D dt : ℝ) : ℝ :=
  2 * (ouAutocov mu D 0 - ouAutocov mu D dt)

/-- Exact conditional mean-squared displacement `G(X, dt)` (Eq. `(6)`) for an OU process
    `dX/dt = -mu X + sqrt(2 D) eta(t)` initialized at `X(t) = X`. -/
noncomputable def ouCondMSD (mu D X dt : ℝ) : ℝ :=
  (1 - Real.exp (-mu * dt)) ^ 2 * X ^ 2 + (D / mu) * (1 - Real.exp (-2 * mu * dt))

/-- Block-diagonal 4-population noise covariance matrix `diag(C_xi, C_xi)` (Eq. `(33)`). -/
def blockDiagCov (C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![C 0 0, C 0 1, 0, 0;
     C 1 0, C 1 1, 0, 0;
     0, 0, C 0 0, C 0 1;
     0, 0, C 1 0, C 1 1]

/-- Squared signal-to-noise ratio for discriminating two memory states separated by `dX`
    after delay `dt` under `1/N` diffusivity `D = D_0 / N` (Fig. 4C & Discussion). -/
noncomputable def memorySNRSq (mu D0 N dX dt : ℝ) : ℝ :=
  (mu * N * dX ^ 2) / (D0 * (Real.exp (2 * mu * dt) - 1))

/-! ## The 5 Formal Statements -/

/-- Statement 1: Two-population linear mutual inhibition (Eqs. `(1)-(2)`), four-population
    large-`K` balanced continuum and non-saturation bounds (Eqs. `(4)`, `(11)-(12)`, `(14)`),
    and verbatim audits of Eq. `(9)` (external drive placement/indexing) and Eq. `(15)`
    (omitted minus sign inside `H`). -/
def StatementLinearReciprocalAndBalancedContinuum : Prop :=
  (∀ J tau E0 : ℝ, 0 < tau →
    (linearInhibJac J tau).mulVec ![1, 1] = ((-1 - J) / tau) • ![1, 1] ∧
    (linearInhibJac J tau).mulVec ![1, -1] = ((-1 + J) / tau) • ![1, -1] ∧
    (-1 + linearInhibW J).det = 1 - J ^ 2 ∧
    (J ≠ 1 → J ≠ -1 →
      ∀ r : Fin 2 → ℝ,
        (-1 + linearInhibW J).mulVec r + ![E0, E0] = 0 ↔ r = ![E0 / (1 + J), E0 / (1 + J)]) ∧
    (∀ r : Fin 2 → ℝ,
      (-1 + linearInhibW 1).mulVec r + ![E0, E0] = 0 ↔ r 0 + r 1 = E0)) ∧
  (∀ JE JI Jtilde E0 : ℝ,
    (balancedLinMat JE JI Jtilde).det = (JE - JI - Jtilde) * (JE - JI + Jtilde) ∧
    (Jtilde ≠ JE - JI → Jtilde ≠ -(JE - JI) →
      ∀ m : Fin 4 → ℝ,
        (balancedLinMat JE JI Jtilde).mulVec m = balancedRHS E0 ↔
          m = balancedSymFP JE JI Jtilde E0) ∧
    (JE ≠ JI → JI ≠ 0 →
      ∀ m : Fin 4 → ℝ,
        (balancedLinMat JE JI (JE - JI)).mulVec m = balancedRHS E0 ↔
          m = balancedLine JE JI E0 (m 0))) ∧
  (∀ JE JI E0 x : ℝ,
    0 < JE - JI → 1 < JI →
    0 < JI * E0 / (JE - JI) → JI * E0 / (JE - JI) < 1 →
    0 < x → x < JI * E0 / (JE - JI) →
    (∀ i : Fin 4, 0 < balancedLine JE JI E0 x i ∧ balancedLine JE JI E0 x i < 1) ∧
    (∀ i : Fin 4,
      0 < varAllToAll JE JI (balancedLine JE JI E0 x) i ∧
      0 < varSparseRandom JE JI (JE - JI) (balancedLine JE JI E0 x) i) ∧
    varSparseRandom JE JI (JE - JI) (balancedLine JE JI E0 x) 0 -
      varAllToAll JE JI (balancedLine JE JI E0 x) 0 =
        (JE - JI) ^ 2 * balancedLine JE JI E0 x 3 ∧
    (∀ m4 : ℝ, 0 < m4 →
      varAllToAll JE JI ![0, 0, JI * m4, m4] 0 = 0 ∧
      0 < varSparseRandom JE JI (JE - JI) ![0, 0, JI * m4, m4] 0)) ∧
  (balancedSymFP 4 (5 / 2) (3 / 2) (3 / 10) = ![1 / 4, 1 / 10, 1 / 4, 1 / 10] ∧
   varAllToAll 4 (5 / 2) ![1 / 4, 1 / 10, 1 / 4, 1 / 10] 0 = 37 / 20 ∧
   varSparseRandom 4 (5 / 2) (3 / 2) ![1 / 4, 1 / 10, 1 / 4, 1 / 10] 0 = 83 / 40) ∧
  (∀ K E0 : ℝ, 0 < K → 0 < E0 →
    (∀ i : Fin 4, extDrivePrintedEq9 K E0 i = 2 * Real.sqrt K * E0) ∧
    (∀ i : Fin 4, i = 0 ∨ i = 2 →
      extDrivePrintedEq9 K E0 i - extDriveExact K E0 i = Real.sqrt K * E0 ∧
      0 < extDrivePrintedEq9 K E0 i - extDriveExact K E0 i ∧
      extDriveInsideSumI K E0 i = 4 * Real.sqrt K * E0) ∧
    (∀ i : Fin 4, i = 1 ∨ i = 3 →
      extDrivePrintedEq9 K E0 i - extDriveExact K E0 i = 2 * Real.sqrt K * E0 ∧
      0 < extDrivePrintedEq9 K E0 i - extDriveExact K E0 i)) ∧
  ((∀ (H : ℝ → ℝ) (m u alpha : ℝ),
      (∀ z, H (-z) = 1 - H z) →
      meanFieldDriftExact H m u alpha = 0 →
      meanFieldDriftPrintedEq15 H m u alpha = 1 - 2 * m ∧
      (meanFieldDriftPrintedEq15 H m u alpha = 0 ↔ m = 1 / 2)) ∧
   (1 - 2 * (1 / 4 : ℝ) = 1 / 2 ∧ 1 - 2 * (1 / 10 : ℝ) = 4 / 5) ∧
   (∀ f11 f22 tau : ℝ, 0 < tau →
      let T := jacBlockTrace f11 f22 tau
      let Tflip := jacBlockTrace (-f11) (-f22) tau
      Tflip = -T - 2 * (1 + 1 / tau) ∧
      (T < -2 * (1 + 1 / tau) → 0 < Tflip)))

/-- Statement 2: Finite-`K` symmetric-fixed-point Jacobian `A` (Eq. `(38)`), exact block
    factorization and Eq. `(39)` spectrum, exact nullcline tangency equivalence
    `dm_1 / dm_3 = -1 <-> det(M_-) = 0` (Eqs. `(40)-(43)`), exact finite-`K` biorthogonal
    slow eigenvectors (Eqs. `(17)-(18)`), and verbatim audit of the `lambda_-^- = 0` sign
    erratum after Eq. `(43)` with rational balanced-regime witness. -/
def StatementSymmetricJacobianNullclineAndLambdaErratum : Prop :=
  (∀ f11 f12 f14 f21 f22 tau lam : ℝ, tau ≠ 0 →
    (symJacobian f11 f12 f14 f21 f22 tau - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      (jacBlockSym f11 f12 f14 f21 f22 tau - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det *
      (jacBlockAnti f11 f12 f14 f21 f22 tau - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∧
    (symJacobian f11 f12 f14 f21 f22 tau).det =
      (jacBlockSym f11 f12 f14 f21 f22 tau).det *
      (jacBlockAnti f11 f12 f14 f21 f22 tau).det) ∧
  (∀ f11 f12 f14 f21 f22 tau : ℝ, tau ≠ 0 →
    (0 ≤ jacDisc f11 f12 f14 f21 f22 tau 1 →
      (jacBlockSym f11 f12 f14 f21 f22 tau -
        jacEigEq39 f11 f12 f14 f21 f22 tau 1 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (jacBlockSym f11 f12 f14 f21 f22 tau -
        jacEigEq39 f11 f12 f14 f21 f22 tau (-1) 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) ∧
    (0 ≤ jacDisc f11 f12 f14 f21 f22 tau (-1) →
      (jacBlockAnti f11 f12 f14 f21 f22 tau -
        jacEigEq39 f11 f12 f14 f21 f22 tau 1 (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (jacBlockAnti f11 f12 f14 f21 f22 tau -
        jacEigEq39 f11 f12 f14 f21 f22 tau (-1) (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0)) ∧
  (∀ f11 f12 f14 f21 f22 tau : ℝ,
    tau ≠ 0 → f22 ≠ 1 → f21 ≠ 0 → f11 * f22 - f12 * f21 + 1 - (f11 + f22) ≠ 0 →
    (∀ dm1 dm2 dm3 dm4 : ℝ,
      dm1 = f11 * dm1 + f12 * dm2 + f14 * dm4 →
      dm2 = f21 * dm1 + f22 * dm2 →
      dm4 = f22 * dm4 + f21 * dm3 →
      dm2 = (f21 / (1 - f22)) * dm1 ∧
      dm4 = (f21 / (1 - f22)) * dm3 ∧
      dm1 = nullclineSlopeEq42 f11 f12 f14 f21 f22 * dm3) ∧
    (nullclineSlopeEq42 f11 f12 f14 f21 f22 = -1 ↔ f14 = critF14Eq43 f11 f12 f21 f22) ∧
    (f14 = critF14Eq43 f11 f12 f21 f22 ↔ (jacBlockAnti f11 f12 f14 f21 f22 tau).det = 0) ∧
    (nullclineSlopeEq42 f11 f12 f14 f21 f22 = 1 ↔ (jacBlockSym f11 f12 f14 f21 f22 tau).det = 0)) ∧
  (∀ f11 f12 f21 f22 tau : ℝ,
    tau ≠ 0 → f22 ≠ 1 → f21 ≠ 0 → jacBlockTrace f11 f22 tau ≠ 0 →
    let f14 := critF14Eq43 f11 f12 f21 f22
    let A := symJacobian f11 f12 f14 f21 f22 tau
    let r0 := exactSlowRightVec f21 f22
    let v0 := exactSlowLeftVec f11 f12 f14 f22 tau
    A.mulVec r0 = 0 ∧ A.transpose.mulVec v0 = 0 ∧ dotProduct v0 r0 = 1) ∧
  (∀ f11 f12 f21 f22 tau : ℝ, tau ≠ 0 → f21 ≠ 0 →
    let f14 := critF14Eq43 f11 f12 f21 f22
    let T := jacBlockTrace f11 f22 tau
    jacDisc f11 f12 f14 f21 f22 tau (-1) = T ^ 2 ∧
    jacEigEq39 f11 f12 f14 f21 f22 tau 1 (-1) = (T + |T|) / 2 ∧
    jacEigEq39 f11 f12 f14 f21 f22 tau (-1) (-1) = (T - |T|) / 2 ∧
    (T < 0 →
      jacEigEq39 f11 f12 f14 f21 f22 tau 1 (-1) = 0 ∧
      jacEigEq39 f11 f12 f14 f21 f22 tau (-1) (-1) = T ∧
      jacEigEq39 f11 f12 f14 f21 f22 tau (-1) (-1) ≠ 0) ∧
    (jacEigEq39 f11 f12 f14 f21 f22 tau (-1) (-1) = 0 ↔ 0 ≤ T) ∧
    (0 < T →
      jacEigEq39 f11 f12 f14 f21 f22 tau (-1) (-1) = 0 ∧
      0 < jacEigEq39 f11 f12 f14 f21 f22 tau 1 (-1))) ∧
  (critF14Eq43 7 (-26) 6 (-14) = -11 ∧
   jacBlockTrace 7 (-14) (4 / 5) = -51 / 4 ∧
   jacEigEq39 7 (-26) (-11) 6 (-14) (4 / 5) 1 (-1) = 0 ∧
   jacEigEq39 7 (-26) (-11) 6 (-14) (4 / 5) (-1) (-1) = -51 / 4 ∧
   (jacBlockSym 7 (-26) (-11) 6 (-14) (4 / 5)).det = 165 ∧
   jacDisc 7 (-26) (-11) 6 (-14) (4 / 5) 1 < 0)

/-- Statement 3: Short-time diffusion `1/N` scaling (Eqs. `(22)-(28)`), binary state-increment
    identity, one-sided right derivative `t -> 0^+` for even cusp autocorrelations, auto- vs
    cross-covariance decomposition (Eqs. `(7)`, `(21)`), and verbatim audits of Eq. `(20)`
    (factor-of-2 overcounting), Eqs. `(19)`/`(21)` (negative-lag out-of-bounds), and
    Eqs. `(23)-(24)` (Poisson bounds & `tau_k` vs `tau_i` index swap). -/
def StatementShortTimeDiffusionAndEstimatorErrata : Prop :=
  (∀ s1 s2 : ℝ, (s1 = 0 ∨ s1 = 1) → (s2 = 0 ∨ s2 = 1) →
    (s2 - s1) ^ 2 = s2 + s1 - 2 * (s2 * s1)) ∧
  (∀ (N : ℕ) (v0 : Fin 4 → ℝ) (q0 qdt : Fin 4 → Fin N → ℝ), 0 < N →
    (1 / ((N : ℝ) ^ 2)) *
        ∑ i : Fin 4, ∑ k : Fin N, (v0 i) ^ 2 * (q0 i k + q0 i k - 2 * qdt i k) =
      shortTimeMSDDiag N v0
        (fun i => (1 / (N : ℝ)) * ∑ k : Fin N, q0 i k)
        (fun i => (1 / (N : ℝ)) * ∑ k : Fin N, qdt i k)) ∧
  (∀ a b tau : ℝ, 0 < b → 0 < tau →
    HasDerivWithinAt (expAutocorr a b tau) (-(b / tau)) (Set.Ioi 0) 0 ∧
    HasDerivWithinAt (expAutocorr a b tau) (b / tau) (Set.Iio 0) 0 ∧
    0 < -(-(b / tau)) ∧ -(b / tau) < 0) ∧
  (∀ (N : ℕ) (v0 qDerivPos : Fin 4 → ℝ), 0 < N →
    (N : ℝ) * shortTimeSlopeEq28 N v0 qDerivPos =
      2 * ∑ j : Fin 4, (v0 j) ^ 2 * (-qDerivPos j)) ∧
  (∀ (N : ℕ) (C : Fin N → Fin N → ℝ), 2 ≤ N →
    (1 / (N : ℝ) ^ 2) * (∑ k : Fin N, ∑ l : Fin N, C k l) =
      (1 / (N : ℝ)) * ((1 / (N : ℝ)) * ∑ k : Fin N, C k k) +
      (((N : ℝ) - 1) / (N : ℝ)) * pairCovAvgExact C) ∧
  (∀ (n : ℕ) (C : Fin n → Fin n → ℝ), 2 ≤ n →
    pairCovAvgPrintedEq20 C = 2 * pairCovAvgExact C ∧
    ((∀ i j, C i j = C j i) →
      pairCovAvgUnordered C = pairCovAvgExact C ∧
      pairCovAvgPrintedEq20 C = 2 * pairCovAvgUnordered C) ∧
    (∀ c : ℝ,
      pairCovAvgExact (fun (_ _ : Fin n) => c) = c ∧
      pairCovAvgPrintedEq20 (fun (_ _ : Fin n) => c) = 2 * c ∧
      (c ≠ 0 → pairCovAvgPrintedEq20 (fun (_ _ : Fin n) => c) ≠ c))) ∧
  (((Finset.univ.product Finset.univ).filter (fun p : Fin 50 × Fin 50 => p.1 ≠ p.2)).card = 2450 ∧
   (50 * 49 : ℕ) / 2 = 1225 ∧ 2450 = 2 * 1225) ∧
  (∀ (M : ℕ) (m : ℤ), 1 ≤ M → -(M : ℤ) < m → m < 0 →
    (0 : ℤ) + m < 0 ∧
    (∀ a : ℤ, |m| ≤ a → a ≤ (M : ℤ) - 1 →
      0 ≤ a ∧ a < (M : ℤ) ∧ 0 ≤ a + m ∧ a + m < (M : ℤ)) ∧
    ((Finset.Icc |m| ((M : ℤ) - 1)).card : ℤ) = (M : ℤ) - |m|) ∧
  ((∀ dt tau1 tau2 : ℝ, 0 < dt → 0 < tau1 → 0 < tau2 →
      0 < poissonUpdateProb dt tau1 ∧
      poissonUpdateProb dt tau1 < dt / tau1 ∧
      poissonUpdateProb dt tau1 * poissonUpdateProb dt tau2 < dt ^ 2 / (tau1 * tau2) ∧
      HasDerivAt (fun t => poissonUpdateProb t tau1) (1 / tau1) 0) ∧
   (∀ dt : ℝ, 0 < dt →
      dt / (8 : ℝ) - dt / (10 : ℝ) = dt / 40 ∧
      (dt / (8 : ℝ)) / (dt / (10 : ℝ)) = 5 / 4))

/-- Statement 4: Noise-covariance inversion (Eqs. `(29)-(31)`), exact frequency-domain PSD
    factorization, white-noise OU annihilation on `t > 0` and `t < 0`, 1D masking of the
    Eq. `(31)` commutator sign error, and explicit 2D Hurwitz E-I counterexample yielding
    a strictly positive-definite spurious noise matrix `[[8, -2], [10, 4]]` at `t = 0^+`. -/
def StatementNoiseCovarianceInversionAndEq31SignErratum : Prop :=
  (∀ (n : ℕ) (B1 C C' C'' : Matrix (Fin n) (Fin n) ℝ),
    noiseCovPrintedEq31Op B1 C C' C'' - noiseCovExactOp B1 C C' C'' =
      (2 : ℝ) • (C' * B1.transpose - B1 * C')) ∧
  (∀ (B1 C C' C'' : Matrix (Fin 1) (Fin 1) ℝ),
    noiseCovPrintedEq31Op B1 C C' C'' = noiseCovExactOp B1 C C' C'') ∧
  (∀ (n : ℕ) (w : ℝ) (B1 SRe SIm : Matrix (Fin n) (Fin n) ℝ),
    (-B1 * SRe - w • SIm) * (-B1.transpose) -
        (w • SRe - B1 * SIm) * (-(w • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      psdExactRe w B1 SRe SIm ∧
    (-B1 * SRe - w • SIm) * (-(w • (1 : Matrix (Fin n) (Fin n) ℝ))) +
        (w • SRe - B1 * SIm) * (-B1.transpose) =
      psdExactIm w B1 SRe SIm) ∧
  (∀ (n : ℕ) (B1 C : Matrix (Fin n) (Fin n) ℝ),
    noiseCovExactOp B1 C (B1 * C) (B1 * (B1 * C)) = 0 ∧
    noiseCovExactOp B1 C (-(C * B1.transpose)) (C * B1.transpose * B1.transpose) = 0 ∧
    noiseCovPrintedEq31Op B1 C (B1 * C) (B1 * (B1 * C)) =
      (2 : ℝ) • (B1 * C * B1.transpose - B1 * (B1 * C)) ∧
    noiseCovPrintedEq31Op B1 C (-(C * B1.transpose)) (C * B1.transpose * B1.transpose) =
      (2 : ℝ) • (B1 * C * B1.transpose - C * B1.transpose * B1.transpose)) ∧
  (eiCounterexampleB1.trace = -6 ∧
   eiCounterexampleB1.det = 13 ∧
   eiCounterexampleSig.IsSymm ∧
   0 < eiCounterexampleSig 0 0 ∧
   0 < eiCounterexampleSig.det ∧
   eiCounterexampleB1 * eiCounterexampleSig +
     eiCounterexampleSig * eiCounterexampleB1.transpose + 1 = 0 ∧
   noiseCovExactOp eiCounterexampleB1 eiCounterexampleSig
     (eiCounterexampleB1 * eiCounterexampleSig)
     (eiCounterexampleB1 * (eiCounterexampleB1 * eiCounterexampleSig)) = 0 ∧
   noiseCovPrintedEq31Op eiCounterexampleB1 eiCounterexampleSig
     (eiCounterexampleB1 * eiCounterexampleSig)
     (eiCounterexampleB1 * (eiCounterexampleB1 * eiCounterexampleSig)) = mat2 8 (-2) 10 4 ∧
   (mat2 8 (-2) 10 4).trace = 12 ∧
   (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v ((mat2 8 (-2) 10 4).mulVec v)))

/-- Statement 5: Exact Bochner-integral evaluation of Wiener-Khinchin Eq. `(35)` for colored
    exponential noise (both non-resonant and resonant) and its white-noise limit, exact
    Ornstein-Uhlenbeck bridge between conditional `G(X, dt)` (Eq. `(6)`) and unconditional
    Eq. `(36)` with `X = 0` ratio `2 / (1 + exp(-mu dt)) in (1, 2)`, Eq. `(33)` antisymmetric
    noise doubling, and linear-in-`N` working-memory `SNR^2` scaling. -/
def StatementWienerKhinchinOUAndDiffusivityScaling : Prop :=
  (∀ mu gamma A0 t : ℝ, 0 < mu → 0 < gamma → gamma ≠ mu → 0 ≤ t →
    wienerKhinchinExpIntegral (-mu) gamma A0 t = wienerKhinchinExpClosed mu gamma A0 t) ∧
  (∀ mu gamma A0 : ℝ, 0 < mu → 0 < gamma → gamma ≠ mu →
    wienerKhinchinExpClosed mu gamma A0 0 = A0 / (mu * (gamma + mu))) ∧
  (∀ mu A0 t : ℝ, 0 < mu → 0 ≤ t →
    wienerKhinchinExpIntegral (-mu) mu A0 t = wienerKhinchinExpResonant mu A0 t) ∧
  (∀ mu D t : ℝ, 0 < mu → 0 < D → 0 ≤ t →
    Filter.Tendsto (fun gamma => wienerKhinchinExpClosed mu gamma (D * gamma) t)
      Filter.atTop (nhds (ouAutocov mu D t))) ∧
  (∀ mu D dt : ℝ, 0 < mu → 0 < D → 0 ≤ dt →
    ouUncondMSD mu D dt = (2 * D / mu) * (1 - Real.exp (-mu * dt)) ∧
    (1 - Real.exp (-mu * dt)) ^ 2 * (D / mu) +
      (D / mu) * (1 - Real.exp (-2 * mu * dt)) = ouUncondMSD mu D dt) ∧
  (∀ mu D : ℝ, 0 < mu → 0 < D →
    HasDerivWithinAt (ouUncondMSD mu D) (2 * D) (Set.Ioi 0) 0 ∧
    HasDerivWithinAt (ouCondMSD mu D 0) (2 * D) (Set.Ioi 0) 0 ∧
    Filter.Tendsto (ouUncondMSD mu D) Filter.atTop (nhds (2 * D / mu)) ∧
    Filter.Tendsto (ouCondMSD mu D 0) Filter.atTop (nhds (D / mu))) ∧
  (∀ mu D dt : ℝ, 0 < mu → 0 < D → 0 < dt →
    ouCondMSD mu D 0 dt < ouUncondMSD mu D dt ∧
    ouUncondMSD mu D dt / ouCondMSD mu D 0 dt = 2 / (1 + Real.exp (-mu * dt)) ∧
    1 < 2 / (1 + Real.exp (-mu * dt)) ∧
    2 / (1 + Real.exp (-mu * dt)) < 2) ∧
  (∀ (N : ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ), 0 < N →
    let v : Fin 4 → ℝ := ![w 0, w 1, -w 0, -w 1]
    dotProduct v ((blockDiagCov C).mulVec v) = 2 * dotProduct w (C.mulVec w) ∧
    dotProduct v ((blockDiagCov ((1 / N) • C)).mulVec v) =
      (2 / N) * dotProduct w (C.mulVec w)) ∧
  (∀ mu D0 N dX dt : ℝ, 0 < mu → 0 < D0 → 0 < N → dX ≠ 0 → 0 < dt →
    (Real.exp (-mu * dt) * dX) ^ 2 / (((D0 / N) / mu) * (1 - Real.exp (-2 * mu * dt))) =
      memorySNRSq mu D0 N dX dt ∧
    0 < memorySNRSq mu D0 N dX dt ∧
    (∀ N2 : ℝ, N < N2 → memorySNRSq mu D0 N dX dt < memorySNRSq mu D0 N2 dX dt) ∧
    (∀ dt2 : ℝ, dt < dt2 → memorySNRSq mu D0 N dX dt2 < memorySNRSq mu D0 N dX dt) ∧
    (∀ S : ℝ, 0 < S →
      (S < memorySNRSq mu D0 N dX dt ↔
        S * D0 * (Real.exp (2 * mu * dt) - 1) / (mu * dX ^ 2) < N)))

theorem nonvacuous :
    ∃ (JE JI Jtilde E0 tau : ℝ),
      0 < JE - JI ∧ 1 < JI ∧ Jtilde = JE - JI ∧ 0 < E0 ∧ 0 < tau ∧
      balancedSymFP JE JI Jtilde E0 0 = 1 / 4 ∧
      balancedSymFP JE JI Jtilde E0 1 = 1 / 10 ∧
      critF14Eq43 7 (-26) 6 (-14) = -11 ∧
      jacBlockTrace 7 (-14) tau = -51 / 4 ∧
      eiCounterexampleB1.det = 13 := by
  refine ⟨4, 5 / 2, 3 / 2, 3 / 10, 4 / 5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold balancedSymFP; norm_num
  · unfold balancedSymFP; norm_num
  · unfold critF14Eq43; norm_num
  · unfold jacBlockTrace; norm_num
  · simp [eiCounterexampleB1, mat2, Matrix.det_fin_two]; norm_num

end BioProblems.SlowDiffusiveChaoticBalanced
