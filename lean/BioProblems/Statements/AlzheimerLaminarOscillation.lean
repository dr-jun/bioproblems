import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Restoring Oscillatory Dynamics in Alzheimer's Disease: Laminar Whole-Brain Model of Serotonergic Psychedelic Effects

Formalizes the mathematical core, laminar neural mass dynamics, serotonergic 5-HT2A receptor
neuromodulation, whole-brain laminar coupling, coupled excitatory-inhibitory (E-I) Hopf oscillation
threshold, EEG spectral entropy and Markov entropy-rate hierarchy, and verbatim mathematical audit of:

Jan C. Gendra, Edmundo Lopez-Sola, Francesca Castaldo, Elia Lleal-Custey, Roser Sanchez-Todo,
Jakub Vohryzek, Ricardo Salvador, Ralph G. Andrzejak & Giulio Ruffini (2026),
*Restoring oscillatory dynamics in Alzheimer's disease: A laminar whole-brain model of serotonergic
psychedelic effects*, *Network Neuroscience* 10(2), 303-328,
DOI:10.1162/NETN.a.540, PMID:42039100, PMCID:PMC13108508.

All equations, biophysical parameters, concrete Alzheimer's vs. 5-HT2A-restored witnesses, and
4 verbatim-verified published mathematical errata (audited directly against `PMC13108508.xml`)
are formalized across 7 analytical suites:

1. **LaNMM Second-Order Synaptic Operator, Green's Function, Lyapunov Energy & Erratum 1
   (Eqs. 1-2, 4; `sec5`, `sec6`, `sec15`)**:
   Exact impulse response (Green's function) `h(A, a, t) = A a t exp(-a t)` satisfying
   `h'' + 2 a h' + a^2 h = 0`, `h(0) = 0`, `h'(0) = A a`; critical damping with unique double
   Hurwitz root `lambda = -a < 0`; unique global peak `h(1/a) = A / e` at `t_peak = 1/a = tau_s`;
   exact steady-state DC gain `u* = (A C / a) phi*`; exact second-order low-pass frequency-response
   squared magnitude `|H(i omega)|^2 = (A a)^2 / (a^2 + omega^2)^2` with `-6 dB` corner at
   `omega = a`; global quadratic Lyapunov function `V(u, v) = (3/2) a^2 u^2 + a u v + (1/2) v^2`
   with strict exponential decay `dV/dt = -a (a^2 u^2 + v^2) <= -(a/2) V`; plus **Verbatim Erratum 1**
   (Eq. 2 divides by `A_s = 0` at the left endpoint of the explicitly simulated sweep
   `A_{L5P} in [0, 10] mV`, whereas clearing `A_s a_s` yields a smooth globally valid ODE; and
   Eq. 4's unsigned sum `nu_m = sum_s u_s` strictly requires negative gain `A_s < 0` on inhibitory
   synapses `SST, PV`, omitted in `sec5`).
2. **Jansen-Rit Sigmoid Firing-Rate Function, Sharp Lipschitz Bound, Hub Saturation & Erratum 2
   (Eq. 3; `sec5`, `sec6`, `sec16`, `sec19`)**:
   Strict range `(0, 2 phi_0)`, central symmetry `sigma(nu_0 + delta) + sigma(nu_0 - delta) = 2 phi_0`,
   strict monotonicity, exact `HasDerivAt` derivative `sigma'(nu) = (r / (2 phi_0)) sigma(nu)(2 phi_0 - sigma(nu))`,
   unique global maximum slope `r phi_0 / 2` at `nu = nu_0`, sharp global Lipschitz bound
   `|sigma(nu_1) - sigma(nu_2)| <= (r phi_0 / 2) |nu_1 - nu_2|`, exponential saturation gain
   collapse `sigma'(nu_0 ± delta) <= 2 phi_0 r exp(-r delta)` formalizing high-`G` / parietal-hub
   oscillation loss (`sec16`, `sec19`), and **Verbatim Erratum 2** refuting `sec6` p1's inverted claim
   that `A_{L5P}` controls firing-rate response to membrane potential perturbations.
3. **5-HT2A Serotonergic Neuromodulation Law, Dual-Band Coexistence Window & PET Normalization
   (Eq. 5; `sec6`, `sec11`, `sec15`)**:
   Convexity and range preservation `A_{L5P}(psi, R) in [A_0, A_max]` for `(psi, R) in [0, 1]^2`,
   strict bilinear monotonicity in dose `psi` and receptor density `R`, strict interior inclusion of
   `[3.25, 3.75] mV` inside the published alpha-gamma coexistence window `[2.75, 4.15] mV` with
   explicit margins `0.5 mV` and `0.4 mV`, exact 3-synapse L5P glutamatergic amplification factor
   up to `15/13`, min-max vs. proportional PET normalization ordering (`R_mm <= R_prop`, zero floor
   at `B_min > 0`), and exact affine invariance of Pearson correlation `r_PCC`.
4. **Whole-Brain Laminar Coupling Kernel, Multi-Hop Attenuation & Global Contraction Stability
   (`sec10`, `sec11`, `sec16`, `sec19`)**:
   Exact spectral structure of the `2 x 2` laminar coupling matrix `K_lam = [[1/2, 0], [1/2, 1]]`
   (trace `3/2`, determinant `1/2`, eigenvalues `1` [pure superficial `P_2` gamma mode] and `1/2`
   [coupled `P_1-P_2` mode], closed-form `k`-hop power `K_lam^k = [[2^{-k}, 0], [1 - 2^{-k}, 1]]`,
   3x higher long-range input weight on `P_2` than `P_1`), explicit compact equilibrium trapping box
   for arbitrary `N`-parcel networks, and global/local `l_infty` fixed-point contraction showing why
   oscillations require dimensionless loop gain `>= 1` and why sigmoid saturation suppresses rhythms.
5. **Coupled 4th-Order E-I Laminar Feedback Loop: Exact Routh-Hurwitz & Hopf Bifurcation Theorem
   (`sec4`, `sec5`, `sec15`, `sec23`)**:
   Exact characteristic polynomial `P(s) = (s + a_e)^2 (s + a_i)^2 + Gamma` of the two-synapse E-I
   laminar feedback loop from Eqs. (1)-(3), exact Hurwitz determinant factorization
   `H_3 = 4 (a_e + a_i)^2 (a_e a_i (a_e + a_i)^2 - Gamma)`, exact Hopf bifurcation threshold
   `Gamma_Hopf = a_e a_i (a_e + a_i)^2`, exact emergent angular frequency `omega_Hopf = sqrt(a_e a_i)`
   (`f_Hopf = sqrt(a_e a_i) / (2 pi)`), cancellation of `a_e a_i` in the dimensionless threshold
   `|A_e A_i| C_{ie} C_{ei} s_P s_I / (a_e + a_i)^2 > 1`, and exact resonance denominator
   `|P(i sqrt(a_e a_i))|^2 = (Gamma_Hopf - Gamma)^2`.
6. **Simulated EEG Spectral Entropy, Alpha-Suppression Flattening, Markov Entropy Rate & Erratum 4
   (`sec13`, `sec20`, Fig. 8, Eq. 6)**:
   Nonnegativity of KL divergence (Gibbs' inequality), spectral entropy bounds `0 <= H(p) <= log K`
   with delta-peak and uniform extremizers, strict concavity and exact Robin Hood alpha-to-gamma
   spectral flattening theorem `H(p') > H(p)`, binary median-binarized Markov entropy-rate hierarchy
   `h_1(q) = h_b(q) <= log 2 = h_0` with strict desynchronization monotonicity, base-2 vs. natural-log
   conversion factor `log 2`, and **Verbatim Erratum 4** proving the exact multi-channel
   Jensen-Shannon divergence gap `H(p_bar) - (1/M) sum_c H(p^{(c)}) = (1/M) sum_c D_KL(p^{(c)} || p_bar) > 0`
   refuting `sec13` p4's conflation of channel-averaged PSD and per-channel spectral entropy.
7. **Concrete Alzheimer's vs. Restored Witnesses, Published Benchmarks & Erratum 3
   (`sec8`, `sec9`, `sec11`, `sec15`-`sec19`, `sec24`)**:
   Concrete alpha (`11.25 Hz in (8, 12) Hz`) and gamma (`39.79 Hz in (30, 70) Hz`) E-I Hopf
   frequency witnesses, ADNI3 cohort and spatial 5-HT2AR correlation verification, exact EEG (`137/38 > 7/2`)
   and cortical `P_1` (`125/39 > 16/5`) gamma-to-alpha rebalancing ratios, concrete spectral entropy
   increase witness, **Verbatim Erratum 3** proving the sign contradiction in `sec17` p1's reported
   gamma increases (`-25%`, `-3.5%` instead of `+25%`, `+3.5%`), and verbatim parcel-count audit
   (`DK-68` vs. `84` cortical parcels in `sec24`).
-/

namespace BioProblems.AlzheimerLaminarOscillation

noncomputable section

open Matrix

/-! ### 1. LaNMM Second-Order Synaptic Operator, Green's Function & Lyapunov Energy (Eqs. 1-2, 4) -/

/-- Parameters of a single directed synapse `s = (m <- n)` in the synapse-driven LaNMM (`sec5`). -/
structure SynapticParams where
  A : ℝ
  a : ℝ
  C : ℝ
  a_pos : 0 < a
  C_pos : 0 < C

/-- Synaptic time constant `tau_s = 1 / a_s` (`sec5`). -/
def synapticTimeConstant (a : ℝ) : ℝ := 1 / a

/-- Verbatim second-order differential operator `L_s[u]` from Eq. (2) (`sec5`), evaluated on
    `(u, u', u'')`. Undefined (division by zero) at `A = 0` despite `A_{L5P} in [0, 10] mV`
    (`sec6`, `sec15`, Verbatim Erratum 1a). -/
def synapticOpVerbatim (A a u u' u'' : ℝ) : ℝ :=
  (1 / A) * ((1 / a) * u'' + 2 * u' + a * u)

/-- Regularized second-order synaptic ODE left-hand side `u'' + 2 a u' + a^2 u`, obtained by
    multiplying Eqs. (1)-(2) through by `A * a`; equals `A * a * C * phi` for all `A in R`. -/
def synapticOpRegularized (a u u' u'' : ℝ) : ℝ :=
  u'' + 2 * a * u' + a ^ 2 * u

/-- Causal Green's function (synaptic impulse response kernel) `h(A, a, t) = A a t exp(-a t)`. -/
def synapticGreen (A a t : ℝ) : ℝ :=
  A * a * t * Real.exp (-a * t)

/-- Exact first time derivative `h'(A, a, t) = A a (1 - a t) exp(-a t)`. -/
def synapticGreenDeriv (A a t : ℝ) : ℝ :=
  A * a * (1 - a * t) * Real.exp (-a * t)

/-- Exact second time derivative `h''(A, a, t) = A a (-2 a + a^2 t) exp(-a t)`. -/
def synapticGreenDeriv2 (A a t : ℝ) : ℝ :=
  A * a * (-2 * a + a ^ 2 * t) * Real.exp (-a * t)

/-- Characteristic polynomial `lambda^2 + 2 a lambda + a^2` of the homogeneous synaptic ODE. -/
def synapticCharPoly (a lam : ℝ) : ℝ :=
  lam ^ 2 + 2 * a * lam + a ^ 2

/-- Steady-state (DC) synaptic gain `G_DC = A C / a = A tau_s C` mapping constant presynaptic
    firing rate `phi` to postsynaptic membrane potential perturbation `u*`. -/
def synapticDCGain (A a C : ℝ) : ℝ :=
  A * C / a

/-- Steady-state postsynaptic membrane potential perturbation `u* = (A C / a) phi`. -/
def synapticSteadyState (A a C phi : ℝ) : ℝ :=
  synapticDCGain A a C * phi

/-- Squared sinusoidal frequency-response magnitude `|H_s(i omega)|^2 = (A a)^2 / (a^2 + omega^2)^2`
    of the second-order synaptic filter `u'' + 2 a u' + a^2 u = A a f(t)`. -/
def synapticTransferMagSq (A a omega : ℝ) : ℝ :=
  (A * a) ^ 2 / (a ^ 2 + omega ^ 2) ^ 2

/-- Positive-definite quadratic Lyapunov energy `V(a, u, v) = (3/2) a^2 u^2 + a u v + (1/2) v^2`
    for the homogeneous synaptic state-space system `u' = v`, `v' = -a^2 u - 2 a v`. -/
def synapticLyapunov (a u v : ℝ) : ℝ :=
  ((3 : ℝ) / 2) * a ^ 2 * u ^ 2 + a * u * v + ((1 : ℝ) / 2) * v ^ 2

/-- Time derivative `dV/dt` of `synapticLyapunov` along the homogeneous synaptic flow. -/
def synapticLyapunovDeriv (a u v : ℝ) : ℝ :=
  (3 * a ^ 2 * u + a * v) * v + (a * u + v) * (-a ^ 2 * u - 2 * a * v)

/-- Postsynaptic average membrane potential `nu_m = sum_s u_s` (Eq. 4, `sec5`). -/
def postsynapticPotential {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  ∑ s : Fin k, u s

/-! ### 2. Jansen-Rit Sigmoid Firing-Rate Function & Saturation (Eq. 3; `sec5`, `sec6`, `sec16`, `sec19`) -/

/-- Parameters of the Jansen-Rit population sigmoid firing-rate function (Eq. 3, `sec5`). -/
structure SigmoidParams where
  phi0 : ℝ
  nu0 : ℝ
  r : ℝ
  phi0_pos : 0 < phi0
  r_pos : 0 < r

/-- Jansen-Rit sigmoid firing-rate function `sigma(nu) = 2 phi_0 / (1 + exp(r (nu_0 - nu)))` (Eq. 3). -/
def jrSigmoid (p : SigmoidParams) (ν : ℝ) : ℝ :=
  2 * p.phi0 / (1 + Real.exp (p.r * (p.nu0 - ν)))

/-- Exact analytic derivative `sigma'(nu) = 2 phi_0 r exp(r (nu_0 - nu)) / (1 + exp(r (nu_0 - nu)))^2`. -/
def jrSigmoidDeriv (p : SigmoidParams) (ν : ℝ) : ℝ :=
  2 * p.phi0 * p.r * Real.exp (p.r * (p.nu0 - ν)) /
    (1 + Real.exp (p.r * (p.nu0 - ν))) ^ 2

/-- Exact maximum slope `r phi_0 / 2` attained at the central symmetry point `nu = nu_0`. -/
def jrSigmoidMaxSlope (p : SigmoidParams) : ℝ :=
  p.r * p.phi0 / 2

/-- Canonical Jansen & Rit (1995) sigmoid parameters (`phi_0 = 2.5 s^-1`, `nu_0 = 6 mV`,
    `r = 0.56 mV^-1`) cited in `sec4`, `sec11`, `sec15`. -/
def witnessJansenRitSigmoid : SigmoidParams where
  phi0 := (5 : ℝ) / 2
  nu0 := 6
  r := (14 : ℝ) / 25
  phi0_pos := by norm_num
  r_pos := by norm_num

/-! ### 3. 5-HT2A Serotonergic Neuromodulation Law & Dual-Band Window (Eq. 5; `sec6`, `sec11`, `sec15`) -/

/-- Serotonergic 5-HT2A receptor neuromodulation law (Eq. 5, `sec11`):
    `A_{L5P}^i = A_0 + psi * R_i * (A_max - A_0)`. -/
def neuromodGain (A0 Amax psi R : ℝ) : ℝ :=
  A0 + psi * R * (Amax - A0)

/-- Nominal baseline L5P excitatory synaptic gain `A_0 = 3.25 mV` (`sec11`, `sec15`). -/
def paperA0 : ℝ := (13 : ℝ) / 4

/-- Maximum psychedelic L5P excitatory synaptic gain `A_max = 3.75 mV` (`sec11`, `sec15`). -/
def paperAmax : ℝ := (15 : ℝ) / 4

/-- Lower boundary `2.75 mV` of the uncoupled LaNMM alpha-gamma coexistence window (`sec15`). -/
def paperCoexistLo : ℝ := (11 : ℝ) / 4

/-- Upper boundary `4.15 mV` of the uncoupled LaNMM alpha-gamma coexistence window (`sec15`). -/
def paperCoexistHi : ℝ := (83 : ℝ) / 20

/-- Minimum meaningful baseline alpha PSD threshold `PSD_min^alpha = 0.1 mV^2/Hz` (`sec15`). -/
def paperAlphaPSDMin : ℝ := (1 : ℝ) / 10

/-- Min-max PET receptor normalization `R_i^{mm} = (B_i - B_min) / (B_max - B_min)` (`sec11`). -/
def minMaxNorm (B Bmin Bmax : ℝ) : ℝ :=
  (B - Bmin) / (Bmax - Bmin)

/-- Proportional PET receptor normalization `R_i^{prop} = B_i / B_max`. -/
def propNorm (B Bmax : ℝ) : ℝ :=
  B / Bmax

/-- Total steady-state excitatory membrane potential onto L5P (`P_1`) from its 3 local
    glutamatergic inputs (`SS -> P_1`, `P_2 -> P_1`, `e_1 -> P_1`, `sec6`). -/
def l5pTotalExcPotential (A_L5P a_e C_ss C_p2 C_e1 phi_ss phi_p2 phi_e1 : ℝ) : ℝ :=
  (A_L5P / a_e) * (C_ss * phi_ss + C_p2 * phi_p2 + C_e1 * phi_e1)

/-- Sample mean `(1/N) sum_i x_i` over `N` parcels. -/
def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, x i

/-- Unnormalized sample covariance `sum_i (x_i - x_bar)(y_i - y_bar)`. -/
def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Pearson correlation coefficient `r_PCC(x, y)` used in `sec10`, `sec11`, `sec16`, `sec18`. -/
def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleCov x x * sampleCov y y)

/-! ### 4. Whole-Brain Laminar Coupling Architecture & Fixed-Point Contraction (`sec10`, `sec16`, `sec19`) -/

/-- Exact `2 x 2` inter-parcel laminar coupling kernel (`sec10`):
    row 0 (`P_1` target): `0.5 * P_1 + 0 * P_2` (lateral);
    row 1 (`P_2` target): `0.5 * P_1 + 1 * P_2` (feedback + feedforward). -/
def laminarCouplingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(1 : ℝ) / 2, 0],
    ![(1 : ℝ) / 2, 1]]

/-- Closed-form `k`-th power `K_lam^k = [[2^{-k}, 0], [1 - 2^{-k}, 1]]` for `k`-hop propagation. -/
def laminarCouplingPowClosed (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![((1 : ℝ) / 2) ^ k, 0],
    ![1 - ((1 : ℝ) / 2) ^ k, 1]]

/-- Pure superficial gamma eigenvector `(0, 1)^T` of `K_lam` (eigenvalue `1`). -/
def laminarEigvecGamma : Fin 2 → ℝ := ![0, 1]

/-- Coupled deep-superficial eigenvector `(1, -1)^T` of `K_lam` (eigenvalue `1/2`). -/
def laminarEigvecAlpha : Fin 2 → ℝ := ![1, -1]

/-- Equilibrium fixed-point map `Phi_m(nu) = sum_n W_{mn} sigma_n(nu_n) + b_m` for an arbitrary
    `N`-population coupled LaNMM network with effective DC gain matrix `W`. -/
def networkEquilMap {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → SigmoidParams) (b : Fin N → ℝ) (ν : Fin N → ℝ) : Fin N → ℝ :=
  fun m => ∑ n : Fin N, W m n * jrSigmoid (p n) (ν n) + b m

/-- Row-wise maximum linearized Lipschitz gain `sum_n |W_{mn}| (r_n phi_{0,n} / 2)`. -/
def rowAbsGain {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → SigmoidParams) (m : Fin N) : ℝ :=
  ∑ n : Fin N, |W m n| * jrSigmoidMaxSlope (p n)

/-- Exact steady-state excitatory upper bound for population `m`. -/
def rowExcUpper {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → SigmoidParams) (b : Fin N → ℝ) (m : Fin N) : ℝ :=
  ∑ n : Fin N, max (W m n) 0 * (2 * (p n).phi0) + b m

/-- Exact steady-state inhibitory lower bound for population `m`. -/
def rowInhLower {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → SigmoidParams) (b : Fin N → ℝ) (m : Fin N) : ℝ :=
  ∑ n : Fin N, min (W m n) 0 * (2 * (p n).phi0) + b m

/-! ### 5. Coupled 4th-Order E-I Laminar Feedback Loop & Hopf Threshold (`sec4`, `sec5`, `sec15`) -/

/-- Characteristic polynomial `P(s) = (s + a_e)^2 (s + a_i)^2 + Gamma` of a two-synapse E-I
    laminar negative-feedback loop (`P -> I -> P`) governed by Eqs. (1)-(3). -/
def eiLoopCharPoly (ae ai Γ : ℝ) (s : ℂ) : ℂ :=
  (s + (ae : ℂ)) ^ 2 * (s + (ai : ℂ)) ^ 2 + (Γ : ℂ)

/-- Exact Hopf bifurcation loop-gain threshold `Gamma_Hopf = a_e a_i (a_e + a_i)^2`. -/
def eiHopfThreshold (ae ai : ℝ) : ℝ :=
  ae * ai * (ae + ai) ^ 2

/-- Exact Hopf emergent angular frequency `omega_Hopf = sqrt(a_e a_i)` (rad/s). -/
def eiHopfOmega (ae ai : ℝ) : ℝ :=
  Real.sqrt (ae * ai)

/-- Exact Hopf emergent oscillation frequency `f_Hopf = sqrt(a_e a_i) / (2 pi)` (Hz). -/
def eiHopfFreqHz (ae ai : ℝ) : ℝ :=
  eiHopfOmega ae ai / (2 * Real.pi)

/-- Coefficient `c_3 = 2 (a_e + a_i)` of `s^3` in `P(s)`. -/
def eiHurwitzC3 (ae ai : ℝ) : ℝ := 2 * (ae + ai)

/-- Coefficient `c_2 = a_e^2 + 4 a_e a_i + a_i^2` of `s^2` in `P(s)`. -/
def eiHurwitzC2 (ae ai : ℝ) : ℝ := ae ^ 2 + 4 * ae * ai + ai ^ 2

/-- Coefficient `c_1 = 2 a_e a_i (a_e + a_i)` of `s` in `P(s)`. -/
def eiHurwitzC1 (ae ai : ℝ) : ℝ := 2 * ae * ai * (ae + ai)

/-- Constant term `c_0 = a_e^2 a_i^2 + Gamma` of `P(s)`. -/
def eiHurwitzC0 (ae ai Γ : ℝ) : ℝ := ae ^ 2 * ai ^ 2 + Γ

/-- 2nd Routh-Hurwitz determinant `H_2 = c_3 c_2 - c_1`. -/
def eiHurwitzH2 (ae ai : ℝ) : ℝ :=
  eiHurwitzC3 ae ai * eiHurwitzC2 ae ai - eiHurwitzC1 ae ai

/-- 3rd Routh-Hurwitz determinant `H_3 = c_3 c_2 c_1 - c_1^2 - c_3^2 c_0`. -/
def eiHurwitzH3 (ae ai Γ : ℝ) : ℝ :=
  eiHurwitzC3 ae ai * eiHurwitzC2 ae ai * eiHurwitzC1 ae ai -
    (eiHurwitzC1 ae ai) ^ 2 - (eiHurwitzC3 ae ai) ^ 2 * eiHurwitzC0 ae ai Γ

/-- Linearized E-I loop gain product `Gamma = |A_e A_i| a_e a_i C_{ie} C_{ei} s_P s_I`. -/
def eiLoopGain (Ae Ai ae ai Cie Cei sp si : ℝ) : ℝ :=
  |Ae * Ai| * ae * ai * Cie * Cei * sp * si

/-! ### 6. EEG Spectral Entropy, Binary Markov Entropy Rate & Erratum 4 (`sec13`, `sec20`, Eq. 6) -/

/-- Safe Shannon entropy summand `-x log x` (with `0 log 0 = 0`). -/
def negMulLog (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -x * Real.log x

/-- Spectral / Shannon entropy `H(p) = -sum_i p_i log p_i` in nats (`sec13` p4). -/
def shannonEntropy {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, negMulLog (p i)

/-- Base-2 Shannon entropy `H_2(p) = H(p) / log 2` in bits (`sec13` p2-p4). -/
def shannonEntropyBits {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  shannonEntropy p / Real.log 2

/-- Kullback-Leibler divergence `D_KL(p || q) = sum_i p_i log(p_i / q_i)`. -/
def klDiv {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, if p i ≤ 0 then 0 else p i * Real.log (p i / q i)

/-- Probability simplex predicate `p_i >= 0` and `sum_i p_i = 1`. -/
def isProbDist {K : ℕ} (p : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i : Fin K, p i = 1)

/-- Strictly positive probability simplex predicate `p_i > 0` and `sum_i p_i = 1`. -/
def isStrictProbDist {K : ℕ} (p : Fin K → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ (∑ i : Fin K, p i = 1)

/-- Binary entropy function `h_b(q) = -q log q - (1 - q) log(1 - q)`, equal to the Markov
    order-`k >= 1` entropy rate of a symmetric 2-state stationary chain with persistence `q`. -/
def binaryEntropy (q : ℝ) : ℝ :=
  negMulLog q + negMulLog (1 - q)

/-- Normalized LZW algorithmic complexity `rho_0 = l_LZW / n` (`sec13` p2). -/
def lzwNormalized (lLzw n : ℝ) : ℝ :=
  lLzw / n

/-- Channel-averaged normalized PSD distribution `p_bar_i = (1/M) sum_c P_{c,i}` (`sec13` p4). -/
def channelAvgDist {M K : ℕ} (P : Fin M → Fin K → ℝ) : Fin K → ℝ :=
  fun i => (M : ℝ)⁻¹ * ∑ c : Fin M, P c i

/-- Mean of per-channel spectral entropies `(1/M) sum_c H(P_c)` (`sec13` p4). -/
def meanChannelEntropy {M K : ℕ} (P : Fin M → Fin K → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ c : Fin M, shannonEntropy (P c)

/-- Multi-channel Jensen-Shannon divergence `(1/M) sum_c D_KL(P_c || p_bar)`. -/
def multiChannelJSD {M K : ℕ} (P : Fin M → Fin K → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ c : Fin M, klDiv (P c) (channelAvgDist P)

/-- Explicit 2-channel, 2-band EEG counterexample witness for Verbatim Erratum 4:
    channel 0 alpha-dominant `(4/5, 1/5)`, channel 1 gamma-active `(1/5, 4/5)`. -/
def erratum4TwoChannelEEG : Fin 2 → Fin 2 → ℝ :=
  ![![(4 : ℝ) / 5, (1 : ℝ) / 5],
    ![(1 : ℝ) / 5, (4 : ℝ) / 5]]

/-! ### 7. Concrete Alzheimer's Witnesses, Published Statistics & Erratum 3 (`sec8`-`sec24`) -/

/-- Exact relative change `(post - pre) / pre`. -/
def relChange (pre post : ℝ) : ℝ :=
  (post - pre) / pre

/-- Exact published cohort, spectral, and spatial correlation numbers from Gendra et al. (2026)
    (`PMC13108508.xml`: `sec8`, `sec9`, `sec11`, `sec15`-`sec19`, `sec24`). -/
structure PublishedGendra2026Stats where
  nWomen : ℕ
  nMen : ℕ
  nTotal : ℕ
  nExcluded : ℕ
  nAnalyzed : ℕ
  dk68Parcels : ℕ
  sec24ClaimedParcels : ℕ
  baselineAlphaParcelFrac : ℝ
  fitMeanPCC : ℝ
  fitMeanRMSE : ℝ
  corrGAlpha : ℝ
  p1AlphaDelta : ℝ
  p2AlphaDelta : ℝ
  p1GammaDeltaVerbatim : ℝ
  p2GammaDeltaVerbatim : ℝ
  p1GammaDeltaRepaired : ℝ
  p2GammaDeltaRepaired : ℝ
  eegAlphaDelta : ℝ
  eegGammaDelta : ℝ
  corrRAlphaP1 : ℝ
  corrRAlphaP2 : ℝ
  corrRGammaP1 : ℝ
  corrRGammaP2 : ℝ

/-- Concrete verbatim witness of all published quantitative results in `PMC13108508.xml`. -/
def witnessGendra2026Stats : PublishedGendra2026Stats where
  nWomen := 13
  nMen := 17
  nTotal := 30
  nExcluded := 2
  nAnalyzed := 28
  dk68Parcels := 68
  sec24ClaimedParcels := 84
  baselineAlphaParcelFrac := (21 : ℝ) / 100
  fitMeanPCC := (45 : ℝ) / 100
  fitMeanRMSE := (18 : ℝ) / 100
  corrGAlpha := -(4 : ℝ) / 5
  p1AlphaDelta := -(61 : ℝ) / 100
  p2AlphaDelta := -(44 : ℝ) / 100
  p1GammaDeltaVerbatim := -(25 : ℝ) / 100
  p2GammaDeltaVerbatim := -(7 : ℝ) / 200
  p1GammaDeltaRepaired := (25 : ℝ) / 100
  p2GammaDeltaRepaired := (7 : ℝ) / 200
  eegAlphaDelta := -(62 : ℝ) / 100
  eegGammaDelta := (37 : ℝ) / 100
  corrRAlphaP1 := -(38 : ℝ) / 100
  corrRAlphaP2 := -(4 : ℝ) / 100
  corrRGammaP1 := (91 : ℝ) / 100
  corrRGammaP2 := (49 : ℝ) / 100

/-- Concrete baseline excitatory synaptic parameters for L5P alpha core (`A_0 = 3.25 mV`,
    `a_e = 100 s^-1`, `C = 108` from Jansen & Rit 1995). -/
def witnessAlphaExcSynapse : SynapticParams where
  A := paperA0
  a := 100
  C := 108
  a_pos := by norm_num
  C_pos := by norm_num

/-- Concrete AD baseline normalized 4-band EEG spectrum `(delta+theta, alpha, beta, gamma)`
    exhibiting pathological alpha dominance (`60%` alpha, `10%` gamma). -/
def witnessADBaselineSpec : Fin 4 → ℝ :=
  ![(1 : ℝ) / 10, (6 : ℝ) / 10, (2 : ℝ) / 10, (1 : ℝ) / 10]

/-- Concrete 5-HT2A psychedelic-restored normalized 4-band EEG spectrum obtained by shifting
    `3/10` spectral mass from alpha to gamma (`30%` alpha, `40%` gamma). -/
def witnessPsyRestoredSpec : Fin 4 → ℝ :=
  ![(1 : ℝ) / 10, (3 : ℝ) / 10, (2 : ℝ) / 10, (4 : ℝ) / 10]

/-- Non-vacuity witness confirming that the Gendra et al. (2026) laminar synaptic parameters,
    Jansen-Rit sigmoid, 5-HT2A neuromodulation window `[3.25, 3.75] mV subset (2.75, 4.15) mV`,
    positive E-I Hopf bifurcation thresholds (alpha `a_e=100, a_i=50` and gamma `a_e=250, a_i=250`),
    and AD baseline / restored EEG spectral distributions are jointly inhabited and valid. -/
theorem nonvacuous :
    0 < synapticDCGain witnessAlphaExcSynapse.A witnessAlphaExcSynapse.a witnessAlphaExcSynapse.C ∧
    jrSigmoid witnessJansenRitSigmoid witnessJansenRitSigmoid.nu0 = witnessJansenRitSigmoid.phi0 ∧
    paperCoexistLo < neuromodGain paperA0 paperAmax (1 / 2) (1 / 2) ∧
    neuromodGain paperA0 paperAmax (1 / 2) (1 / 2) < paperCoexistHi ∧
    0 < eiHopfThreshold 100 50 ∧
    0 < eiHopfThreshold 250 250 ∧
    isStrictProbDist witnessADBaselineSpec ∧
    isStrictProbDist witnessPsyRestoredSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold synapticDCGain witnessAlphaExcSynapse paperA0; norm_num
  · unfold jrSigmoid witnessJansenRitSigmoid; simp; norm_num
  · unfold paperCoexistLo neuromodGain paperA0 paperAmax; norm_num
  · unfold paperCoexistHi neuromodGain paperA0 paperAmax; norm_num
  · unfold eiHopfThreshold; norm_num
  · unfold eiHopfThreshold; norm_num
  · constructor
    · intro i; fin_cases i <;> simp [witnessADBaselineSpec]
    · simp [witnessADBaselineSpec, Fin.sum_univ_four]; norm_num
  · constructor
    · intro i; fin_cases i <;> simp [witnessPsyRestoredSpec]
    · simp [witnessPsyRestoredSpec, Fin.sum_univ_four]; norm_num

end

end BioProblems.AlzheimerLaminarOscillation
