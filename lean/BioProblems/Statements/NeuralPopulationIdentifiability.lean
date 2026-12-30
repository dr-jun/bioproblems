import Mathlib

/-!
# Parameter Estimation and Identifiability in a Neural Population Model for Electro-Cortical Activity

Formal specification for Agus Hartoyo, Peter J. Cadusch, David T. J. Liley, and Damien G. Hicks
(2019), *PLoS Computational Biology* 15(5):e1006694
(DOI:10.1371/journal.pcbi.1006694, PMC6542506, PMID:31145724).

Encodes:
1. Liley neural population model synaptic alpha-kernel ODE, peak amplitude `Gamma`, and
   steady-state area `Gamma * e / gamma` (Eqs. `(3)-(6)`), sigmoid firing-rate saturation,
   exact logistic derivative, and maximum slope at `h_j = mu_j` (Eq. `(7)`), membrane
   equilibrium convex-hull enclosure (Eqs. `(1)-(2)`), and verbatim audit of the Table 1
   Row 4 erratum (inhibitory Nernst potential `h_i^eq` printed as `[-20, 10] mV` instead of
   hyperpolarizing `[-90, -65] mV`, reversing inhibitory synaptic drive and feedback signs;
   companion Table 1 typos in Row 2 and Rows 24-25).
2. Exact 6x6 linearized Laplace-domain matrix determinant and Cramer numerator for Eqs. `(1)-(7)`,
   exact degree-4 pole-zero cancellation `k_33(s) * k_55(s) = (s + gamma_e)^2 * (s + gamma_i)^2`
   deriving verbatim Eqs. `(8)-(10)`, canonical 8-parameter / 7-shape-parameter rational
   spectral reduction `T(s) = G * P_i(s) / (P_e(s) * P_i(s) - C_ei)` with even power spectrum
   Eq. `(11)`, and exact 6-dimensional nonlinear Lie symmetry group of Eqs. `(1)-(7)` fixing
   all four time-scale constants `(tau_e, tau_i, gamma_e, gamma_i)`.
3. Least-squares scale optimum Eq. `(12)` and Pythagorean decomposition of Eq. `(19)`,
   Gamma periodogram PDF normalization, mean, and variance (with verbatim audit of the Eq. `(13)`
   exponent symbol typo `theta_n` vs `Theta_n`), joint likelihood Eq. `(15)`, unique global MLE
   Eq. `(16)` and LS-vs-ML weighted-average covariance identity, profile likelihood Eq. `(17)`
   with exact AM-GM / Itakura-Saito global optimality and scale invariance, exact Metropolis-
   Hastings log-posterior ratio Eq. `(21)`, and exact `(-N)`-homogeneity / divergent integral
   audit proving Eq. `(17)` is an improper likelihood rather than a normalized PDF in `S`.
4. Exact fixed-`alpha` Gamma score-moment derivation of Eq. `(24)` and PSD structure,
   exact Schur-complement profiled FIM `I_Schur = I_Eq24 - N * K * gbar * gbar^T`, exact
   Dirichlet Bartlett identity `I_Dir = (N*K/(N*K+1)) * I_Schur` for Eq. `(17)` under Eq. `(15)`,
   exact scale-invariance violation audit of Eq. `(24)`, and exact chain-rule algebraic rank
   ceilings `rank(I_Eq24) <= 8` (`dim ker >= 14`) and `rank(I_Schur) <= 7` (`dim ker >= 15`)
   for the 22-parameter Liley model (auditing Fig. 7 caption's approximate zero-eigenvalue count).
5. Kullback-Leibler divergence Eq. `(22)`: exact discrete and continuous Gibbs nonnegativity,
   uniform-prior entropy bounds, histogram-coarsening data-processing inequality explaining the
   10-bin PSO ceiling `ln 10 < 2.31` nats (Fig. 5), continuous Gaussian-entropy variance lower
   bound `D_KL(p || U[-1,1]) >= (1/2) * ln(2 / (pi * e * sigma^2))` verified at Table 2's
   `gamma_i` precision (`sigma = 0.0215` yielding `D_KL > 2.5 > ln 10` nats), and unit-vector
   direction-cosine sum rule in `R^22` explaining the `90 deg` null concentration in Figs. 9-10.
-/

namespace BioProblems.NeuralPopulationIdentifiability

/-! ## Section 1: Liley Neural Population Model Definitions (Eqs. 1-7, Table 1) -/

/-- Causal synaptic alpha-function impulse response `g(t) = Gamma * gamma * e * t * exp(-gamma * t)`
    for the second-order synaptic ODEs Eqs. `(3)-(6)`. -/
noncomputable def synapticKernel (Gamma gamma t : ℝ) : ℝ :=
  Gamma * gamma * Real.exp 1 * t * Real.exp (-gamma * t)

/-- First time derivative of `synapticKernel`. -/
noncomputable def synapticKernelDeriv (Gamma gamma t : ℝ) : ℝ :=
  Gamma * gamma * Real.exp 1 * (1 - gamma * t) * Real.exp (-gamma * t)

/-- Second time derivative of `synapticKernel`. -/
noncomputable def synapticKernelDeriv2 (Gamma gamma t : ℝ) : ℝ :=
  Gamma * gamma ^ 2 * Real.exp 1 * (gamma * t - 2) * Real.exp (-gamma * t)

/-- Population mean firing-rate sigmoid `S_j(h_j)` (Eq. `(7)`). -/
noncomputable def firingRate (Smax mu sig h : ℝ) : ℝ :=
  Smax / (1 + Real.exp (-Real.sqrt 2 * (h - mu) / sig))

/-- Exact logistic derivative of `firingRate` (Eq. `(7)`). -/
noncomputable def firingRateDeriv (Smax mu sig h : ℝ) : ℝ :=
  (Real.sqrt 2 / sig) * firingRate Smax mu sig h * (1 - firingRate Smax mu sig h / Smax)

/-- Membrane synaptic reversal weighting factor `(h_j^eq - h_k) / |h_j^eq - h_k^rest|`
    appearing in Eqs. `(1)-(2)`. -/
noncomputable def revFactor (hEq hRest h : ℝ) : ℝ :=
  (hEq - h) / |hEq - hRest|

/-! ## Section 2: 6x6 Linearization, Transfer Function (Eqs. 8-11), & 22-Parameter Symmetries -/

/-- 6x6 Laplace-domain Jacobian matrix of the linearized Liley ODEs Eqs. `(1)-(6)` in state
    order `(dh_e, dh_i, dI_ee, dI_ei, dI_ie, dI_ii)`. -/
def linearizedMatrix6
    (k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62 : ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  !![k11, 0,   k13, 0,   k15, 0;
     0,   k22, 0,   k24, 0,   k26;
     k31, 0,   k33, 0,   0,   0;
     k41, 0,   0,   k44, 0,   0;
     0,   k52, 0,   0,   k55, 0;
     0,   k62, 0,   0,   0,   k66]

/-- Cramer numerator matrix replacing column 0 (`dh_e`) of `linearizedMatrix6` with the
    unit external drive vector `[0, 0, 1, 0, 0, 0]^T` on `p_ee` (Eq. `(3)`). -/
def linearizedCramerNum6
    (k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62 : ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0,   k13, 0,   k15, 0;
     0, k22, 0,   k24, 0,   k26;
     1, 0,   k33, 0,   0,   0;
     0, 0,   0,   k44, 0,   0;
     0, k52, 0,   0,   k55, 0;
     0, k62, 0,   0,   0,   k66]

/-- Forward third-order filter `H_1(s)` (Eq. `(9)`). -/
noncomputable def transferH1 (k11 k33 k13 k31 : ℂ) : ℂ :=
  k13 / (k13 * k31 - k11 * k33)

/-- Feedback third-order filter `H_2(s)` (Eq. `(10)`). -/
noncomputable def transferH2 (k22 k55 k13 k15 k24 k26 k41 k52 k62 : ℂ) : ℂ :=
  (k15 * k24 * k41 * k52) / (k13 * (k22 * k55 - k26 * k62))

/-- Closed-loop linearized EEG transfer function `T(s) = H_1(s) / (1 + H_1(s) H_2(s))` (Eq. `(8)`). -/
noncomputable def transferEq8 (k11 k22 k33 k55 k13 k15 k24 k26 k31 k41 k52 k62 : ℂ) : ℂ :=
  let h1 := transferH1 k11 k33 k13 k31
  let h2 := transferH2 k22 k55 k13 k15 k24 k26 k41 k52 k62
  h1 / (1 + h1 * h2)

/-- Canonical monic cubic excitatory filter polynomial `P_e(s) = (s + alpha_e)(s + gamma_e)^2 - beta_ee`. -/
def reducedPe (ae ge bee s : ℂ) : ℂ :=
  (s + ae) * (s + ge) ^ 2 - bee

/-- Canonical monic cubic inhibitory filter polynomial `P_i(s) = (s + alpha_i)(s + gamma_i)^2 - beta_ii`. -/
def reducedPi (ai gi bii s : ℂ) : ℂ :=
  (s + ai) * (s + gi) ^ 2 - bii

/-- Canonical 8-parameter reduced transfer function `T(s) = G * P_i(s) / (P_e(s) P_i(s) - C_ei)`. -/
noncomputable def reducedTransfer (G ae ge bee ai gi bii Cei s : ℂ) : ℂ :=
  G * reducedPi ai gi bii s / (reducedPe ae ge bee s * reducedPi ai gi bii s - Cei)

/-- Explicit real closed-form even power spectrum `S_hat(omega) = |T(i*omega)|^2` (Eq. `(11)`). -/
noncomputable def reducedSpectrum (G ae ge bee ai gi bii Cei w : ℝ) : ℝ :=
  let piRe := ai * gi ^ 2 - bii - w ^ 2 * (ai + 2 * gi)
  let piIm := w * (gi ^ 2 + 2 * ai * gi - w ^ 2)
  let peRe := ae * ge ^ 2 - bee - w ^ 2 * (ae + 2 * ge)
  let peIm := w * (ge ^ 2 + 2 * ae * ge - w ^ 2)
  let dRe := peRe * piRe - peIm * piIm - Cei
  let dIm := peRe * piIm + peIm * piRe
  G ^ 2 * (piRe ^ 2 + piIm ^ 2) / (dRe ^ 2 + dIm ^ 2)

/-- Full 22 fitted physiological parameters of Hartoyo et al. (2019), Table 1
    (with `p_ie = p_ii = 0`, `gamma_ee = gamma_ei = gam_e`, `gamma_ie = gamma_ii = gam_i`). -/
structure LileyParams where
  h_er : ℝ
  h_ir : ℝ
  h_eeq : ℝ
  h_ieq : ℝ
  S_emax : ℝ
  S_imax : ℝ
  mu_e : ℝ
  mu_i : ℝ
  sig_e : ℝ
  sig_i : ℝ
  tau_e : ℝ
  tau_i : ℝ
  gam_e : ℝ
  gam_i : ℝ
  Gam_e : ℝ
  Gam_i : ℝ
  p_ee : ℝ
  p_ei : ℝ
  N_ee : ℝ
  N_ie : ℝ
  N_ei : ℝ
  N_ii : ℝ

/-- Steady-state excitatory synaptic activity `I_ee*` from Eq. `(3)`. -/
noncomputable def eqIee (p : LileyParams) (he : ℝ) : ℝ :=
  (p.Gam_e * Real.exp 1 / p.gam_e) * (p.N_ee * firingRate p.S_emax p.mu_e p.sig_e he + p.p_ee)

/-- Steady-state excitatory-to-inhibitory synaptic activity `I_ei*` from Eq. `(5)`. -/
noncomputable def eqIei (p : LileyParams) (he : ℝ) : ℝ :=
  (p.Gam_e * Real.exp 1 / p.gam_e) * (p.N_ei * firingRate p.S_emax p.mu_e p.sig_e he + p.p_ei)

/-- Steady-state inhibitory-to-excitatory synaptic activity `I_ie*` from Eq. `(4)` (`p_ie = 0`). -/
noncomputable def eqIie (p : LileyParams) (hi : ℝ) : ℝ :=
  (p.Gam_i * Real.exp 1 / p.gam_i) * (p.N_ie * firingRate p.S_imax p.mu_i p.sig_i hi)

/-- Steady-state inhibitory-to-inhibitory synaptic activity `I_ii*` from Eq. `(6)` (`p_ii = 0`). -/
noncomputable def eqIii (p : LileyParams) (hi : ℝ) : ℝ :=
  (p.Gam_i * Real.exp 1 / p.gam_i) * (p.N_ii * firingRate p.S_imax p.mu_i p.sig_i hi)

/-- Equilibrium membrane-potential residual of Eq. `(1)`. -/
noncomputable def eqResE (p : LileyParams) (he hi : ℝ) : ℝ :=
  p.h_er - he + revFactor p.h_eeq p.h_er he * eqIee p he + revFactor p.h_ieq p.h_er he * eqIie p hi

/-- Equilibrium membrane-potential residual of Eq. `(2)`. -/
noncomputable def eqResI (p : LileyParams) (he hi : ℝ) : ℝ :=
  p.h_ir - hi + revFactor p.h_eeq p.h_ir hi * eqIei p he + revFactor p.h_ieq p.h_ir hi * eqIii p hi

/-- Canonical 7-tuple of spectral shape invariants `(alpha_e, gamma_e, beta_ee, alpha_i, gamma_i, beta_ii, C_ei)`
    extracted at equilibrium `(he, hi)`. -/
noncomputable def reducedShape7 (p : LileyParams) (he hi : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let ae := (1 + eqIee p he / |p.h_eeq - p.h_er| + eqIie p hi / |p.h_ieq - p.h_er|) / p.tau_e
  let ai := (1 + eqIei p he / |p.h_eeq - p.h_ir| + eqIii p hi / |p.h_ieq - p.h_ir|) / p.tau_i
  let dSe := firingRateDeriv p.S_emax p.mu_e p.sig_e he
  let dSi := firingRateDeriv p.S_imax p.mu_i p.sig_i hi
  let cee := p.Gam_e * p.gam_e * Real.exp 1 * p.N_ee * dSe
  let cei := p.Gam_e * p.gam_e * Real.exp 1 * p.N_ei * dSe
  let cie := p.Gam_i * p.gam_i * Real.exp 1 * p.N_ie * dSi
  let cii := p.Gam_i * p.gam_i * Real.exp 1 * p.N_ii * dSi
  let bee := revFactor p.h_eeq p.h_er he * cee / p.tau_e
  let bii := revFactor p.h_ieq p.h_ir hi * cii / p.tau_i
  let Cei := revFactor p.h_ieq p.h_er he * revFactor p.h_eeq p.h_ir hi * cei * cie / (p.tau_e * p.tau_i)
  (ae, p.gam_e, bee, ai, p.gam_i, bii, Cei)

/-- Overall linearized frequency-independent transfer gain `G` at equilibrium `he`. -/
noncomputable def reducedGainG (p : LileyParams) (he : ℝ) : ℝ :=
  revFactor p.h_eeq p.h_er he * p.Gam_e * p.gam_e * Real.exp 1 / p.tau_e

/-- Symmetry 1: uniform membrane voltage translation by `Delta`. -/
def symVoltageShift (Delta : ℝ) (p : LileyParams) : LileyParams :=
  { p with
    h_er := p.h_er + Delta
    h_ir := p.h_ir + Delta
    h_eeq := p.h_eeq + Delta
    h_ieq := p.h_ieq + Delta
    mu_e := p.mu_e + Delta
    mu_i := p.mu_i + Delta }

/-- Symmetry 2: inhibitory amplitude-connectivity rescaling by `lam > 0`. -/
noncomputable def symInhGammaN (lam : ℝ) (p : LileyParams) : LileyParams :=
  { p with
    Gam_i := lam * p.Gam_i
    N_ie := p.N_ie / lam
    N_ii := p.N_ii / lam }

/-- Symmetry 3: inhibitory maximum-rate-connectivity rescaling by `mu > 0`. -/
noncomputable def symInhSmaxN (mu : ℝ) (p : LileyParams) : LileyParams :=
  { p with
    S_imax := mu * p.S_imax
    N_ie := p.N_ie / mu
    N_ii := p.N_ii / mu }

/-- Symmetry 4: excitatory maximum-rate-connectivity rescaling by `mu > 0`. -/
noncomputable def symExcSmaxN (mu : ℝ) (p : LileyParams) : LileyParams :=
  { p with
    S_emax := mu * p.S_emax
    N_ee := p.N_ee / mu
    N_ei := p.N_ei / mu }

/-- Symmetry 5: uniform voltage-scale dilation by `kappa > 0`. -/
def symVoltageScale (kappa : ℝ) (p : LileyParams) : LileyParams :=
  { p with
    h_er := kappa * p.h_er
    h_ir := kappa * p.h_ir
    h_eeq := kappa * p.h_eeq
    h_ieq := kappa * p.h_ieq
    mu_e := kappa * p.mu_e
    mu_i := kappa * p.mu_i
    sig_e := kappa * p.sig_e
    sig_i := kappa * p.sig_i
    Gam_e := kappa * p.Gam_e
    Gam_i := kappa * p.Gam_i }

/-- Symmetry 6: excitatory amplitude-connectivity-drive rescaling by `lam > 0`. -/
noncomputable def symExcGammaNp (lam : ℝ) (p : LileyParams) : LileyParams :=
  { p with
    Gam_e := lam * p.Gam_e
    N_ee := p.N_ee / lam
    N_ei := p.N_ei / lam
    p_ee := p.p_ee / lam
    p_ei := p.p_ei / lam }

/-! ## Section 3: Least-Squares, Gamma Periodogram Likelihood, Profile Likelihood & MH Ratio (Eqs. 12-21) -/

/-- Least-squares spectral cost function `C(alpha) = sum_n (alpha * Shat_n - S_n)^2` (Eq. `(19)`). -/
def lsCost {N : ℕ} (S Shat : Fin N → ℝ) (alpha : ℝ) : ℝ :=
  ∑ n : Fin N, (alpha * Shat n - S n) ^ 2

/-- Analytic LS scale parameter `alpha_LS = (sum S_n Shat_n) / (sum Shat_n^2)` (Eq. `(12)`). -/
noncomputable def alphaLS {N : ℕ} (S Shat : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, S n * Shat n) / (∑ n : Fin N, (Shat n) ^ 2)

/-- Corrected Gamma periodogram PDF `f(s; K, Theta) = s^(K-1) exp(-s / Theta) / (Theta^K Gamma(K))`
    (Eq. `(13)` with exponent symbol corrected from bold lowercase `theta_n` to scale `Theta_n`). -/
noncomputable def gammaPDF (K Theta s : ℝ) : ℝ :=
  s ^ (K - 1) * Real.exp (-s / Theta) / (Theta ^ K * Real.Gamma K)

/-- Joint Gamma periodogram likelihood `p(S | theta, alpha)` (Eq. `(15)`). -/
noncomputable def gammaLikelihoodEq15 {N : ℕ} (S Shat : Fin N → ℝ) (K alpha : ℝ) : ℝ :=
  (1 / Real.Gamma K) ^ N *
    (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) *
    (K / alpha) ^ ((N : ℝ) * K) *
    Real.exp (-(K / alpha) * ∑ n : Fin N, S n / Shat n)

/-- Analytic ML scale parameter `alpha_ML = (1 / N) * sum (S_n / Shat_n)` (Eq. `(16)`). -/
noncomputable def alphaML {N : ℕ} (S Shat : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, S n / Shat n) / (N : ℝ)

/-- Profiled Gamma likelihood `p(S | theta)` (Eq. `(17)`). -/
noncomputable def profileLikelihoodEq17 {N : ℕ} (S Shat : Fin N → ℝ) (K : ℝ) : ℝ :=
  (K ^ K * Real.exp (-K) / Real.Gamma K) ^ N *
    (1 / alphaML S Shat) ^ ((N : ℝ) * K) *
    (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n)

/-- Metropolis-Hastings log-posterior ratio right-hand side (Eq. `(21)`). -/
noncomputable def mhLogRatioRHS {N : ℕ} (S Shat1 Shat2 : Fin N → ℝ) (K p01 p02 : ℝ) : ℝ :=
  K * (N : ℝ) * (Real.log (alphaML S Shat1) - Real.log (alphaML S Shat2)) +
    K * (∑ m : Fin N, (Real.log (Shat1 m) - Real.log (Shat2 m))) +
    Real.log p02 - Real.log p01

/-! ## Section 4: Fisher Information Matrix, Schur Complement, Dirichlet Bartlett & Rank (Eqs. 23-24) -/

/-- Fixed-`alpha` Gamma Fisher Information Matrix `I_Eq24 = K * G^T * G` (Eq. `(24)`). -/
def fimEq24 {N p : ℕ} (K : ℝ) (G : Matrix (Fin N) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  K • (Matrix.transpose G * G)

/-- Frequency-averaged column mean `gbar_mu = (1 / N) * sum_n G_{n, mu}`. -/
noncomputable def colMean {N p : ℕ} (G : Matrix (Fin N) (Fin p) ℝ) (mu : Fin p) : ℝ :=
  (∑ n : Fin N, G n mu) / (N : ℝ)

/-- Frequency-centered log-sensitivity matrix `G_cent_{n, mu} = G_{n, mu} - gbar_mu`. -/
noncomputable def centeredSens {N p : ℕ} (G : Matrix (Fin N) (Fin p) ℝ) : Matrix (Fin N) (Fin p) ℝ :=
  Matrix.of fun n mu => G n mu - colMean G mu

/-- Scale-profiled Schur-complement FIM `I_Schur = K * G_cent^T * G_cent`. -/
noncomputable def fimSchur {N p : ℕ} (K : ℝ) (G : Matrix (Fin N) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  K • (Matrix.transpose (centeredSens G) * centeredSens G)

/-- Exact Dirichlet profile-score FIM `I_Dir = (N*K / (N*K + 1)) * I_Schur` for Eq. `(17)`. -/
noncomputable def fimDirichlet {N p : ℕ} (K : ℝ) (G : Matrix (Fin N) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (((N : ℝ) * K) / ((N : ℝ) * K + 1)) • fimSchur K G

/-! ## Section 5: Kullback-Leibler Divergence & Sloppiness Alignment (Eq. 22, Figs. 5-10, Table 2) -/

/-- Discrete Kullback-Leibler divergence `D_KL(p || q) = sum_k p_k * ln(p_k / q_k)`. -/
noncomputable def discreteKLD {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, p k * Real.log (p k / q k)

/-- Continuous Kullback-Leibler divergence against the uniform prior on `(a, b]` (Eq. `(22)`). -/
noncomputable def contKLDUniform (a b : ℝ) (p : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioc a b, p x * Real.log (p x * (b - a))

/-! ## Five Core Formal Statements -/

/-- Statement 1: Liley neural population synaptic alpha-kernel ODE, peak amplitude `Gamma`, and
    steady-state integral `Gamma * e / gamma` (Eqs. `(3)-(6)`), sigmoid firing-rate bounds,
    exact logistic derivative, and maximum slope (Eq. `(7)`), physiological equilibrium convex
    hull (Eqs. `(1)-(2)`), and verbatim refutation of the Table 1 Row 4 erratum (`h_i^eq` printed
    as `[-20, 10] mV` instead of hyperpolarizing `[-90, -65] mV`, reversing inhibitory drive and
    feedback signs). -/
def StatementLileyModelSynapticKernelSigmoidAndTable1Errata : Prop :=
  (∀ Gamma gamma : ℝ, 0 < Gamma → 0 < gamma →
    synapticKernel Gamma gamma 0 = 0 ∧
    synapticKernelDeriv Gamma gamma 0 = Gamma * gamma * Real.exp 1 ∧
    (∀ t : ℝ,
      HasDerivAt (synapticKernel Gamma gamma) (synapticKernelDeriv Gamma gamma t) t ∧
      HasDerivAt (synapticKernelDeriv Gamma gamma) (synapticKernelDeriv2 Gamma gamma t) t ∧
      synapticKernelDeriv2 Gamma gamma t + 2 * gamma * synapticKernelDeriv Gamma gamma t +
        gamma ^ 2 * synapticKernel Gamma gamma t = 0) ∧
    synapticKernel Gamma gamma (1 / gamma) = Gamma ∧
    (∀ t : ℝ, 0 ≤ t → synapticKernel Gamma gamma t ≤ Gamma) ∧
    (∀ t : ℝ, 0 ≤ t → t ≠ 1 / gamma → synapticKernel Gamma gamma t < Gamma) ∧
    ∫ t in Set.Ioi (0 : ℝ), synapticKernel Gamma gamma t = Gamma * Real.exp 1 / gamma) ∧
  (∀ Smax mu sig : ℝ, 0 < Smax → 0 < sig →
    firingRate Smax mu sig mu = Smax / 2 ∧
    (∀ h : ℝ, 0 < firingRate Smax mu sig h ∧ firingRate Smax mu sig h < Smax) ∧
    (∀ h : ℝ,
      HasDerivAt (firingRate Smax mu sig) (firingRateDeriv Smax mu sig h) h ∧
      0 < firingRateDeriv Smax mu sig h ∧
      firingRateDeriv Smax mu sig h ≤ Real.sqrt 2 * Smax / (4 * sig)) ∧
    firingRateDeriv Smax mu sig mu = Real.sqrt 2 * Smax / (4 * sig) ∧
    StrictMono (firingRate Smax mu sig)) ∧
  (∀ hRest hEeq hIeq hStar Ie Ii : ℝ,
    hIeq < hRest → hRest < hEeq → 0 ≤ Ie → 0 ≤ Ii →
    revFactor hEeq hRest hRest = 1 ∧
    revFactor hIeq hRest hRest = -1 ∧
    (hRest - hStar + revFactor hEeq hRest hStar * Ie + revFactor hIeq hRest hStar * Ii = 0 →
      hIeq < hStar ∧ hStar < hEeq)) ∧
  (∀ hRest hIeq : ℝ, -80 ≤ hRest → hRest ≤ -60 → -20 ≤ hIeq → hIeq ≤ 10 →
    40 ≤ hIeq - hRest ∧
    revFactor hIeq hRest hRest = 1 ∧
    (∀ h : ℝ, -80 ≤ h → h < -20 → 0 < revFactor hIeq hRest h)) ∧
  (∀ hErest hIrest hEq hE hI Iee Iie Iei Iii cei cie cii tauE tauI : ℝ,
    -80 ≤ hErest → hErest ≤ -60 → -80 ≤ hIrest → hIrest ≤ -60 →
    -20 ≤ hEq → hEq ≤ 10 →
    0 < Iee → 0 < Iie → 0 < Iei → 0 < Iii →
    0 < cei → 0 < cie → 0 < cii → 0 < tauE → 0 < tauI →
    hErest - hE + revFactor hEq hErest hE * Iee + revFactor hEq hErest hE * Iie = 0 →
    hIrest - hI + revFactor hEq hIrest hI * Iei + revFactor hEq hIrest hI * Iii = 0 →
    hErest < hE ∧ hE < hEq ∧ hIrest < hI ∧ hI < hEq ∧
    0 < revFactor hEq hErest hE ∧
    0 < revFactor hEq hIrest hI * cii / tauI ∧
    0 < revFactor hEq hErest hE * revFactor hEq hIrest hI * cei * cie / (tauE * tauI))

/-- Statement 2: Exact 6x6 linearized determinant and Cramer numerator for Eqs. `(1)-(7)`,
    exact degree-4 pole-zero cancellation `k_33 * k_55` deriving verbatim Eqs. `(8)-(10)`,
    canonical 8-parameter / 7-shape-parameter spectral reduction with even power spectrum
    Eq. `(11)`, and exact 6-dimensional nonlinear Lie symmetry group of Eqs. `(1)-(7)` fixing
    all four time-scale parameters `(tau_e, tau_i, gamma_e, gamma_i)`. -/
def StatementLinearizedTransferCancellationAndCanonical7ParamReduction : Prop :=
  (∀ k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62 : ℂ,
    Matrix.det (linearizedMatrix6 k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62) =
      (k11 * k33 - k13 * k31) * (k22 * k66 - k26 * k62) * k44 * k55 -
        k15 * k24 * k41 * k52 * k33 * k66 ∧
    Matrix.det (linearizedCramerNum6 k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62) =
      -(k13 * k44 * k55 * (k22 * k66 - k26 * k62))) ∧
  (∀ k11 k22 k33 k55 k13 k15 k24 k26 k31 k41 k52 k62 : ℂ,
    k33 ≠ 0 → k55 ≠ 0 → k13 ≠ 0 →
    k13 * k31 - k11 * k33 ≠ 0 →
    k22 * k55 - k26 * k62 ≠ 0 →
    (k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) - k15 * k24 * k41 * k52 ≠ 0 →
    Matrix.det (linearizedCramerNum6 k22 k33 k33 k55 k55 k13 k15 k24 k26 k52 k62) /
        Matrix.det (linearizedMatrix6 k11 k22 k33 k33 k55 k55 k13 k15 k24 k26 k31 k41 k52 k62) =
      transferEq8 k11 k22 k33 k55 k13 k15 k24 k26 k31 k41 k52 k62) ∧
  (∀ te ti ae ai ge gi bee bii Cei k13 k15 k24 k26 k31 k41 k52 k62 s : ℂ,
    te ≠ 0 → ti ≠ 0 → k13 ≠ 0 →
    k13 * k31 = te * bee →
    k26 * k62 = ti * bii →
    k15 * k24 * k41 * k52 = te * ti * Cei →
    te * reducedPe ae ge bee s ≠ 0 →
    ti * reducedPi ai gi bii s ≠ 0 →
    reducedPe ae ge bee s * reducedPi ai gi bii s - Cei ≠ 0 →
    transferEq8 (te * (s + ae)) (ti * (s + ai)) ((s + ge) ^ 2) ((s + gi) ^ 2)
        k13 k15 k24 k26 k31 k41 k52 k62 =
      reducedTransfer (-(k13 / te)) ae ge bee ai gi bii Cei s) ∧
  (∀ G ae ge bee ai gi bii Cei w : ℝ,
    Complex.normSq
        (reducedTransfer (G : ℂ) (ae : ℂ) (ge : ℂ) (bee : ℂ) (ai : ℂ) (gi : ℂ) (bii : ℂ)
          (Cei : ℂ) (Complex.I * (w : ℂ))) =
      reducedSpectrum G ae ge bee ai gi bii Cei w ∧
    reducedSpectrum G ae ge bee ai gi bii Cei (-w) =
      reducedSpectrum G ae ge bee ai gi bii Cei w ∧
    0 ≤ reducedSpectrum G ae ge bee ai gi bii Cei w) ∧
  (∀ (p : LileyParams) (he hi Delta lamI muI muE kappa lamE : ℝ),
    0 < lamI → 0 < muI → 0 < muE → 0 < kappa → 0 < lamE →
    (eqResE (symVoltageShift Delta p) (he + Delta) (hi + Delta) = eqResE p he hi ∧
     eqResI (symVoltageShift Delta p) (he + Delta) (hi + Delta) = eqResI p he hi ∧
     reducedShape7 (symVoltageShift Delta p) (he + Delta) (hi + Delta) = reducedShape7 p he hi ∧
     reducedGainG (symVoltageShift Delta p) (he + Delta) = reducedGainG p he) ∧
    (eqResE (symInhGammaN lamI p) he hi = eqResE p he hi ∧
     eqResI (symInhGammaN lamI p) he hi = eqResI p he hi ∧
     reducedShape7 (symInhGammaN lamI p) he hi = reducedShape7 p he hi ∧
     reducedGainG (symInhGammaN lamI p) he = reducedGainG p he) ∧
    (eqResE (symInhSmaxN muI p) he hi = eqResE p he hi ∧
     eqResI (symInhSmaxN muI p) he hi = eqResI p he hi ∧
     reducedShape7 (symInhSmaxN muI p) he hi = reducedShape7 p he hi ∧
     reducedGainG (symInhSmaxN muI p) he = reducedGainG p he) ∧
    (eqResE (symExcSmaxN muE p) he hi = eqResE p he hi ∧
     eqResI (symExcSmaxN muE p) he hi = eqResI p he hi ∧
     reducedShape7 (symExcSmaxN muE p) he hi = reducedShape7 p he hi ∧
     reducedGainG (symExcSmaxN muE p) he = reducedGainG p he) ∧
    (eqResE (symVoltageScale kappa p) (kappa * he) (kappa * hi) = kappa * eqResE p he hi ∧
     eqResI (symVoltageScale kappa p) (kappa * he) (kappa * hi) = kappa * eqResI p he hi ∧
     reducedShape7 (symVoltageScale kappa p) (kappa * he) (kappa * hi) = reducedShape7 p he hi ∧
     reducedGainG (symVoltageScale kappa p) (kappa * he) = kappa * reducedGainG p he) ∧
    (eqResE (symExcGammaNp lamE p) he hi = eqResE p he hi ∧
     eqResI (symExcGammaNp lamE p) he hi = eqResI p he hi ∧
     reducedShape7 (symExcGammaNp lamE p) he hi = reducedShape7 p he hi ∧
     reducedGainG (symExcGammaNp lamE p) he = lamE * reducedGainG p he))

/-- Statement 3: Least-squares optimal scaling Eq. `(12)` & Pythagorean decomposition Eq. `(19)`,
    Gamma periodogram PDF normalization/mean/variance (auditing Eq. `(13)`), joint likelihood
    Eq. `(15)`, unique global MLE Eq. `(16)` & LS-vs-ML weighted-average covariance identity,
    profile likelihood Eq. `(17)` AM-GM / Itakura-Saito global optimality and scale invariance,
    exact MH log-ratio Eq. `(21)`, and exact `(-N)`-homogeneity / non-integrability audit proving
    Eq. `(17)` is an improper likelihood in `S`. -/
def StatementLSAndMLSpectralScaleOptimaAndProfileLikelihood : Prop :=
  (∀ (N : ℕ) (S Shat : Fin N → ℝ) (alpha c : ℝ),
    0 < N → (∀ n, 0 < Shat n) → 0 < c →
    lsCost S Shat alpha =
      lsCost S Shat (alphaLS S Shat) + (alpha - alphaLS S Shat) ^ 2 * ∑ n, (Shat n) ^ 2 ∧
    lsCost S Shat (alphaLS S Shat) ≤ lsCost S Shat alpha ∧
    lsCost S (fun n => c * Shat n) (alphaLS S (fun n => c * Shat n)) =
      lsCost S Shat (alphaLS S Shat) ∧
    ((∀ n, 0 < S n) →
      alphaLS S Shat - alphaML S Shat =
        (∑ n : Fin N, ((Shat n) ^ 2 - (∑ m : Fin N, (Shat m) ^ 2) / (N : ℝ)) * (S n / Shat n)) /
          (∑ n : Fin N, (Shat n) ^ 2))) ∧
  (∀ K Theta : ℝ, 0 < K → 0 < Theta →
    (∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s = 1) ∧
    (∫ s in Set.Ioi (0 : ℝ), s * gammaPDF K Theta s = K * Theta) ∧
    (∫ s in Set.Ioi (0 : ℝ), (s - K * Theta) ^ 2 * gammaPDF K Theta s = K * Theta ^ 2)) ∧
  (∀ (N : ℕ) (S Shat : Fin N → ℝ) (K alpha : ℝ),
    0 < N → (∀ n, 0 < S n) → (∀ n, 0 < Shat n) → 0 < K → 0 < alpha →
    (∏ n : Fin N, gammaPDF K (alpha * Shat n / K) (S n)) = gammaLikelihoodEq15 S Shat K alpha ∧
    gammaLikelihoodEq15 S Shat K (alphaML S Shat) = profileLikelihoodEq17 S Shat K ∧
    Real.log (gammaLikelihoodEq15 S Shat K (alphaML S Shat)) -
        Real.log (gammaLikelihoodEq15 S Shat K alpha) =
      (N : ℝ) * K * (alphaML S Shat / alpha - 1 - Real.log (alphaML S Shat / alpha)) ∧
    gammaLikelihoodEq15 S Shat K alpha ≤ profileLikelihoodEq17 S Shat K ∧
    (alpha ≠ alphaML S Shat → gammaLikelihoodEq15 S Shat K alpha < profileLikelihoodEq17 S Shat K)) ∧
  (∀ (N : ℕ) (S Shat : Fin N → ℝ) (K c : ℝ),
    0 < N → (∀ n, 0 < S n) → (∀ n, 0 < Shat n) → 0 < K → 0 < c →
    profileLikelihoodEq17 S (fun n => c * Shat n) K = profileLikelihoodEq17 S Shat K ∧
    profileLikelihoodEq17 S Shat K ≤
      (K ^ K * Real.exp (-K) / Real.Gamma K) ^ N * (∏ n : Fin N, (S n)⁻¹) ∧
    (profileLikelihoodEq17 S Shat K =
        (K ^ K * Real.exp (-K) / Real.Gamma K) ^ N * (∏ n : Fin N, (S n)⁻¹) ↔
      ∃ scale : ℝ, 0 < scale ∧ ∀ n : Fin N, S n = scale * Shat n) ∧
    profileLikelihoodEq17 (fun n => c * S n) Shat K =
      (c ^ N)⁻¹ * profileLikelihoodEq17 S Shat K) ∧
  (∀ (N : ℕ) (S Shat1 Shat2 : Fin N → ℝ) (K p01 p02 : ℝ),
    0 < N → (∀ n, 0 < S n) → (∀ n, 0 < Shat1 n) → (∀ n, 0 < Shat2 n) →
    0 < K → 0 < p01 → 0 < p02 →
    Real.log ((profileLikelihoodEq17 S Shat2 K / profileLikelihoodEq17 S Shat1 K) * (p02 / p01)) =
      mhLogRatioRHS S Shat1 Shat2 K p01 p02) ∧
  (∀ K sh : ℝ, 0 < K → 0 < sh →
    (∀ s : ℝ, 0 < s →
      profileLikelihoodEq17 (fun _ : Fin 1 => s) (fun _ : Fin 1 => sh) K =
        (K ^ K * Real.exp (-K) / Real.Gamma K) * s⁻¹) ∧
    ¬ MeasureTheory.IntegrableOn
        (fun s : ℝ => profileLikelihoodEq17 (fun _ : Fin 1 => s) (fun _ : Fin 1 => sh) K)
        (Set.Ioi (0 : ℝ)))

/-- Statement 4: Exact fixed-`alpha` Gamma score-moment derivation of Eq. `(24)` and PSD structure,
    exact Schur-complement profiled FIM and Dirichlet Bartlett identity for Eq. `(17)` under
    Eq. `(15)`, exact scale-invariance violation audit of Eq. `(24)`, and exact chain-rule
    algebraic rank ceilings `rank(I_Eq24) <= 8` (`dim ker >= 14`) and `rank(I_Schur) <= 7`
    (`dim ker >= 15`) for the 22-parameter Liley model. -/
def StatementGammaFIMExactDerivationProfiledAuditAndRankBounds : Prop :=
  (∀ K Theta : ℝ, 0 < K → 0 < Theta →
    (∀ s : ℝ, 0 < s →
      HasDerivAt (fun th : ℝ => Real.log (gammaPDF K th s)) ((s / Theta - K) / Theta) Theta) ∧
    (∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s * (s / Theta - K) = 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s * (s / Theta - K) ^ 2 = K)) ∧
  (∀ (N p : ℕ) (K alpha : ℝ) (G : Matrix (Fin N) (Fin p) ℝ),
    0 < N → 0 < K → 0 < alpha →
    (∀ v : Fin p → ℝ,
      0 ≤ dotProduct v (Matrix.mulVec (fimEq24 K G) v) ∧
      0 ≤ dotProduct v (Matrix.mulVec (fimSchur K G) v) ∧
      dotProduct v (Matrix.mulVec (fimEq24 K G - fimSchur K G) v) =
        (N : ℝ) * K * (∑ mu : Fin p, colMean G mu * v mu) ^ 2) ∧
    (∀ mu nu : Fin p,
      fimEq24 K G mu nu -
        ((K / alpha) * ∑ n : Fin N, G n mu) * ((N : ℝ) * K / alpha ^ 2)⁻¹ *
          ((K / alpha) * ∑ n : Fin N, G n nu) =
        fimSchur K G mu nu) ∧
    (∀ mu nu : Fin p,
      let eW2 := (K + 1) / ((N : ℝ) * ((N : ℝ) * K + 1))
      let eWm := K / ((N : ℝ) * ((N : ℝ) * K + 1))
      (K * (N : ℝ)) ^ 2 *
        ((eW2 - eWm) * (∑ n : Fin N, G n mu * G n nu) +
          (eWm - 1 / (N : ℝ) ^ 2) * (∑ n : Fin N, G n mu) * (∑ m : Fin N, G m nu)) =
        fimDirichlet K G mu nu ∧
      (K * (N : ℝ)) *
        ((1 / (N : ℝ) - (eW2 - eWm)) * (∑ n : Fin N, G n mu * G n nu) -
          eWm * (∑ n : Fin N, G n mu) * (∑ m : Fin N, G m nu)) =
        fimDirichlet K G mu nu)) ∧
  (∀ (N p : ℕ) (K : ℝ) (G : Matrix (Fin N) (Fin p) ℝ) (kappa : Fin p → ℝ),
    0 < N → 0 < K →
    let Gshift : Matrix (Fin N) (Fin p) ℝ := Matrix.of fun n mu => G n mu + kappa mu
    fimSchur K Gshift = fimSchur K G ∧
    fimDirichlet K Gshift = fimDirichlet K G ∧
    (∀ (mu : Fin p) (c : ℝ), (∀ n : Fin N, G n mu = c) → c ≠ 0 →
      fimSchur K G mu mu = 0 ∧
      fimDirichlet K G mu mu = 0 ∧
      fimEq24 K G mu mu = (N : ℝ) * K * c ^ 2 ∧
      0 < fimEq24 K G mu mu)) ∧
  (∀ (N r p : ℕ) (K : ℝ) (A : Matrix (Fin N) (Fin r) ℝ) (B : Matrix (Fin r) (Fin p) ℝ),
    Matrix.rank (fimEq24 K (A * B)) ≤ r ∧
    p - r ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (fimEq24 K (A * B))))) ∧
  (∀ (N : ℕ) (K c0 : ℝ) (A : Matrix (Fin N) (Fin 8) ℝ) (B : Matrix (Fin 8) (Fin 22) ℝ),
    0 < N → (∀ n : Fin N, A n 0 = c0) →
    Matrix.rank (fimEq24 K (A * B)) ≤ 8 ∧
    14 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (fimEq24 K (A * B)))) ∧
    Matrix.rank (fimSchur K (A * B)) ≤ 7 ∧
    15 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (fimSchur K (A * B)))))

/-- Statement 5: Kullback-Leibler divergence Eq. `(22)` Gibbs nonnegativity, uniform-prior
    entropy bounds, histogram-coarsening data-processing inequality explaining the 10-bin PSO
    ceiling `ln 10 < 2.31` nats (Fig. 5), continuous Gaussian-entropy variance lower bound
    verified at Table 2's `gamma_i` MCMC precision (`sigma = 0.0215` giving `D_KL > 2.5 > ln 10`),
    and unit-eigenvector direction-cosine sum rule in `R^22` (Figs. 9-10). -/
def StatementKLDInformationGainAndSloppyParameterBounds : Prop :=
  (∀ (m : ℕ) (p q : Fin m → ℝ),
    0 < m → (∀ k, 0 < p k) → (∀ k, 0 < q k) →
    (∑ k, p k = 1) → (∑ k, q k = 1) →
    0 ≤ discreteKLD p q ∧
    (discreteKLD p q = 0 ↔ ∀ k, p k = q k)) ∧
  (∀ (m : ℕ) (p : Fin m → ℝ),
    0 < m → (∀ k, 0 < p k) → (∑ k, p k = 1) →
    0 ≤ discreteKLD p (fun _ => 1 / (m : ℝ)) ∧
    discreteKLD p (fun _ => 1 / (m : ℝ)) ≤ Real.log (m : ℝ)) ∧
  (∀ (m B : ℕ) (f : Fin m → Fin B) (p q : Fin m → ℝ),
    (∀ k, 0 < p k) → (∀ k, 0 < q k) →
    let P : Fin B → ℝ := fun b => ∑ k ∈ Finset.univ.filter (fun k => f k = b), p k
    let Q : Fin B → ℝ := fun b => ∑ k ∈ Finset.univ.filter (fun k => f k = b), q k
    (∀ b, 0 < P b) → (∀ b, 0 < Q b) →
    discreteKLD P Q ≤ discreteKLD p q) ∧
  (∀ (a b c w : ℝ) (p : ℝ → ℝ),
    a < b → 0 < w → w ≤ b - a →
    (MeasureTheory.IntegrableOn p (Set.Ioc a b) ∧
     MeasureTheory.IntegrableOn (fun x => p x * Real.log (p x * (b - a))) (Set.Ioc a b) ∧
     (∀ x ∈ Set.Ioc a b, 0 < p x) ∧
     (∫ x in Set.Ioc a b, p x = 1) →
       0 ≤ contKLDUniform a b p) ∧
    (∫ _x in Set.Ioc c (c + w), (1 / w) * Real.log ((1 / w) * (b - a)) = Real.log ((b - a) / w))) ∧
  (∀ (mu sig : ℝ) (p : ℝ → ℝ),
    0 < sig →
    MeasureTheory.IntegrableOn p (Set.Ioc (-1 : ℝ) 1) →
    MeasureTheory.IntegrableOn (fun x => p x * Real.log (p x * 2)) (Set.Ioc (-1 : ℝ) 1) →
    MeasureTheory.IntegrableOn (fun x => (x - mu) ^ 2 * p x) (Set.Ioc (-1 : ℝ) 1) →
    (∀ x ∈ Set.Ioc (-1 : ℝ) 1, 0 < p x) →
    (∫ x in Set.Ioc (-1 : ℝ) 1, p x = 1) →
    (∫ x in Set.Ioc (-1 : ℝ) 1, (x - mu) ^ 2 * p x = sig ^ 2) →
    (1 / 2 : ℝ) * Real.log (2 / (Real.pi * Real.exp 1 * sig ^ 2)) ≤ contKLDUniform (-1) 1 p) ∧
  (Real.log 10 < 231 / 100 ∧
   (5 / 2 : ℝ) < (1 / 2 : ℝ) * Real.log (2 / (Real.pi * Real.exp 1 * (215 / 10000 : ℝ) ^ 2))) ∧
  (∀ v : Fin 22 → ℝ, (∑ i : Fin 22, (v i) ^ 2 = 1) →
    (∑ i : Fin 22, (Real.cos (Real.arccos (v i))) ^ 2 = 1) ∧
    (∃ i : Fin 22, 1 / Real.sqrt 22 ≤ |v i|) ∧
    (∃ j : Fin 22, |v j| ≤ 1 / Real.sqrt 22))

theorem nonvacuous :
    ∃ (Gamma gamma Smax mu sig hRest hEeq hIeq : ℝ),
      0 < Gamma ∧ 0 < gamma ∧ 0 < Smax ∧ 0 < sig ∧
      hIeq < hRest ∧ hRest < hEeq ∧
      synapticKernel Gamma gamma (1 / gamma) = Gamma ∧
      firingRate Smax mu sig mu = Smax / 2 ∧
      revFactor hEeq hRest hRest = 1 ∧
      revFactor hIeq hRest hRest = -1 := by
  refine ⟨7 / 10, 8 / 100, 1 / 10, -50, 5, -70, 0, -85,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold synapticKernel
    have hexp : Real.exp 1 * Real.exp (-(8 / 100 : ℝ) * (1 / (8 / 100))) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc
      (7 / 10 : ℝ) * (8 / 100) * Real.exp 1 * (1 / (8 / 100)) *
          Real.exp (-(8 / 100) * (1 / (8 / 100)))
        = (7 / 10) * (Real.exp 1 * Real.exp (-(8 / 100) * (1 / (8 / 100)))) := by ring
      _ = 7 / 10 := by rw [hexp]; ring
  · unfold firingRate; norm_num
  · unfold revFactor; norm_num
  · unfold revFactor; norm_num

end BioProblems.NeuralPopulationIdentifiability
