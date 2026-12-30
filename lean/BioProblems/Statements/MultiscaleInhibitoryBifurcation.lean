import Mathlib

/-!
# Multi-Scale Model of an Inhibitory Network Shows Optimal Properties Near Bifurcation

Formal specification for Christopher L. Buckley and Thomas Nowotny (2011),
*Physical Review Letters* 106(23): 238109
(DOI:10.1103/PhysRevLett.106.238109, PMC3276847, PMID:21770552).

Encodes all 11 display equations, inline definitions, and footnotes `[20]-[21]` of the
multi-scale reduction of the moth antennal lobe macroglomerular complex (MGC) inhibitory
local neuron (LN) network—from Hodgkin-Huxley conductance-based synapses through adiabatic
rate-model reduction to two-population mean-field bifurcation and exact closed-form dynamic
range—together with formal audits of 7 verified published errata:
1. Conductance-based model & synapse reduction (Eqs. `(1)-(6)`): exact periodic steady-state
   bounds, period time-average matching Eq. `(5)` via `intervalIntegral`, ripple bound
   `s_max^per - s_min^per < alpha * t_r`, plus verbatim audits of Erratum #1 (double-negative
   sign in Eq. `(1)` + Eq. `(3)` turning inhibitory synapses depolarizing/anti-damping for
   `V > V_rev = -90 mV` and negating the Eq. `(6)` drive) and Erratum #2 (missing `1 / m` in
   `theta_i = I_{i,DC} + C` vs exact `I_{i,DC} + C / m`).
2. Globally stable rate dynamics & baseline equilibrium (Eqs. `(7)-(8)`, Section S3,
   Footnote `[20]`): exact Eq. `(8)` baseline bias placing all neurons strictly in the active
   linear branch, exact eigenvalue-shift criterion, plus verbatim audits of Erratum #3
   (missing minus sign in `kappa = p_lambda beta / lambda_max(gamma_c G_tilde)` scaling by
   the Perron-Frobenius synchronous mode instead of `lambda_max(-gamma_c G_tilde)`, delaying
   bifurcation from `p_lambda = 1` to `(rho + 1) / (rho - 1)`) and Erratum #4 (inverted ratio
   `s*_printed = beta F / (alpha t_r)` vs exact `alpha t_r F / beta`, off by `(beta / (alpha t_r))^2`
   = `10^-4` in kHz/ms units, plus duplicate `s_min^*` label).
3. Linearized disinhibitory pathway & Neumann expansion (Eqs. `(9)-(10)`, Section S4):
   exact Eq. `(9)` inverse and eigendecomposition `sigma* = -gamma_c Q Lambda^{-1} Q^{-1} I`,
   exact first-order Neumann truncation `I - (gamma_c / beta) G`, and verbatim audit of
   Erratum #5 (spurious symmetrization `(G + G^T) / 2` in Eq. `(10)`, carrying a first-order
   error `(gamma_c / (2 beta)) (G - G^T)` refuted on nilpotent `2 x 2` feedforward `1 -> 2`
   and reverse `2 -> 1` networks).
4. Population-averaged mean-field nonlinearity `Phi[u]` (Section S5, Footnote `[21]`):
   exact integral derivation of Footnote `[21]` and `Phi_exact(u)` for uniform baseline
   `[s_min^*, s_max^*]`, global `C^1` smoothness, monotonicity, nonnegativity floor
   `Phi_exact(u) >= -beta s_bar`, exact quadratic excess `Phi_exact(u) - gamma_c u =
   gamma_c / (2 (a - b)) * (a - u)^2`, and verbatim audit of Erratum #6 (`+ (u^2 + b^2) / 2`
   sign flip in printed `Phi[u]`, making it discontinuous at both knots `b` and `a`, dropping
   strictly below the `-beta s_bar` floor, and flipping convexity to concavity).
5. Two-population mean-field bifurcation, asymptotic gain, and exact closed-form dynamic range
   (Eq. `(11)`, Sections S5-S6): real distinct Jacobian spectrum (no Hopf bifurcation),
   strictly disinhibitory leading eigenvector, exact coupling-ratio bifurcation threshold
   `rho_c = sqrt((N_+ - 1)(N_- - 1) / (N_+ N_-))` and unique critical coupling `kappa_c`,
   verbatim audit of Erratum #7 (missing minus sign in both Section S6 asymptotic gain formulas
   `d sigma^{-*} / dI` vs exact `-gamma_c^2 kappa P rho N_+ / (lambda_1 lambda_2) < 0`),
   strict decrease of total evoked activity approaching criticality from below, exact closed-form
   analytical dynamic range `I_max / I_min = f_max / f_min + (beta (beta + A_+) / det(J_MF)) *
   (sqrt((r_F - 1) / (r_F + 1)) - sqrt(1 - f_max))^2 / f_min` proving unbounded DR divergence
   as `p_lambda -> 1^-`, baseline-heterogeneity necessity (`r_F = 1` gives constant `19`),
   weak-coupling dip for `N_- > 1`, and exact supercritical (`p_lambda > 1`) symmetry-breaking
   equilibria jumping strictly past the linear zone (`|sigma^-| > s_min^*`).
-/

namespace BioProblems.MultiscaleInhibitoryBifurcation

/-! ## Section 1: Conductance-based model & synapse reduction (Eqs. `(1)-(6)`) -/

/-- Threshold-linear (ReLU) activation `[x]_+ = max x 0` (Eq. `(4)`). -/
def relu (x : ℝ) : ℝ := max x 0

/-- Linearized F-I curve `F(I) = [m I + C]_+` with spike-frequency adaptation (Eq. `(4)`). -/
def fiCurve (m C I : ℝ) : ℝ := relu (m * I + C)

/-- Exact periodic trough of Eq. `(2)` for a periodic spike train of frequency `F` (`T = 1 / F > t_r`):
    `s_min^per = (alpha / beta) * (exp(beta * t_r) - 1) / (exp(beta / F) - 1)`. -/
noncomputable def synapsePeriodicMin (alpha beta tr F : ℝ) : ℝ :=
  (alpha / beta) * (Real.exp (beta * tr) - 1) / (Real.exp (beta / F) - 1)

/-- Exact periodic peak of Eq. `(2)` for a periodic spike train of frequency `F` (`T = 1 / F > t_r`):
    `s_max^per = (alpha / beta) * (1 - exp(-beta * t_r)) / (1 - exp(-beta / F))`. -/
noncomputable def synapsePeriodicMax (alpha beta tr F : ℝ) : ℝ :=
  (alpha / beta) * (1 - Real.exp (-(beta * tr))) / (1 - Real.exp (-(beta / F)))

/-- Exact smooth steady state `s* = (alpha * t_r * F) / beta` of Eq. `(5)`. -/
noncomputable def synapseSteadyExact (alpha beta tr F : ℝ) : ℝ :=
  alpha * tr * F / beta

/-- Verbatim printed steady-state formula `s*_printed = (beta * F) / (alpha * t_r)` from Section S3
    (inverted ratio of `beta` and `alpha * t_r`). -/
noncomputable def synapseSteadyPrinted (alpha beta tr F : ℝ) : ℝ :=
  beta * F / (alpha * tr)

/-- Exact solution of Eq. `(2)` on the transmitter-release rise phase `t in [0, t_r]`. -/
noncomputable def synapseRiseSol (alpha beta s0 t : ℝ) : ℝ :=
  s0 * Real.exp (-(beta * t)) + (alpha / beta) * (1 - Real.exp (-(beta * t)))

/-- Exact solution of Eq. `(2)` on the exponential decay phase `t in [t_r, T]`. -/
noncomputable def synapseDecaySol (beta tr sPeak t : ℝ) : ℝ :=
  sPeak * Real.exp (-(beta * (t - tr)))

/-- Physical outward inhibitory synaptic current `I_syn^exact = +g_tot * (V - V_rev)`
    entering Eq. `(1)` with `-I_syn^exact` (matching leak current `I_L = g_L * (V - E_L)`). -/
def synapticCurrentExact (gTot V Vrev : ℝ) : ℝ :=
  gTot * (V - Vrev)

/-- Verbatim printed Eq. `(3)` synaptic current `I_syn^printed = -g_tot * (V - V_rev)`. -/
def synapticCurrentPrintedEq3 (gTot V Vrev : ℝ) : ℝ :=
  -(gTot * (V - Vrev))

/-- Effective gain constant `gamma_c = alpha * m * t_r` in Eq. `(6)`. -/
def gammaC (alpha m tr : ℝ) : ℝ := alpha * m * tr

/-- Exact bias offset `theta_exact = I_DC + C / m` obtained by factoring `m > 0` out of Eq. `(4)`. -/
noncomputable def thetaExact (Idc C m : ℝ) : ℝ := Idc + C / m

/-- Verbatim printed bias offset `theta_printed = I_DC + C` in Section S2. -/
def thetaPrinted (Idc C : ℝ) : ℝ := Idc + C

/-! ## Section 2: Globally stable rate network, scaling `kappa`, and baseline Eq. `(8)` -/

/-- Rate-model ODE RHS `ds_i/dt = -beta s_i + gamma_c [(-G s)_i + theta_i + I_i]_+` (Eq. `(6)`). -/
def rateModelRHS {n : ℕ} (beta gamC : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (theta Iext s : Fin n → ℝ) (i : Fin n) : ℝ :=
  -beta * s i + gamC * relu (-(G.mulVec s i) + theta i + Iext i)

/-- Exact Eq. `(8)` baseline bias `theta_i = (beta / gamma_c) s*_i + (G s*)_i` for positive `s*_i`. -/
noncomputable def baselineBiasEq8 {n : ℕ} (beta gamC : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (sStar : Fin n → ℝ) (i : Fin n) : ℝ :=
  (beta / gamC) * sStar i + G.mulVec sStar i

/-- Two-population symmetric block coupling matrix `[[M, rho M], [rho M, M]]`. -/
def twoPopMatrix (M rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M, rho * M; rho * M, M]

/-- Exact scaling factor `kappa_exact = p_lambda * beta / lambda_max(-gamma_c A)` for
    `A = twoPopMatrix M rho` when `rho > 1`. -/
noncomputable def kappaTwoPopExact (pLam beta gamC M rho : ℝ) : ℝ :=
  pLam * beta / (gamC * M * (rho - 1))

/-- Verbatim printed scaling factor `kappa_printed = p_lambda * beta / lambda_max(+gamma_c A)`
    (missing minus sign inside `lambda_max`) evaluated on `A = twoPopMatrix M rho`. -/
noncomputable def kappaTwoPopPrinted (pLam beta gamC M rho : ℝ) : ℝ :=
  pLam * beta / (gamC * M * (rho + 1))

/-! ## Section 3: Linearized disinhibition & Neumann expansion (Eqs. `(9)-(10)`) -/

/-- Linearized Jacobian `J = -gamma_c G - beta * 1` of Eq. `(6)` around the baseline FP. -/
def rateJacobian {n : ℕ} (beta gamC : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(gamC • G) - beta • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Exact first-order Neumann expansion `(gamma_c / beta) (1 - (gamma_c / beta) G) I` of Eq. `(9)`. -/
noncomputable def neumannOrder1Exact {n : ℕ} (beta gamC : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (Iext : Fin n → ℝ) : Fin n → ℝ :=
  ((gamC / beta) • ((1 : Matrix (Fin n) (Fin n) ℝ) - (gamC / beta) • G)).mulVec Iext

/-- Verbatim printed weak-coupling expansion `(gamma_c / beta) (1 - (gamma_c / (2 beta)) (G + G^T)) I`
    leading to Eq. `(10)`. -/
noncomputable def neumannOrder1PrintedEq10 {n : ℕ} (beta gamC : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (Iext : Fin n → ℝ) : Fin n → ℝ :=
  ((gamC / beta) •
    ((1 : Matrix (Fin n) (Fin n) ℝ) - (gamC / (2 * beta)) • (G + G.transpose))).mulVec Iext

/-- `2 x 2` feedforward inhibitory matrix `1 -> 2` (`g_21 = g, g_12 = 0`). -/
def ffMatrix2 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; g, 0]

/-- `2 x 2` reverse inhibitory matrix `2 -> 1` (`g_12 = g, g_21 = 0`). -/
def revMatrix2 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, g; 0, 0]

/-! ## Section 4: Population-averaged mean-field nonlinearity `Phi[u]` (Section S5, Footnote `[21]`) -/

/-- Footnote `[21]` population-averaged response `Y(I) = -(1 / (b - a)) (b I - I^2 / 2 - b^2 / 2)`
    for `C_i ~ Uniform[a, b]`. -/
noncomputable def footnote21Y (a b I : ℝ) : ℝ :=
  -(1 / (b - a)) * (b * I - I ^ 2 / 2 - b ^ 2 / 2)

/-- Upper mean-field silence threshold `a = -beta s_min / gamma_c`. -/
noncomputable def mfThreshA (beta gamC sMin : ℝ) : ℝ := -(beta * sMin / gamC)

/-- Lower mean-field silence threshold `b = -beta s_max / gamma_c` (`b < a < 0` for `0 < s_min < s_max`). -/
noncomputable def mfThreshB (beta gamC sMax : ℝ) : ℝ := -(beta * sMax / gamC)

/-- Mean baseline synaptic activation `s_bar = (s_min + s_max) / 2`. -/
noncomputable def mfMeanS (sMin sMax : ℝ) : ℝ := (sMin + sMax) / 2

/-- Exact piecewise-quadratic `C^1` mean-field nonlinearity `Phi_exact(u)` derived from
    uniform baseline `[s_min, s_max]`. -/
noncomputable def phiExact (beta gamC sMin sMax u : ℝ) : ℝ :=
  let a := mfThreshA beta gamC sMin
  let b := mfThreshB beta gamC sMax
  let sBar := mfMeanS sMin sMax
  if a ≤ u then gamC * u
  else if b ≤ u then (gamC / (a - b)) * ((u - b) ^ 2 / 2) - beta * sBar
  else -(beta * sBar)

/-- Exact continuous derivative `Phi'_exact(u)` of `phiExact`. -/
noncomputable def phiExactDeriv (beta gamC sMin sMax u : ℝ) : ℝ :=
  let a := mfThreshA beta gamC sMin
  let b := mfThreshB beta gamC sMax
  if a ≤ u then gamC
  else if b ≤ u then gamC * (u - b) / (a - b)
  else 0

/-- Verbatim printed quadratic branch `Phi_printed(u) = (gamma_c / (b - a)) (b u + (u^2 + b^2)/2) - beta s_bar`
    from Section S5 (carrying the `+` sign error vs Footnote `[21]`). -/
noncomputable def phiPrintedBranch (beta gamC sMin sMax u : ℝ) : ℝ :=
  let a := mfThreshA beta gamC sMin
  let b := mfThreshB beta gamC sMax
  let sBar := mfMeanS sMin sMax
  (gamC / (b - a)) * (b * u + (u ^ 2 + b ^ 2) / 2) - beta * sBar

/-! ## Section 5: 2D Mean-field bifurcation, gain, and exact dynamic range (Eq. `(11)`, Section S6) -/

/-- Parameters of the 2D mean-field inhibitory network (Eq. `(11)`). -/
structure MFParams where
  beta : ℝ
  gamC : ℝ
  kappa : ℝ
  P : ℝ
  rho : ℝ
  Np : ℝ
  Nm : ℝ

/-- Effective intra-population linearized coupling `A_+ = gamma_c kappa P (N_+ - 1)`. -/
def mfAp (p : MFParams) : ℝ := p.gamC * p.kappa * p.P * (p.Np - 1)

/-- Effective intra-population linearized coupling `A_- = gamma_c kappa P (N_- - 1)`. -/
def mfAm (p : MFParams) : ℝ := p.gamC * p.kappa * p.P * (p.Nm - 1)

/-- Effective feedforward inter-population coupling `B_+ = gamma_c kappa P rho N_+`. -/
def mfBp (p : MFParams) : ℝ := p.gamC * p.kappa * p.P * p.rho * p.Np

/-- Effective feedback inter-population coupling `B_- = gamma_c kappa P rho N_-`. -/
def mfBm (p : MFParams) : ℝ := p.gamC * p.kappa * p.P * p.rho * p.Nm

/-- `2 x 2` mean-field Jacobian `J_MF` of Eq. `(11)` at the baseline fixed point `(0, 0)`. -/
def mfJacobian (p : MFParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.beta + mfAp p), -(mfBm p); -(mfBp p), -(p.beta + mfAm p)]

/-- Trace of `J_MF`: `-(2 beta + A_+ + A_-)`. -/
def mfTrace (p : MFParams) : ℝ := -(2 * p.beta + mfAp p + mfAm p)

/-- Determinant of `J_MF`: `(beta + A_+)(beta + A_-) - B_+ B_-`. -/
def mfDet (p : MFParams) : ℝ := (p.beta + mfAp p) * (p.beta + mfAm p) - mfBp p * mfBm p

/-- Characteristic discriminant `(A_+ - A_-)^2 + 4 B_+ B_-` of `J_MF`. -/
def mfDisc (p : MFParams) : ℝ := (mfAp p - mfAm p) ^ 2 + 4 * mfBp p * mfBm p

/-- Leading (disinhibitory) eigenvalue `lambda_1` of `J_MF`. -/
noncomputable def mfEig1 (p : MFParams) : ℝ :=
  (mfTrace p + Real.sqrt (mfDisc p)) / 2

/-- Subleading (synchronous) eigenvalue `lambda_2` of `J_MF`. -/
noncomputable def mfEig2 (p : MFParams) : ℝ :=
  (mfTrace p - Real.sqrt (mfDisc p)) / 2

/-- Unique positive critical coupling `kappa_c` when `rho^2 N_+ N_- > (N_+ - 1)(N_- - 1)`. -/
noncomputable def mfKappaCrit (beta gamC P rho Np Nm : ℝ) : ℝ :=
  2 * beta / (gamC * P * (Real.sqrt ((Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm) - (Np + Nm - 2)))

/-- Exact asymptotic linear gain `d(sigma^{-*})/dI = -gamma_c^2 kappa P rho N_+ / (lambda_1 lambda_2)`. -/
noncomputable def mfGainMinusExact (p : MFParams) : ℝ :=
  -(p.gamC * mfBp p) / (mfEig1 p * mfEig2 p)

/-- Verbatim printed Section S6 gain `+gamma_c^2 kappa P rho N_+ / (lambda_1 lambda_2)` (missing `-`). -/
noncomputable def mfGainMinusPrinted (p : MFParams) : ℝ :=
  (p.gamC * mfBp p) / (mfEig1 p * mfEig2 p)

/-- Exact purely feedforward linear gain `-gamma_c^2 kappa P rho N_+ / beta^2`. -/
noncomputable def mfGainFFExact (p : MFParams) : ℝ :=
  -(p.gamC * mfBp p) / (p.beta ^ 2)

/-- Verbatim printed purely feedforward gain `+gamma_c^2 kappa P rho N_+ / beta^2` (missing `-`). -/
noncomputable def mfGainFFPrinted (p : MFParams) : ℝ :=
  (p.gamC * mfBp p) / (p.beta ^ 2)

/-- Full 2D nonlinear mean-field ODE RHS `(d sigma^+ / dt, d sigma^- / dt)` of Eq. `(11)`
    with exact nonlinearity `phiExact`. -/
noncomputable def mfRHS (p : MFParams) (sMin sMax I sigP sigM : ℝ) : ℝ × ℝ :=
  let uP := -p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * sigM) + I
  let uM := -p.kappa * p.P * (p.rho * p.Np * sigP + (p.Nm - 1) * sigM)
  (-p.beta * sigP + phiExact p.beta p.gamC sMin sMax uP,
   -p.beta * sigM + phiExact p.beta p.gamC sMin sMax uM)

/-- Exact closed-form dynamic-range input ratio `I_max / I_min` for heterogeneous baseline
    ratio `r_F = s_max / s_min > 1` and response fractions `f_min <= 2 / (r_F + 1) < f_max <= 1`. -/
noncomputable def mfDRRatio (p : MFParams) (rF fMin fMax : ℝ) : ℝ :=
  fMax / fMin +
    (p.beta * (p.beta + mfAp p) / mfDet p) *
      ((Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2 / fMin)

/-- Dynamic range `Delta = 10 log_10(I_max / I_min)` in decibels (Section S6). -/
noncomputable def dynamicRangeDB (ratio : ℝ) : ℝ :=
  10 * (Real.log ratio / Real.log 10)

/-! ## The 5 Formal Statements -/

/-- Statement 1: Conductance-based synapse periodic steady state (Eq. `(2)` to Eq. `(5)`),
    adiabatic rate-model reduction (Eqs. `(4)-(6)`), and verbatim audits of Erratum #1
    (double-negative inhibitory synaptic current in Eqs. `(1)` & `(3)`) and Erratum #2
    (missing `1 / m` factor in `theta_i = I_{i,DC} + C` vs `I_{i,DC} + C / m`). -/
def StatementConductanceSynapseReductionAndErrata : Prop :=
  (∀ alpha beta tr F : ℝ, 0 < alpha → 0 < beta → 0 < tr → 0 < F → tr < 1 / F →
    let T := 1 / F
    let sMin := synapsePeriodicMin alpha beta tr F
    let sMax := synapsePeriodicMax alpha beta tr F
    let sEq := synapseSteadyExact alpha beta tr F
    0 < sMin ∧ sMin < sEq ∧ sEq < sMax ∧
    synapseRiseSol alpha beta sMin tr = sMax ∧
    synapseDecaySol beta tr sMax T = sMin ∧
    (1 / T) * ((∫ t in (0 : ℝ)..tr, synapseRiseSol alpha beta sMin t) +
      (∫ t in tr..T, synapseDecaySol beta tr sMax t)) = sEq ∧
    sMax - sMin =
      (alpha / beta) * ((Real.exp (beta * tr) - 1) * (Real.exp (beta * (T - tr)) - 1)) /
        (Real.exp (beta * T) - 1) ∧
    sMax - sMin < alpha * tr) ∧
  (∀ gTot V Vrev Idc Iext : ℝ, 0 < gTot → Vrev < V →
    -synapticCurrentExact gTot V Vrev < 0 ∧
    0 < -synapticCurrentPrintedEq3 gTot V Vrev ∧
    (-Idc - synapticCurrentPrintedEq3 gTot V Vrev - Iext) =
      -(-synapticCurrentExact gTot V Vrev + Idc + Iext)) ∧
  ((-63563 / 1000 : ℝ) - (-90) = 26437 / 1000 ∧
   -synapticCurrentExact 1 (-63563 / 1000) (-90) = -(26437 / 1000) ∧
   -synapticCurrentPrintedEq3 1 (-63563 / 1000) (-90) = 26437 / 1000) ∧
  (∀ alpha tr m C Isyn Idc Iext : ℝ, 0 < alpha → 0 < tr → 0 < m →
    alpha * tr * fiCurve m C (Isyn + Idc + Iext) =
      gammaC alpha m tr * relu (Isyn + thetaExact Idc C m + Iext) ∧
    (0 < m * (Isyn + Idc + Iext) + C → 0 < Isyn + thetaPrinted Idc C + Iext →
      gammaC alpha m tr * relu (Isyn + thetaPrinted Idc C + Iext) -
        alpha * tr * fiCurve m C (Isyn + Idc + Iext) = alpha * tr * (m - 1) * C ∧
      (gammaC alpha m tr * relu (Isyn + thetaPrinted Idc C + Iext) =
        alpha * tr * fiCurve m C (Isyn + Idc + Iext) ↔ C = 0 ∨ m = 1))) ∧
  (1 * 1 * fiCurve 20 (-10) (0 + 2 + 0) = 30 ∧
   gammaC 1 20 1 * relu (0 + thetaExact 2 (-10) 20 + 0) = 30 ∧
   gammaC 1 20 1 * relu (0 + thetaPrinted 2 (-10) + 0) = 0)

/-- Statement 2: Globally stable rate dynamics, Eq. `(8)` baseline bias exactness,
    Footnote `[20]` eigenvalue shift, and verbatim audits of Erratum #3 (missing minus sign
    in `kappa = p_lambda beta / lambda_max(gamma_c G_tilde)`) and Erratum #4 (inverted ratio
    `s*_printed = beta F / (alpha t_r)` vs exact `alpha t_r F / beta`). -/
def StatementStabilityScalingBaselineAndErrata : Prop :=
  (∀ (n : ℕ) (beta gamC : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (sStar : Fin n → ℝ),
    0 < beta → 0 < gamC → (∀ i, 0 < sStar i) →
    (∀ i, 0 < -(G.mulVec sStar i) + baselineBiasEq8 beta gamC G sStar i) ∧
    (∀ i, rateModelRHS beta gamC G (baselineBiasEq8 beta gamC G sStar) 0 sStar i = 0) ∧
    (∀ (Iext sigma : Fin n → ℝ),
      (∀ i, 0 ≤ -(G.mulVec sigma i) + Iext i + (beta / gamC) * sStar i) →
      ∀ i, rateModelRHS beta gamC G (baselineBiasEq8 beta gamC G sStar) Iext
        (fun j => sStar j + sigma j) i =
        (rateJacobian beta gamC G).mulVec sigma i + gamC * Iext i)) ∧
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (mu beta : ℝ),
    A.mulVec v = mu • v ↔
      (A - beta • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v = (mu - beta) • v) ∧
  (∀ beta gamC M rho pLam : ℝ, 0 < beta → 0 < gamC → 0 < M → 0 < rho → 0 ≤ pLam →
    let A := twoPopMatrix M rho
    A.mulVec ![1, 1] = (M * (1 + rho)) • ![1, 1] ∧
    A.mulVec ![1, -1] = (M * (1 - rho)) • ![1, -1] ∧
    (1 < rho →
      let kEx := kappaTwoPopExact pLam beta gamC M rho
      let kPr := kappaTwoPopPrinted pLam beta gamC M rho
      (rateJacobian beta gamC (kEx • A)).mulVec ![1, -1] = (-(beta * (1 - pLam))) • ![1, -1] ∧
      (-(beta * (1 - pLam)) < 0 ↔ pLam < 1) ∧
      (rateJacobian beta gamC (kPr • A)).mulVec ![1, -1] =
        (beta * (pLam * (rho - 1) / (rho + 1) - 1)) • ![1, -1] ∧
      (beta * (1 * (rho - 1) / (rho + 1) - 1) = -(2 * beta / (rho + 1)) ∧
        -(2 * beta / (rho + 1)) < 0) ∧
      (beta * (pLam * (rho - 1) / (rho + 1) - 1) = 0 ↔ pLam = (rho + 1) / (rho - 1)) ∧
      1 < (rho + 1) / (rho - 1)) ∧
    (rho ≤ 1 → ∀ k : ℝ, 0 ≤ k → -(k * gamC * M * (1 - rho)) - beta < 0)) ∧
  (∀ alpha beta tr F : ℝ, 0 < alpha → 0 < beta → 0 < tr → 0 < F →
    -beta * synapseSteadyExact alpha beta tr F + alpha * tr * F = 0 ∧
    synapseSteadyPrinted alpha beta tr F / synapseSteadyExact alpha beta tr F =
      (beta / (alpha * tr)) ^ 2 ∧
    -beta * synapseSteadyPrinted alpha beta tr F + alpha * tr * F =
      (((alpha * tr) ^ 2 - beta ^ 2) * F) / (alpha * tr) ∧
    (synapseSteadyPrinted alpha beta tr F = synapseSteadyExact alpha beta tr F ↔
      beta = alpha * tr)) ∧
  (synapseSteadyExact 1 (1 / 100) 1 (15 / 1000) = 3 / 2 ∧
   synapseSteadyExact 1 (1 / 100) 1 (40 / 1000) = 4 ∧
   synapseSteadyPrinted 1 (1 / 100) 1 (15 / 1000) = 3 / 20000 ∧
   synapseSteadyPrinted 1 (1 / 100) 1 (40 / 1000) = 1 / 2500)

/-- Statement 3: Exact linearized disinhibitory equilibrium (Eq. `(9)`), eigendecomposition,
    first-order Neumann series truncation, and verbatim audit of Erratum #5 (spurious
    symmetrization `(G + G^T) / 2` in Eq. `(10)` refuted on exact nilpotent `2 x 2` feedforward
    and reverse feedback-only networks). -/
def StatementLinearizedDisinhibitionAndEq10Erratum : Prop :=
  (∀ (n : ℕ) (beta gamC : ℝ) (G M : Matrix (Fin n) (Fin n) ℝ) (Iext : Fin n → ℝ),
    beta ≠ 0 → (1 + (gamC / beta) • G) * M = 1 →
    rateJacobian beta gamC G = (-beta) • (1 + (gamC / beta) • G) ∧
    (rateJacobian beta gamC G).mulVec (((gamC / beta) • M).mulVec Iext) + gamC • Iext = 0) ∧
  (∀ (n : ℕ) (beta gamC : ℝ) (G Q Qinv L Linv : Matrix (Fin n) (Fin n) ℝ) (Iext : Fin n → ℝ),
    rateJacobian beta gamC G = Q * L * Qinv → Qinv * Q = 1 → Q * Qinv = 1 → L * Linv = 1 →
    (rateJacobian beta gamC G).mulVec ((-gamC) • (Q * Linv * Qinv).mulVec Iext) + gamC • Iext = 0) ∧
  (∀ (n : ℕ) (eps : ℝ) (G : Matrix (Fin n) (Fin n) ℝ),
    (1 + eps • G) * (1 - eps • G) = 1 - (eps ^ 2) • (G * G) ∧
    (1 + eps • G) * (1 - (eps / 2) • (G + G.transpose)) =
      1 + (eps / 2) • (G - G.transpose) - (eps ^ 2 / 2) • (G * (G + G.transpose)) ∧
    (1 - (eps / 2) • (G + G.transpose)) - (1 - eps • G) = (eps / 2) • (G - G.transpose) ∧
    (eps ≠ 0 → ((1 - (eps / 2) • (G + G.transpose)) = 1 - eps • G ↔ G.IsSymm))) ∧
  (∀ beta gamC g I : ℝ, 0 < beta → 0 < gamC → 0 < g → 0 < I →
    let Ivec : Fin 2 → ℝ := ![I, 0]
    let Gff := ffMatrix2 g
    let Grev := revMatrix2 g
    Gff * Gff = 0 ∧
    (rateJacobian beta gamC Gff).mulVec (neumannOrder1Exact beta gamC Gff Ivec) + gamC • Ivec = 0 ∧
    neumannOrder1Exact beta gamC Gff Ivec 0 = I * (gamC / beta) ∧
    neumannOrder1Exact beta gamC Gff Ivec 1 = -(I * (gamC ^ 2 / beta ^ 2) * g) ∧
    neumannOrder1PrintedEq10 beta gamC Gff Ivec 1 = -(I * (gamC ^ 2 / (2 * beta ^ 2)) * g) ∧
    neumannOrder1PrintedEq10 beta gamC Gff Ivec 1 =
      (1 / 2 : ℝ) * neumannOrder1Exact beta gamC Gff Ivec 1 ∧
    neumannOrder1PrintedEq10 beta gamC Gff Ivec 1 ≠ neumannOrder1Exact beta gamC Gff Ivec 1 ∧
    Grev * Grev = 0 ∧
    (rateJacobian beta gamC Grev).mulVec (neumannOrder1Exact beta gamC Grev Ivec) + gamC • Ivec = 0 ∧
    neumannOrder1Exact beta gamC Grev Ivec 1 = 0 ∧
    neumannOrder1PrintedEq10 beta gamC Grev Ivec 1 = -(I * (gamC ^ 2 / (2 * beta ^ 2)) * g) ∧
    neumannOrder1PrintedEq10 beta gamC Grev Ivec 1 < 0)

/-- Statement 4: Exact integral derivation of Footnote `[21]` and the mean-field nonlinearity
    `Phi_exact(u)` (Section S5), global `C^1` smoothness, monotonicity, nonnegativity floor,
    quadratic excess identity `Phi_exact(u) - gamma_c u = gamma_c / (2 (a - b)) * (a - u)^2`,
    and verbatim audit of Erratum #6 (`+ (u^2 + b^2)/2` sign flip in printed `Phi[u]`). -/
def StatementMeanFieldNonlinearityAndPhiErratum : Prop :=
  (∀ a0 b0 I : ℝ, a0 < b0 →
    (1 / (b0 - a0)) * (∫ c in I..b0, (c - I)) = footnote21Y a0 b0 I ∧
    footnote21Y a0 b0 I = (b0 - I) ^ 2 / (2 * (b0 - a0)) ∧
    HasDerivAt (fun x => footnote21Y a0 b0 x) (-(b0 - I) / (b0 - a0)) I ∧
    footnote21Y a0 b0 b0 = 0 ∧
    footnote21Y a0 b0 a0 = (b0 - a0) / 2) ∧
  (∀ beta gamC sMin sMax : ℝ, 0 < beta → 0 < gamC → 0 < sMin → sMin < sMax →
    let a := mfThreshA beta gamC sMin
    let b := mfThreshB beta gamC sMax
    let sBar := mfMeanS sMin sMax
    b < a ∧ a < 0 ∧ beta * sBar = -(gamC * (a + b) / 2) ∧
    (∀ u : ℝ, b ≤ u → u ≤ a →
      (gamC / (a - b)) * (∫ c in (-u)..(-b), (u + c)) - beta * sBar =
        phiExact beta gamC sMin sMax u ∧
      phiExact beta gamC sMin sMax u =
        (gamC / (b - a)) * (b * u - (u ^ 2 + b ^ 2) / 2) - beta * sBar ∧
      phiExact beta gamC sMin sMax u - gamC * u = gamC / (2 * (a - b)) * (a - u) ^ 2) ∧
    phiExact beta gamC sMin sMax b = -(beta * sBar) ∧
    phiExact beta gamC sMin sMax a = gamC * a ∧
    phiExact beta gamC sMin sMax 0 = 0 ∧
    (∀ u : ℝ, HasDerivAt (phiExact beta gamC sMin sMax) (phiExactDeriv beta gamC sMin sMax u) u ∧
      0 ≤ phiExactDeriv beta gamC sMin sMax u ∧
      phiExactDeriv beta gamC sMin sMax u ≤ gamC ∧
      -(beta * sBar) ≤ phiExact beta gamC sMin sMax u) ∧
    Continuous (phiExactDeriv beta gamC sMin sMax) ∧
    Monotone (phiExact beta gamC sMin sMax)) ∧
  (∀ beta gamC sMin sMax : ℝ, 0 < beta → 0 < gamC → 0 < sMin → sMin < sMax →
    let a := mfThreshA beta gamC sMin
    let b := mfThreshB beta gamC sMax
    let sBar := mfMeanS sMin sMax
    (∀ u : ℝ, phiPrintedBranch beta gamC sMin sMax u =
      -(gamC / (a - b)) * ((u + b) ^ 2 / 2) - beta * sBar) ∧
    (∀ u : ℝ, b ≤ u → u ≤ a →
      phiExact beta gamC sMin sMax u - phiPrintedBranch beta gamC sMin sMax u =
        gamC * (u ^ 2 + b ^ 2) / (a - b) ∧
      phiPrintedBranch beta gamC sMin sMax u < -(beta * sBar)) ∧
    phiPrintedBranch beta gamC sMin sMax b - (-(beta * sBar)) =
      -(2 * gamC * b ^ 2 / (a - b)) ∧
    phiPrintedBranch beta gamC sMin sMax b < -(beta * sBar) ∧
    phiPrintedBranch beta gamC sMin sMax a - gamC * a =
      -(gamC * (a ^ 2 + b ^ 2) / (a - b)) ∧
    phiPrintedBranch beta gamC sMin sMax a < gamC * a) ∧
  (phiExact 1 1 1 2 (-2) = -(3 / 2 : ℝ) ∧
   phiPrintedBranch 1 1 1 2 (-2) = -(19 / 2 : ℝ) ∧
   phiExact 1 1 1 2 (-1) = -1 ∧
   phiPrintedBranch 1 1 1 2 (-1) = -6)

/-- Statement 5: Two-population mean-field spectral bifurcation (Eq. `(11)`), exact coupling-ratio
    threshold `rho_c`, verbatim audit of Erratum #7 (missing minus sign in Section S6 gain),
    total-activity decrease approaching criticality, exact closed-form analytical dynamic range
    proving unbounded DR divergence as `p_lambda -> 1^-`, baseline-heterogeneity necessity,
    weak-coupling dip for `N_- > 1`, and exact supercritical (`p_lambda > 1`) symmetry-breaking
    equilibria jumping strictly past the linear zone. -/
def StatementMeanFieldBifurcationGainErratumAndDynamicRange : Prop :=
  (∀ p : MFParams, 0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
      1 ≤ p.Np → 1 ≤ p.Nm →
    mfTrace p < 0 ∧ 0 < mfDisc p ∧
    mfEig1 p + mfEig2 p = mfTrace p ∧
    mfEig1 p * mfEig2 p = mfDet p ∧
    mfEig2 p < -p.beta ∧ mfEig2 p < mfEig1 p ∧
    (mfEig1 p < 0 ↔ 0 < mfDet p) ∧
    (mfEig1 p = 0 ↔ mfDet p = 0) ∧
    (0 < mfEig1 p ↔ mfDet p < 0) ∧
    (let v1 : Fin 2 → ℝ := ![mfBm p, -(p.beta + mfAp p + mfEig1 p)]
     (mfJacobian p).mulVec v1 = mfEig1 p • v1 ∧ 0 < v1 0 ∧ v1 1 < 0)) ∧
  (∀ beta gamC P rho Np Nm : ℝ, 0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ Np → 1 ≤ Nm →
    (rho ^ 2 * Np * Nm ≤ (Np - 1) * (Nm - 1) →
      ∀ kappa : ℝ, 0 < kappa →
        let p : MFParams := ⟨beta, gamC, kappa, P, rho, Np, Nm⟩
        0 < mfDet p ∧ mfEig1 p < 0) ∧
    ((Np - 1) * (Nm - 1) < rho ^ 2 * Np * Nm →
      let kc := mfKappaCrit beta gamC P rho Np Nm
      0 < kc ∧
      mfDet ⟨beta, gamC, kc, P, rho, Np, Nm⟩ = 0 ∧
      mfEig1 ⟨beta, gamC, kc, P, rho, Np, Nm⟩ = 0 ∧
      (∀ kappa : ℝ, 0 < kappa → kappa < kc →
        0 < mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ ∧
        mfEig1 ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ < 0) ∧
      (∀ kappa : ℝ, kc < kappa →
        mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ < 0 ∧
        0 < mfEig1 ⟨beta, gamC, kappa, P, rho, Np, Nm⟩))) ∧
  (∀ p : MFParams, 0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
      1 ≤ p.Np → 1 ≤ p.Nm → 0 < mfDet p →
    let gp := p.gamC * (p.beta + mfAm p) / (mfEig1 p * mfEig2 p)
    let gm := mfGainMinusExact p
    (mfJacobian p).mulVec ![gp, gm] + ![p.gamC, 0] = 0 ∧
    0 < gp ∧ gm < 0 ∧ mfGainMinusPrinted p = -gm ∧ 0 < mfGainMinusPrinted p ∧
    mfGainFFExact p < 0 ∧ mfGainFFPrinted p = -(mfGainFFExact p)) ∧
  (∀ beta gamC P rho M p1 p2 : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ M → M - 1 < rho * M →
      0 < p1 → p1 < p2 → p2 < 1 →
    let kc := mfKappaCrit beta gamC P rho M M
    let P1 : MFParams := ⟨beta, gamC, p1 * kc, P, rho, M, M⟩
    let P2 : MFParams := ⟨beta, gamC, p2 * kc, P, rho, M, M⟩
    mfEig1 P1 = -(beta * (1 - p1)) ∧
    gamC * (beta + mfAm P1) / mfDet P1 + mfGainMinusExact P1 = gamC / (-mfEig2 P1) ∧
    gamC * (beta + mfAm P1) / mfDet P1 - mfGainMinusExact P1 = gamC / (beta * (1 - p1)) ∧
    gamC / (-mfEig2 P2) < gamC / (-mfEig2 P1)) ∧
  (∀ p : MFParams, ∀ sMin sMax fMin fMax : ℝ,
      0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
      1 ≤ p.Np → 1 ≤ p.Nm → 0 < mfDet p →
      0 < sMin → sMin < sMax →
      let rF := sMax / sMin
      let sBar := mfMeanS sMin sMax
      0 < fMin → fMin ≤ 2 / (rF + 1) → 2 / (rF + 1) < fMax → fMax ≤ 1 →
      let Imin := mfDet p * (fMin * sBar) / (p.gamC * mfBp p)
      let Imax := (sBar / (p.gamC * mfBp p)) *
        (mfDet p * fMax +
          p.beta * (p.beta + mfAp p) *
            (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2)
      0 < Imin ∧ 0 < Imax ∧
      (∃ sigPmin : ℝ, 0 < sigPmin ∧ mfRHS p sMin sMax Imin sigPmin (-(fMin * sBar)) = (0, 0)) ∧
      (∃ sigPmax : ℝ, 0 < sigPmax ∧ mfRHS p sMin sMax Imax sigPmax (-(fMax * sBar)) = (0, 0)) ∧
      Imax / Imin = mfDRRatio p rF fMin fMax ∧
      fMax / fMin < mfDRRatio p rF fMin fMax) ∧
  (∀ beta gamC P rho Np Nm sMin sMax fMin fMax : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ Np → 1 ≤ Nm →
      (Np - 1) * (Nm - 1) < rho ^ 2 * Np * Nm →
      0 < sMin → sMin < sMax →
      0 < fMin → fMin ≤ 2 / (sMax / sMin + 1) → 2 / (sMax / sMin + 1) < fMax → fMax ≤ 1 →
      ∀ B : ℝ, ∃ p0 : ℝ, 0 < p0 ∧ p0 < 1 ∧
        ∀ pLam : ℝ, p0 < pLam → pLam < 1 →
          B < dynamicRangeDB
            (mfDRRatio ⟨beta, gamC, pLam * mfKappaCrit beta gamC P rho Np Nm, P, rho, Np, Nm⟩
              (sMax / sMin) fMin fMax)) ∧
  (∀ p : MFParams, ∀ s0 fMin fMax : ℝ,
      0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
      1 ≤ p.Np → 1 ≤ p.Nm → 0 < mfDet p →
      0 < s0 → 0 < fMin → fMin < fMax → fMax < 1 →
      let Imin := mfDet p * (fMin * s0) / (p.gamC * mfBp p)
      let Imax := mfDet p * (fMax * s0) / (p.gamC * mfBp p)
      (∃ sigPmin : ℝ, 0 < sigPmin ∧ mfRHS p s0 s0 Imin sigPmin (-(fMin * s0)) = (0, 0)) ∧
      (∃ sigPmax : ℝ, 0 < sigPmax ∧ mfRHS p s0 s0 Imax sigPmax (-(fMax * s0)) = (0, 0)) ∧
      Imax / Imin = fMax / fMin) ∧
  (∀ beta gamC P rho Np Nm : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ Np → 1 < Nm →
    ∃ k0 : ℝ, 0 < k0 ∧ ∀ kappa : ℝ, 0 < kappa → kappa < k0 →
      let p : MFParams := ⟨beta, gamC, kappa, P, rho, Np, Nm⟩
      0 < mfDet p ∧ p.beta * (p.beta + mfAp p) / mfDet p < 1) ∧
  (∀ beta gamC P rho M sMin sMax pLam : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ M → M - 1 < rho * M →
      0 < sMin → sMin < sMax → 1 < pLam →
    let kc := mfKappaCrit beta gamC P rho M M
    let p : MFParams := ⟨beta, gamC, pLam * kc, P, rho, M, M⟩
    let a := mfThreshA beta gamC sMin
    0 < mfEig1 p ∧
    (∀ sigP sigM : ℝ,
      a ≤ -p.kappa * P * ((M - 1) * sigP + rho * M * sigM) →
      a ≤ -p.kappa * P * (rho * M * sigP + (M - 1) * sigM) →
      mfRHS p sMin sMax 0 sigP sigM = (0, 0) →
      sigP = 0 ∧ sigM = 0) ∧
    (∃ sigP sigM : ℝ,
      0 < sigP ∧ sigM < -sMin ∧
      mfRHS p sMin sMax 0 sigP sigM = (0, 0) ∧
      mfRHS p sMin sMax 0 sigM sigP = (0, 0)))

theorem nonvacuous :
    ∃ (alpha beta tr Fmin Fmax : ℝ),
      0 < alpha ∧ 0 < beta ∧ 0 < tr ∧ 0 < Fmin ∧ Fmin < Fmax ∧
      synapseSteadyExact alpha beta tr Fmin = 3 / 2 ∧
      synapseSteadyExact alpha beta tr Fmax = 4 ∧
      synapseSteadyPrinted alpha beta tr Fmin = 3 / 20000 ∧
      phiExact 1 1 1 2 (-2) = -(3 / 2 : ℝ) ∧
      phiPrintedBranch 1 1 1 2 (-2) = -(19 / 2 : ℝ) ∧
      (5 - 1 : ℝ) * (15 - 1) < (2 : ℝ) ^ 2 * 5 * 15 ∧
      (1 / 20 : ℝ) ≤ 2 / ((4 / (3 / 2 : ℝ)) + 1) ∧
      2 / ((4 / (3 / 2 : ℝ)) + 1) < (19 / 20 : ℝ) := by
  refine ⟨1, 1 / 100, 1, 15 / 1000, 40 / 1000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · unfold synapseSteadyExact; norm_num
  · unfold synapseSteadyExact; norm_num
  · unfold synapseSteadyPrinted; norm_num
  · unfold phiExact mfThreshA mfThreshB mfMeanS; norm_num
  · unfold phiPrintedBranch mfThreshA mfThreshB mfMeanS; norm_num

end BioProblems.MultiscaleInhibitoryBifurcation
