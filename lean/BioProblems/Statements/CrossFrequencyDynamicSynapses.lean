import Mathlib

/-!
# Bifurcation Analysis on Phase-Amplitude Cross-Frequency Coupling in Neural Networks with Dynamic Synapses

Formal specification for Takumi Sase, Yuichi Katori, Motomasa Komuro, and Kazuyuki Aihara (2017),
*Frontiers in Computational Neuroscience* 11:18 (DOI:10.3389/fncom.2017.00018, PMC5371682, PMID:28424606).

Encodes:
1. Macroscopic dynamic mean-field neural network with Tsodyks-Markram short-term synaptic
   plasticity `(m, A, X, U)` and logistic firing probability `g_beta(h) = (1 + tanh(beta h)) / 2`
   (Eqs. `(1)-(5)`, `(17)-(20)`, `(23)-(37)`): forward invariance of the compact biological
   hyperrectangle (with sharpness at `tau_R, tau_F < 1`), exact fixed-point elimination to the
   rational synaptic efficacy curve `A_bar(m)`, universal strict monotonicity `dA_bar/dm > 0`
   independent of `tau_R / tau_F`, and existence and uniqueness of the fixed point in every pure
   inhibitory subnetwork (`J_0 <= 0`).
2. Exact 4D single-subnetwork and 8D coupled E-I Jacobian spectral structure (Eqs. `(38)-(56)`):
   exact factorization of `det(lam I_4 - K_4)` via the dynamic-synapse feedback polynomial
   `P(lam)`, exact fold-determinant identity `det(I_4 - K_4) = Lambda (1 - g_beta' J_0 A_bar'(m))`
   ruling out saddle-node bifurcations for `J_0 <= 0`, exact `det(K_4)`, and the exact 8D
   coupled E-I identity `det(lam I_8 - K) = det(lam I_4 - K^{EE}) det(lam I_4 - K^{II}) -
   g'_E g'_I J_0^{EI} J_0^{IE} P_E(lam) P_I(lam)` establishing unidirectional spectral decoupling
   and negative-feedback fold stabilization.
3. Static-synapse dichotomy and fast inhibitory OSI band (Section 3, Figs. 3, 5, 6, 12):
   exact 2D static-synapse `(m, A)` Jacobian showing that pure excitatory networks (`J_0 > 0`)
   have strictly real eigenvalues (`Delta > 0`) and cannot undergo Neimark-Sacker bifurcation
   without dynamic synapses, whereas pure inhibitory networks (`J_0 < 0`) already undergo
   Neimark-Sacker bifurcation at `-g' J_0 = 1` with universal fast oscillation period
   `4 <= T(tau_a) < 6` strictly increasing in `tau_a >= 1`.
4. Verbatim audit of published mean-field derivation errata (Section 2.3):
   (i) Eq. `(11)` factorization `E[s x u] = E[s] E[x] E[u]` fails strictly even in the exact
   `N -> infty` i.i.d. Bernoulli limit with `N`-independent covariance
   `Cov(x_1, u_1) = -U_se x_0 u_0 (1 - u_0) m (1 - m) < 0` (while Eq. `(12)` holds identically);
   (ii) Eq. `(21)` uniform weight `J_0 / N` summed over `j != i` in Eq. `(13)` produces a
   finite-size deficit `-J_0 A_0 / N` relative to Eq. `(27)` (fixed by `J_0 / (N - 1)`); and
   (iii) Eq. `(6)` nonlinear expectation `E[g_beta(h)] = g_beta(E[h])` has a strictly nonzero
   Jensen gap of sign `-sgn(h_0)` under symmetric input fluctuations `h_0 +- delta`.
5. Complete quartic Routh-Hurwitz and quartic Schur-Cohn stability theorems, slice distance
   geometry (Eq. `(57)`), and verbatim audit of the published inhibitory external-input erratum
   (`I^I = 1` in Fig. 6 caption and Section 3 / Fig. 7 text vs. true `I^I = 16` in Fig. 9 caption):
   proves that at `I^I = 1` the unique inhibitory fixed point satisfies `m_bar in (3/200, 1/40)`,
   `A_bar < 3/10 < 17/10` (missing slice `A_0^I = 1.7` by `> 1.4`), and EVERY complex eigenvalue
   of `K^{II}` satisfies `‖lam‖ < 1` (linearly stable, no OSI oscillation), whereas at `I^I = 16`
   the unique fixed point satisfies `m_bar in (2/5, 1/2)`, `A_bar in (3/2, 17/10)`, and
   `det(K^{II}) > 1` (strictly linearly unstable, enabling fast OSI and E-I CFC).
-/

namespace BioProblems.CrossFrequencyDynamicSynapses

/-- Logistic/tanh firing probability `g_beta(h) = (1 + tanh(beta h)) / 2` (Eq. `(2)`). -/
noncomputable def firingProb (beta h : ℝ) : ℝ :=
  (1 + Real.tanh (beta * h)) / 2

/-- Derivative `g_beta'(h) = (beta / 2) (1 - tanh^2(beta h))` (Eq. `(46)`). -/
noncomputable def firingProbDeriv (beta h : ℝ) : ℝ :=
  (beta / 2) * (1 - (Real.tanh (beta * h)) ^ 2)

/-- Parameters of a single (excitatory or inhibitory) neural subnetwork with
    Tsodyks-Markram dynamic synapses (Sections 2.2-2.3). -/
structure SubnetworkParams where
  Jself : ℝ
  Iext : ℝ
  beta : ℝ
  tauA : ℝ
  tauR : ℝ
  tauF : ℝ
  use : ℝ

/-- Macroscopic state `(m_0, A_0, X_0, U_0)` of a single neural subnetwork (Eqs. `(23)-(30)`). -/
structure SubnetworkState where
  m : ℝ
  A : ℝ
  X : ℝ
  U : ℝ

/-- Positively invariant biological box `[0, 1] x [0, tau_a / U_se] x [0, 1] x [U_se, 1]`. -/
def SubnetworkState.inBox (p : SubnetworkParams) (s : SubnetworkState) : Prop :=
  0 ≤ s.m ∧ s.m ≤ 1 ∧
  0 ≤ s.A ∧ s.A ≤ p.tauA / p.use ∧
  0 ≤ s.X ∧ s.X ≤ 1 ∧
  p.use ≤ s.U ∧ s.U ≤ 1

/-- One discrete time step of a single subnetwork receiving cross-subnetwork activity
    `Aother` through coupling `Jcross` (Eqs. `(23)-(30)`). -/
noncomputable def subnetworkStep (p : SubnetworkParams) (Jcross Aother : ℝ)
    (s : SubnetworkState) : SubnetworkState :=
  { m := firingProb p.beta (p.Jself * s.A + Jcross * Aother + p.Iext),
    A := s.A - s.A / p.tauA + s.m * s.X * s.U / p.use,
    X := s.X + (1 - s.X) / p.tauR - s.m * s.X * s.U,
    U := s.U + (p.use - s.U) / p.tauF + p.use * (1 - s.U) * s.m }

/-- Parameters of the full 8-dimensional coupled E-I macroscopic mean-field network. -/
structure CoupledEIParams where
  E : SubnetworkParams
  I : SubnetworkParams
  JEI : ℝ
  JIE : ℝ

/-- Macroscopic 8-dimensional state `Omega(t)` of the coupled E-I network (Eq. `(31)`). -/
structure CoupledEIState where
  E : SubnetworkState
  I : SubnetworkState

/-- Biological invariant box `B_E x B_I` for the 8-dimensional coupled E-I network. -/
def CoupledEIState.inBox (p : CoupledEIParams) (s : CoupledEIState) : Prop :=
  s.E.inBox p.E ∧ s.I.inBox p.I

/-- One discrete time step of the 8-dimensional coupled E-I macroscopic map (Eqs. `(23)-(31)`). -/
noncomputable def coupledEIStep (p : CoupledEIParams) (s : CoupledEIState) : CoupledEIState :=
  { E := subnetworkStep p.E p.JEI s.I.A s.E,
    I := subnetworkStep p.I p.JIE s.E.A s.I }

/-- Equilibrium calcium utilization `U_bar(m)` (Eqs. `(19)`, `(37)`). -/
noncomputable def eqU (tauF use m : ℝ) : ℝ :=
  use * (1 + tauF * m) / (1 + tauF * use * m)

/-- Equilibrium neurotransmitter resource `X_bar(m)` (Eqs. `(18)`, `(36)`). -/
noncomputable def eqX (tauR tauF use m : ℝ) : ℝ :=
  1 / (1 + tauR * eqU tauF use m * m)

/-- Equilibrium synaptic activity `A_bar(m)` expressed via `U_bar` and `X_bar` (Eqs. `(17)`, `(35)`). -/
noncomputable def eqA (tauA tauR tauF use m : ℝ) : ℝ :=
  tauA * eqU tauF use m * m * eqX tauR tauF use m / use

/-- Reduced rational equilibrium synaptic activity curve in Eqs. `(20)` and `(34)`. -/
noncomputable def eqARational (tauA tauR tauF use m : ℝ) : ℝ :=
  tauA * m * (1 + tauF * m) /
    (1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2)

/-- Exact closed-form derivative `dA_bar / dm` of the equilibrium synaptic efficacy curve. -/
noncomputable def eqARationalDeriv (tauA tauR tauF use m : ℝ) : ℝ :=
  tauA * (1 + 2 * tauF * m + use * tauF ^ 2 * m ^ 2) /
    (1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2) ^ 2

/-- Isolated single-subnetwork 1D fixed-point map `f(m) = g_beta(J_0 A_bar(m) + I)`
    (Eqs. `(32)-(34)` with zero cross-subnetwork coupling). -/
noncomputable def fixedPointMap1D (p : SubnetworkParams) (m : ℝ) : ℝ :=
  firingProb p.beta (p.Jself * eqARational p.tauA p.tauR p.tauF p.use m + p.Iext)

/-- 4x4 single-subnetwork Jacobian matrix `K_4` (Eqs. `(43)-(56)` restricted to one subnetwork). -/
noncomputable def jac4 (Jself gp tauA tauR tauF use m X U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, gp * Jself, 0, 0;
     U * X / use, 1 - 1 / tauA, m * U / use, m * X / use;
     -(U * X), 0, 1 - 1 / tauR - m * U, -(m * X);
     use * (1 - U), 0, 0, 1 - 1 / tauF - use * m]

/-- Dynamic-synapse transfer feedback polynomial `P(lam)` appearing in `det(lam I_4 - K_4)`. -/
noncomputable def feedbackPoly (tauR tauF use m X U lam : ℝ) : ℝ :=
  (X / use) * (lam - (1 - 1 / tauR)) * (U * (lam - (1 - 1 / tauF)) + use * m)

/-- Closed-form 4D characteristic polynomial of `K_4`. -/
noncomputable def charPoly4 (Jself gp tauA tauR tauF use m X U lam : ℝ) : ℝ :=
  lam * (lam - (1 - 1 / tauA)) * (lam - (1 - 1 / tauR - m * U)) * (lam - (1 - 1 / tauF - use * m)) -
    gp * Jself * feedbackPoly tauR tauF use m X U lam

/-- Rank-1 cross-subnetwork coupling block `K^{xi eta}` in Eq. `(43)` with single nonzero entry
    `(K_{mA}^{xi eta}) = g'_{beta^xi} J_0^{xi eta}` (Eq. `(45)`). -/
def crossBlock4 (gp Jcross : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, gp * Jcross, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Full 8x8 coupled E-I Jacobian matrix `K` (Eqs. `(42)-(56)`) in block `Fin 4 ⊕ Fin 4` form. -/
noncomputable def jac8 (JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE
    taI tRI tFI useI mI XI UI : ℝ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks
    (jac4 JEE gpE taE tRE tFE useE mE XE UE)
    (crossBlock4 gpE JEI)
    (crossBlock4 gpI JIE)
    (jac4 JII gpI taI tRI tFI useI mI XI UI)

/-- 2x2 static-synapse `(m, A)` Jacobian obtained by fixing `X = 1, U = U_se` in Eqs. `(27)-(28)`. -/
noncomputable def jacStatic (Jself gp tauA : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, gp * Jself;
     1, 1 - 1 / tauA]

/-- Exact oscillation period `T(tau_a) = 2 pi / arccos((1 - 1/tau_a) / 2)` at the
    static-synapse inhibitory Neimark-Sacker bifurcation (`-g' J_0 = 1`). -/
noncomputable def staticOSIPeriod (tauA : ℝ) : ℝ :=
  2 * Real.pi / Real.arccos ((1 - 1 / tauA) / 2)

/-- Single-neuron stochastic neurotransmitter update Eq. `(4)` given binary spike `s0 in {0, 1}`. -/
noncomputable def stochXNext (tauR x0 u0 s0 : ℝ) : ℝ :=
  x0 + (1 - x0) / tauR - s0 * x0 * u0

/-- Single-neuron stochastic calcium update Eq. `(5)` given binary spike `s0 in {0, 1}`. -/
noncomputable def stochUNext (tauF use u0 s0 : ℝ) : ℝ :=
  u0 + (use - u0) / tauF + use * (1 - u0) * s0

/-- Exact expectation under a Bernoulli`(m)` binary spike variable `s in {0, 1}`. -/
def bernoulliExpect (m f0 f1 : ℝ) : ℝ :=
  (1 - m) * f0 + m * f1

/-- Recurrent uniform synaptic input in Eq. `(13)` under the printed Eq. `(21)` scaling `J_0 / N`. -/
noncomputable def recurrentInputPrinted (N : ℕ) (i : Fin N) (J0 A0 : ℝ) : ℝ :=
  ∑ _j ∈ Finset.univ.erase i, (J0 / (N : ℝ)) * A0

/-- Recurrent uniform synaptic input in Eq. `(13)` under the corrected scaling `J_0 / (N - 1)`. -/
noncomputable def recurrentInputCorrected (N : ℕ) (i : Fin N) (J0 A0 : ℝ) : ℝ :=
  ∑ _j ∈ Finset.univ.erase i, (J0 / ((N : ℝ) - 1)) * A0

/-- Real-coefficient quartic polynomial evaluated on `ℂ` (for Routh-Hurwitz criterion). -/
def quarticEval (a4 a3 a2 a1 a0 : ℝ) (w : ℂ) : ℂ :=
  (a4 : ℂ) * w ^ 4 + (a3 : ℂ) * w ^ 3 + (a2 : ℂ) * w ^ 2 + (a1 : ℂ) * w + (a0 : ℂ)

/-- Monic real-coefficient quartic polynomial evaluated on `ℂ` (for Schur-Cohn stability). -/
def monicQuarticEval (c3 c2 c1 c0 : ℝ) (z : ℂ) : ℂ :=
  z ^ 4 + (c3 : ℂ) * z ^ 3 + (c2 : ℂ) * z ^ 2 + (c1 : ℂ) * z + (c0 : ℂ)

/-- Routh-Hurwitz stability inequalities for a real quartic `a4 w^4 + ... + a0`. -/
def IsQuarticHurwitz (a4 a3 a2 a1 a0 : ℝ) : Prop :=
  0 < a4 ∧ 0 < a3 ∧ 0 < a2 ∧ 0 < a1 ∧ 0 < a0 ∧
  a4 * a1 < a3 * a2 ∧
  a4 * a1 ^ 2 + a3 ^ 2 * a0 < a3 * a2 * a1

/-- Schur-Cohn discrete-time stability criterion for `z^4 + c3 z^3 + c2 z^2 + c1 z + c0`
    via the Cayley/Mobius transform `z = (w + 1) / (w - 1)`. -/
def IsQuarticSchur (c3 c2 c1 c0 : ℝ) : Prop :=
  IsQuarticHurwitz
    (1 + c3 + c2 + c1 + c0)
    (4 + 2 * c3 - 2 * c1 - 4 * c0)
    (6 - 2 * c2 + 6 * c0)
    (4 - 2 * c3 + 2 * c1 - 4 * c0)
    (1 - c3 + c2 - c1 + c0)

/-- 4D single-subnetwork Jacobian evaluated at a fixed point `m` using the exact identity
    `g_beta'(h) = 2 beta m (1 - m)` and equilibrium `(X_bar(m), U_bar(m))`. -/
noncomputable def fpJac4 (p : SubnetworkParams) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  jac4 p.Jself (2 * p.beta * m * (1 - m)) p.tauA p.tauR p.tauF p.use
    m (eqX p.tauR p.tauF p.use m) (eqU p.tauF p.use m)

/-- Verbatim printed inhibitory parameters from Fig. 6 caption and Section 3 (Fig. 7 paragraph):
    `(J_0^{II}, I^I, tau_a^I) = (-10, 1, 12.5)`, `tau_R = 70`, `tau_F = 6`, `U_se = 0.1`, `T = 0.8`. -/
noncomputable def paramsInhPrintedFig67 : SubnetworkParams :=
  { Jself := -10, Iext := 1, beta := 5 / 4, tauA := 25 / 2, tauR := 70, tauF := 6, use := 1 / 10 }

/-- Corrected inhibitory parameters from Fig. 9 caption (used in Figs. 9-12 and slice `A_0^I = 1.7`):
    `(J_0^{II}, I^I, tau_a^I) = (-10, 16, 12.5)`, `tau_R = 70`, `tau_F = 6`, `U_se = 0.1`, `T = 0.8`. -/
noncomputable def paramsInhTrueFig9 : SubnetworkParams :=
  { Jself := -10, Iext := 16, beta := 5 / 4, tauA := 25 / 2, tauR := 70, tauF := 6, use := 1 / 10 }

/-- Squared Euclidean distance on `ℝ^8` used in the slice definition Eq. `(57)`. -/
def euclidDistSq8 (x y : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, (x i - y i) ^ 2

/-- Statement 1: Logistic firing probability properties and fixed-point slope identity
    `g_beta'(h) = 2 beta m (1 - m)` (Eqs. `(2)`, `(46)`), forward invariance of the 4D and 8D
    biological boxes (with counterexamples at `tau_R, tau_F < 1`), exact fixed-point reduction
    to `A_bar(m)` (Eqs. `(17)-(20)`, `(34)-(37)`), universal strict monotonicity `dA_bar/dm > 0`,
    and existence and uniqueness of the fixed point in every pure inhibitory subnetwork (`J_0 <= 0`). -/
def StatementMacroscopicInvarianceAndEquilibrium : Prop :=
  (∀ beta h : ℝ,
    0 < firingProb beta h ∧ firingProb beta h < 1 ∧
    HasDerivAt (firingProb beta) (firingProbDeriv beta h) h ∧
    (0 < beta → 0 < firingProbDeriv beta h) ∧
    (∀ m : ℝ, m = firingProb beta h → firingProbDeriv beta h = 2 * beta * m * (1 - m))) ∧
  (∀ (p : CoupledEIParams) (s : CoupledEIState),
    1 ≤ p.E.tauA → 1 ≤ p.E.tauR → 1 ≤ p.E.tauF → 0 < p.E.use → p.E.use ≤ 1 →
    1 ≤ p.I.tauA → 1 ≤ p.I.tauR → 1 ≤ p.I.tauF → 0 < p.I.use → p.I.use ≤ 1 →
    s.inBox p → (coupledEIStep p s).inBox p) ∧
  (∀ tauR tauF use : ℝ, 0 < tauR → tauR < 1 → 0 < tauF → tauF < 1 → 0 < use → use < 1 →
    let p : SubnetworkParams :=
      { Jself := 0, Iext := 0, beta := 1, tauA := 2, tauR := tauR, tauF := tauF, use := use }
    1 < (subnetworkStep p 0 0 { m := 0, A := 0, X := 0, U := use }).X ∧
    (subnetworkStep p 0 0 { m := 0, A := 0, X := 1, U := 1 }).U < use) ∧
  (∀ tauA tauR tauF use m : ℝ,
    0 < tauA → 0 < tauR → 0 < tauF → 0 < use → use ≤ 1 → 0 ≤ m →
    let U := eqU tauF use m
    let X := eqX tauR tauF use m
    let A := eqA tauA tauR tauF use m
    use ≤ U ∧ U ≤ 1 ∧ 0 < X ∧ X ≤ 1 ∧
    A - A / tauA + m * X * U / use = A ∧
    X + (1 - X) / tauR - m * X * U = X ∧
    U + (use - U) / tauF + use * (1 - U) * m = U ∧
    A = eqARational tauA tauR tauF use m ∧
    HasDerivAt (eqARational tauA tauR tauF use) (eqARationalDeriv tauA tauR tauF use m) m ∧
    0 < eqARationalDeriv tauA tauR tauF use m) ∧
  (∀ p : SubnetworkParams,
    p.Jself ≤ 0 → 0 < p.beta → 0 < p.tauA → 0 < p.tauR → 0 < p.tauF →
    0 < p.use → p.use ≤ 1 →
    ∃! m : ℝ, 0 < m ∧ m < 1 ∧ fixedPointMap1D p m = m)

/-- Statement 2: Exact 4D and 8D Jacobian spectral identities (Eqs. `(42)-(56)`):
    exact characteristic polynomial of `K_4`, exact fold-determinant identity ruling out
    saddle-node bifurcation for `J_0 <= 0`, exact `det(K_4)`, exact 8D coupled E-I characteristic
    polynomial factorization with bidirectional loop term, unidirectional spectral decoupling,
    and negative E-I feedback fold stabilization. -/
def StatementFourDimAndEightDimJacobianSpectrum : Prop :=
  (∀ Jself gp tauA tauR tauF use m X U lam : ℝ,
    use ≠ 0 →
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4 Jself gp tauA tauR tauF use m X U).det =
      charPoly4 Jself gp tauA tauR tauF use m X U lam ∧
    (jac4 Jself gp tauA tauR tauF use m X U).det =
      -(gp * Jself * (X / use) * (1 - 1 / tauR) * (U * (1 - 1 / tauF) - use * m))) ∧
  (∀ Jself gp tauA tauR tauF use m : ℝ,
    0 < tauA → 0 < tauR → 0 < tauF → 0 < use → 0 ≤ m →
    let U := eqU tauF use m
    let X := eqX tauR tauF use m
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4 Jself gp tauA tauR tauF use m X U).det =
      (1 / tauA) * (1 / tauR + m * U) * (1 / tauF + use * m) *
        (1 - gp * Jself * eqARationalDeriv tauA tauR tauF use m) ∧
    (0 < gp → Jself ≤ 0 →
      0 < ((1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4 Jself gp tauA tauR tauF use m X U).det)) ∧
  (∀ JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI lam : ℝ,
    useE ≠ 0 → useI ≠ 0 →
    (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
        jac8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI).det =
      charPoly4 JEE gpE taE tRE tFE useE mE XE UE lam *
        charPoly4 JII gpI taI tRI tFI useI mI XI UI lam -
      gpE * gpI * JEI * JIE *
        feedbackPoly tRE tFE useE mE XE UE lam *
        feedbackPoly tRI tFI useI mI XI UI lam) ∧
  (∀ JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI lam : ℝ,
    useE ≠ 0 → useI ≠ 0 → (JEI = 0 ∨ JIE = 0) →
    (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
        jac8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI).det =
      charPoly4 JEE gpE taE tRE tFE useE mE XE UE lam *
        charPoly4 JII gpI taI tRI tFI useI mI XI UI lam) ∧
  (∀ JEE JEI JIE JII gpE gpI taE tRE tFE useE mE taI tRI tFI useI mI : ℝ,
    0 < gpE → 0 < gpI → 0 < taE → 0 < tRE → 0 < tFE → 0 < useE → 0 ≤ mE →
    0 < taI → 0 < tRI → 0 < tFI → 0 < useI → 0 ≤ mI →
    JEI < 0 → 0 < JIE → JII ≤ 0 →
    gpE * JEE * eqARationalDeriv taE tRE tFE useE mE ≤ 1 →
    let XE := eqX tRE tFE useE mE
    let UE := eqU tFE useE mE
    let XI := eqX tRI tFI useI mI
    let UI := eqU tFI useI mI
    0 < ((1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
      jac8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI).det)

/-- Statement 3: Static-synapse dichotomy and fast inhibitory OSI period band
    (Section 3, Figs. 3, 5, 6, 12): pure excitatory static-synapse networks (`J_0 > 0`)
    have strictly real eigenvalues and cannot undergo Neimark-Sacker bifurcation, whereas
    pure inhibitory static-synapse networks (`J_0 < 0`, `tau_a >= 1`) never undergo fold or
    period-doubling bifurcations and undergo Neimark-Sacker bifurcation at `-g' J_0 = 1`
    with exact fast period `4 <= T(tau_a) < 6`, strictly increasing in `tau_a`. -/
def StatementStaticSynapseDichotomyAndFastOSIPeriod : Prop :=
  (∀ Jself gp tauA lam : ℝ,
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jacStatic Jself gp tauA).det =
      lam ^ 2 - (1 - 1 / tauA) * lam - gp * Jself) ∧
  (∀ Jself gp tauA : ℝ, 0 < gp → 0 < Jself → 0 < tauA →
    0 < (1 - 1 / tauA) ^ 2 + 4 * gp * Jself ∧
    (∀ z : ℂ, z ^ 2 - ((1 - 1 / tauA : ℝ) : ℂ) * z - ((gp * Jself : ℝ) : ℂ) = 0 → z.im = 0) ∧
    (1 ≤ tauA →
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) - jacStatic Jself gp tauA).det = 0 ↔ gp * Jself * tauA = 1))) ∧
  (∀ Jself gp tauA : ℝ, 0 < gp → Jself < 0 → 1 ≤ tauA →
    0 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) - jacStatic Jself gp tauA).det ∧
    0 < (((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - jacStatic Jself gp tauA).det ∧
    ((-gp * Jself = 1) →
      let theta := Real.arccos ((1 - 1 / tauA) / 2)
      let lamPlus : ℂ := Complex.mk (Real.cos theta) (Real.sin theta)
      lamPlus ^ 2 - ((1 - 1 / tauA : ℝ) : ℂ) * lamPlus - ((gp * Jself : ℝ) : ℂ) = 0 ∧
      ‖lamPlus‖ = 1 ∧
      Real.pi / 3 < theta ∧ theta ≤ Real.pi / 2 ∧
      4 ≤ staticOSIPeriod tauA ∧ staticOSIPeriod tauA < 6)) ∧
  (∀ ta1 ta2 : ℝ, 1 ≤ ta1 → ta1 < ta2 →
    staticOSIPeriod ta1 < staticOSIPeriod ta2)

/-- Statement 4: Verbatim audit of Section 2.3 mean-field derivation errata:
    (i) Eq. `(11)` triple-product factorization fails strictly even in the exact `N -> infty`
    i.i.d. Bernoulli limit (exact negative covariance `-U_se x_0 u_0 (1 - u_0) m (1 - m)`),
    while Eq. `(12)` holds identically;
    (ii) Eq. `(21)` scaling `J_0 / N` summed over `j != i` in Eq. `(13)` leaves exact finite-size
    deficit `-J_0 A_0 / N` relative to Eq. `(27)`, fixed by `J_0 / (N - 1)`; and
    (iii) Eq. `(6)` has a strictly nonzero Jensen gap of sign `-sgn(h_0)` on `h_0 +- delta`. -/
def StatementMeanFieldClosureAndFiniteNErrataAudit : Prop :=
  (∀ tauR tauF use x0 u0 m : ℝ,
    let ex := bernoulliExpect m (stochXNext tauR x0 u0 0) (stochXNext tauR x0 u0 1)
    let eu := bernoulliExpect m (stochUNext tauF use u0 0) (stochUNext tauF use u0 1)
    let exu := bernoulliExpect m
      (stochXNext tauR x0 u0 0 * stochUNext tauF use u0 0)
      (stochXNext tauR x0 u0 1 * stochUNext tauF use u0 1)
    let esu := bernoulliExpect m (0 * eu) (1 * eu)
    let esxu := bernoulliExpect m (0 * exu) (1 * exu)
    esu = m * eu ∧
    exu - ex * eu = -(use * x0 * u0 * (1 - u0) * m * (1 - m)) ∧
    esxu - m * ex * eu = -(use * x0 * u0 * (1 - u0) * m ^ 2 * (1 - m)) ∧
    (0 < use → 0 < x0 → 0 < u0 → u0 < 1 → 0 < m → m < 1 →
      exu < ex * eu ∧ esxu < m * ex * eu)) ∧
  (bernoulliExpect (1 / 2)
      (stochXNext 70 1 (1 / 10) 0 * stochUNext 6 (1 / 10) (1 / 10) 0)
      (stochXNext 70 1 (1 / 10) 1 * stochUNext 6 (1 / 10) (1 / 10) 1) -
    bernoulliExpect (1 / 2) (stochXNext 70 1 (1 / 10) 0) (stochXNext 70 1 (1 / 10) 1) *
    bernoulliExpect (1 / 2) (stochUNext 6 (1 / 10) (1 / 10) 0) (stochUNext 6 (1 / 10) (1 / 10) 1) =
    -(9 / 4000 : ℝ)) ∧
  (∀ (N : ℕ) (i : Fin N) (J0 A0 : ℝ),
    1 ≤ N →
    recurrentInputPrinted N i J0 A0 - J0 * A0 = -(J0 * A0 / (N : ℝ)) ∧
    (2 ≤ N → recurrentInputCorrected N i J0 A0 = J0 * A0)) ∧
  (∀ beta h0 delta : ℝ, 0 < beta → 0 < delta →
    (h0 < 0 → firingProb beta h0 < (firingProb beta (h0 + delta) + firingProb beta (h0 - delta)) / 2) ∧
    (0 < h0 → (firingProb beta (h0 + delta) + firingProb beta (h0 - delta)) / 2 < firingProb beta h0))

/-- Statement 5: General quartic Routh-Hurwitz and Schur-Cohn stability theorems, exact Eq. `(57)`
    hyperplane slice distance, and verbatim audit of the published inhibitory external-input
    erratum (`I^I = 1` in Fig. 6 caption and Section 3 / Fig. 7 text vs. true `I^I = 16` in
    Fig. 9 caption): proves linear stability (`‖lam‖ < 1` for all complex eigenvalues) and
    slice-section exclusion (`A_bar < 3/10 < 17/10`) at `I^I = 1`, versus strict linear
    instability (`det(K^{II}) > 1`) and slice-neighborhood activity (`A_bar in (3/2, 17/10)`)
    at `I^I = 16`. -/
def StatementInhibitoryInputErratumAndQuarticStability : Prop :=
  (∀ a4 a3 a2 a1 a0 : ℝ, IsQuarticHurwitz a4 a3 a2 a1 a0 →
    ∀ w : ℂ, 0 ≤ w.re → quarticEval a4 a3 a2 a1 a0 w ≠ 0) ∧
  (∀ c3 c2 c1 c0 : ℝ, IsQuarticSchur c3 c2 c1 c0 →
    ∀ z : ℂ, monicQuarticEval c3 c2 c1 c0 z = 0 → ‖z‖ < 1) ∧
  (∀ (k : Fin 8) (c : ℝ) (x : Fin 8 → ℝ),
    euclidDistSq8 x (Function.update x k c) = (x k - c) ^ 2 ∧
    ∀ y : Fin 8 → ℝ, y k = c → (x k - c) ^ 2 ≤ euclidDistSq8 x y) ∧
  (∃! m : ℝ, 0 < m ∧ m < 1 ∧ fixedPointMap1D paramsInhPrintedFig67 m = m) ∧
  (∀ m : ℝ, 0 < m → m < 1 → fixedPointMap1D paramsInhPrintedFig67 m = m →
    (3 / 200 : ℝ) < m ∧ m < 1 / 40 ∧
    eqARational paramsInhPrintedFig67.tauA paramsInhPrintedFig67.tauR
      paramsInhPrintedFig67.tauF paramsInhPrintedFig67.use m < 3 / 10 ∧
    ∀ z : ℂ, (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (fpJac4 paramsInhPrintedFig67 m).map Complex.ofReal).det = 0 → ‖z‖ < 1) ∧
  (∃! m : ℝ, 0 < m ∧ m < 1 ∧ fixedPointMap1D paramsInhTrueFig9 m = m) ∧
  (∀ m : ℝ, 0 < m → m < 1 → fixedPointMap1D paramsInhTrueFig9 m = m →
    (2 / 5 : ℝ) < m ∧ m < 1 / 2 ∧
    (3 / 2 : ℝ) < eqARational paramsInhTrueFig9.tauA paramsInhTrueFig9.tauR
      paramsInhTrueFig9.tauF paramsInhTrueFig9.use m ∧
    eqARational paramsInhTrueFig9.tauA paramsInhTrueFig9.tauR
      paramsInhTrueFig9.tauF paramsInhTrueFig9.use m < 17 / 10 ∧
    1 < (fpJac4 paramsInhTrueFig9 m).det ∧
    ¬ ∃ l1 l2 l3 l4 : ℂ,
        l1 * l2 * l3 * l4 = ((fpJac4 paramsInhTrueFig9 m).det : ℂ) ∧
        ‖l1‖ ≤ 1 ∧ ‖l2‖ ≤ 1 ∧ ‖l3‖ ≤ 1 ∧ ‖l4‖ ≤ 1)

theorem nonvacuous :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧
      eqU 6 (1 / 10) m = 4 / 13 ∧
      eqARational (25 / 2) 70 6 (1 / 10) m = 250 / 153 ∧
      recurrentInputPrinted 10 ⟨0, by norm_num⟩ (-10) 1 - (-10) * 1 = 1 := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold eqU
    norm_num
  · unfold eqARational
    norm_num
  · unfold recurrentInputPrinted
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num

end BioProblems.CrossFrequencyDynamicSynapses
