import Mathlib

/-!
# Scale-Free Avalanches in Conductance-Based Excitatory-Inhibitory Spiking Networks

Formal specification for Masud Ehsani and Jürgen Jost (2023),
*Journal of Computational Neuroscience* 51:149-172 (DOI:10.1007/s10827-022-00838-4,
PMID:36280652, PMC9840601).

Encodes:
1. Conductance-based leaky integrate-and-fire (LIF) single-neuron mean-field dynamics
   (`Eqs. 2-8, 12`), exact exponential synaptic conductance integral (`Eq. 5`), exact
   periodic-firing inhibitory cutoff (`Eq. 6`), constant-input membrane potential trajectory
   and interspike interval, verbatim audit of Erratum 1 (`Eq. 8`, missing capacitance factor
   `1 / C`), and linear Poisson neuron tangent-plane self-consistency (`Eqs. 14-18`).
2. Sparse homogeneous E-I linearized nullcline intersection (`Eqs. 22-26, 34`), exact
   codimension-2 Bogdanov-Takens (BT) characterization of the logistic-gain Jacobian with
   strict inhibition-dominance factor `1 - (1 + u)^{-2}` (`Eq. 33`), nilpotent BT normal form
   and explicit Jordan similarity (`Eqs. 35, 51`), and verbatim audit of Errata 2 and 3
   (`Eq. 30` inhibitory nullcline using `rho_Ext^E` and omitting `V_Leak - V_th`; `Eq. 32`
   Jacobian omitting logistic slope `k` and baseline offset `z_0`).
3. Slope-matched linear-regime Jacobian `A(mu)` (`Eq. 37`), exact diagonalization and
   closed-form ODE flow with conserved mode `E(t) - I(t)` and exponential collapse onto the
   balanced slow manifold `E = (b / a) I` (`Eqs. 38-41, 52`), and real canonical rotational
   flow with Hopf periodic-orbit norm conservation (`Eqs. 54-55`).
4. Perturbed linear-regime Jacobian `A(mu, eps)` (`Eq. 42`), Routh-Hurwitz stability, Hopf
   and BT boundaries, exact first-order eigenvalue perturbation (`HasDerivAt`) and exact
   eigenvector formula, plus verbatim audit of Erratum 4 (printed `lambda_1` sign error on
   `b * mu`, printed `lambda_2` Vieta trace violation, and printed `Eq. 53` eigenvectors
   dropping `1 / a` and confusing `lambda_2` with `lambda_2 - (a - b)`).
5. Scale-free avalanche temporal-profile collapse integral (`Eqs. 1, 45`), exponent scaling
   relation `(alpha - 1) / (tau - 1) = 1 / (sigma nu z) = 2` at directed-percolation values
   `tau = 3/2, alpha = 2`, strict global optimality of the Pareto MLE (`Eq. 44`), exact
   Fokker-Planck absorbing-boundary branching ratio `sigma^E = 1` (`Eqs. 46-50`), and
   verbatim audit of Erratum 5 (`Eq. 46` positive-definite inhibitory term preventing balance
   `<Delta V> = 0`; `Eq. 47` missing `1 / C^2`; `Eq. 50` omitting `k_EE, k_EI` and collapsing
   to `[1/200, 1/50]`).
-/

namespace BioProblems.ConductanceEIAvalanchesBT

/-- Total steady-state membrane conductance `g_tot = g_L + g_E + g_I` (`Eqs. 5, 7, 12`). -/
def totalConductance (gL gE0 gI0 wE wI rE rI tau : ℝ) : ℝ :=
  gL + gE0 * wE * rE * tau + gI0 * wI * rI * tau

/-- Stationary membrane potential `V_st` as conductance-weighted reversal average (`Eq. 7`). -/
noncomputable def stationaryPotential
    (gL gE0 gI0 wE wI rE rI tau VL VRe VRi : ℝ) : ℝ :=
  (gL * VL + gE0 * wE * rE * tau * VRe + gI0 * wI * rI * tau * VRi) /
    totalConductance gL gE0 gI0 wE wI rE rI tau

/-- Exact inhibitory rate cutoff for suprathreshold periodic firing `V_st > V_th` (`Eq. 6`). -/
noncomputable def periodicInhCutoff
    (gL gE0 gI0 wE wI rE tau VL VRe VRi Vth : ℝ) : ℝ :=
  (gL * (Vth - VL) + gE0 * wE * rE * tau * (Vth - VRe)) /
    (gI0 * wI * tau * (VRi - Vth))

/-- Exact constant-input LIF membrane trajectory solving `C dv/dt = g_tot (V_st - v)` (`Eqs. 2-3`). -/
noncomputable def lifMembraneTraj (C gTot Vrest Vst t : ℝ) : ℝ :=
  Vst + (Vrest - Vst) * Real.exp (-(gTot / C) * t)

/-- Exact interspike interval `T_ISI = (C / g_tot) log((V_rest - V_st) / (V_th - V_st))`. -/
noncomputable def lifExactISI (C gTot Vrest Vth Vst : ℝ) : ℝ :=
  (C / gTot) * Real.log ((Vrest - Vst) / (Vth - Vst))

/-- Exact constant-input LIF output firing rate `rho_out = (g_tot / C) (log((V_rest-V_st)/(V_th-V_st)))^{-1}`. -/
noncomputable def lifRateExact (C gTot Vrest Vth Vst : ℝ) : ℝ :=
  (gTot / C) * (Real.log ((Vrest - Vst) / (Vth - Vst)))⁻¹

/-- Verbatim printed `Eq. 8`, omitting the membrane capacitance factor `1 / C`. -/
noncomputable def lifRatePrintedEq8 (gTot Vrest Vth Vst : ℝ) : ℝ :=
  gTot * (Real.log ((Vrest - Vst) / (Vth - Vst)))⁻¹

/-- Linear Poisson neuron tangent-plane response (`Eq. 16`). -/
def linearPoissonPlane (rO0 rE0 rI0 k alphaOI betaOE rE rI : ℝ) : ℝ :=
  rO0 + betaOE * (rE - rE0) + (alphaOI - betaOE * k) * (rI - rI0)

/-- Excitatory coordinate `rho_E^c` of linearized nullcline intersection (`Eq. 26`). -/
noncomputable def nullclineEInter
    (tau g0 gL VRe VL VP cEE cEI cIE cII rExt lamIE : ℝ) : ℝ :=
  (tau * g0 * (VRe - VP) * (cII * rExt - cEI * lamIE) + gL * (VL - VP) * (cII - cEI)) /
    (tau * (cIE * cEI - cEE * cII))

/-- Inhibitory coordinate `rho_I^c` of linearized nullcline intersection (`Eq. 26`). -/
noncomputable def nullclineIInter
    (tau g0 gL VRe VL VP cEE cEI cIE cII rExt lamIE : ℝ) : ℝ :=
  (tau * g0 * (VRe - VP) * (cEE * lamIE - cIE * rExt) - gL * (VL - VP) * (cIE - cEE)) /
    (tau * (cIE * cEI - cEE * cII))

/-- Pure logistic gain curve `h(alpha, y) = rho_max / (1 + alpha exp(-k y))` (`Eqs. 27, 29, 31`). -/
noncomputable def logisticGainRaw (rmax k alpha y : ℝ) : ℝ :=
  rmax / (1 + alpha * Real.exp (-k * y))

/-- Exact inverted inhibitory nullcline derived from `Eqs. 27, 29` (corrected `Eq. 30`). -/
noncomputable def logisticInhNullclineExact
    (cIE cII k d gL VL Vth rmax z0 alpha rExtI rI : ℝ) : ℝ :=
  (1 / cIE) *
    ((1 / k) * (Real.log ((rI + z0) / (rmax - (rI + z0))) + Real.log alpha) -
      cII * rI - d * rExtI - gL * (VL - Vth))

/-- Verbatim printed `Eq. 30`, substituting `rho_Ext^E` for `rho_Ext^I` and dropping `(V_Leak - V_th)`. -/
noncomputable def logisticInhNullclinePrintedEq30
    (cIE cII k d gL rmax z0 alpha rExtE rI : ℝ) : ℝ :=
  (1 / cIE) *
    ((1 / k) * (Real.log ((rI + z0) / (rmax - (rI + z0))) + Real.log alpha) -
      cII * rI - d * rExtE - gL)

/-- Exact fixed-point Jacobian of the logistic rate model derived from `Eq. 31` with `g^x = rho_x + z_0`. -/
noncomputable def logisticJacExact
    (cEE cEI cIE cII k dAlphaRatio rmax z0 rE rI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let sE := (rE + z0) * (1 - (rE + z0) / rmax)
  let sI := (rI + z0) * (1 - (rI + z0) / rmax)
  !![-1 + k * cEE * sE, (k * cEI - dAlphaRatio) * sE;
     k * cIE * sI, -1 + (k * cII - dAlphaRatio) * sI]

/-- Verbatim printed `Eq. 32`, dropping both logistic slope `k` and baseline offset `z_0`. -/
noncomputable def logisticJacPrintedEq32
    (cEE cEI cIE cII dAlphaRatio rmax rE rI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let tE := rE * (1 - rE / rmax)
  let tI := rI * (1 - rI / rmax)
  !![-1 + cEE * tE, (cEI - dAlphaRatio) * tE;
     cIE * tI, -1 + (cII - dAlphaRatio) * tI]

/-- General 2x2 logistic-gain Jacobian parameterized by effective weights and slopes `p_E, p_I`. -/
def logisticReducedJac (cEE cEI cIE cII pE pI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + cEE * pE, cEI * pE; cIE * pI, -1 + cII * pI]

/-- Bogdanov-Takens nilpotent Jacobian `J_BT` (`Eq. 35`). -/
noncomputable def btJacobian (alpha beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![alpha, -beta; alpha ^ 2 / beta, -alpha]

/-- Explicit Jordan basis matrix transforming `J_BT` to `[[0, 1], [0, 0]]` (`Eq. 51`). -/
noncomputable def btTransform (alpha beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![beta, beta / alpha; alpha, 0]

/-- Explicit inverse of `btTransform`. -/
noncomputable def btTransformInv (alpha beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / alpha; alpha / beta, -1]

/-- Slope-matched linear-regime Jacobian `A(mu)` (`Eq. 37`). -/
noncomputable def slopeMatchedJac (a b mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a - mu, -(b - (b / a) * mu); a, -b]

/-- Eigenvector basis matrix `[u_1, u_2]` at `mu = 0` (`Eq. 39`). -/
noncomputable def decouplingMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b / a, 1; 1, 1]

/-- Exact inverse basis matrix transforming `(E, I)` to decoupled coordinates `u` (`Eq. 39`). -/
noncomputable def decouplingMatInv (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a / (a - b), a / (a - b); a / (a - b), -b / (a - b)]

/-- Closed-form excitatory trajectory `E(t)` at `mu = 0` (`Eq. 41`). -/
noncomputable def linearSolE (a b E0 I0 t : ℝ) : ℝ :=
  (a / (a - b)) * (I0 - E0) * (b / a) +
    (a / (a - b)) * (E0 - (b / a) * I0) * Real.exp ((a - b) * t)

/-- Closed-form inhibitory trajectory `I(t)` at `mu = 0` (`Eq. 41`). -/
noncomputable def linearSolI (a b E0 I0 t : ℝ) : ℝ :=
  (a / (a - b)) * (I0 - E0) +
    (a / (a - b)) * (E0 - (b / a) * I0) * Real.exp ((a - b) * t)

/-- Real canonical generator `Q` for complex conjugate eigenvalues `sigma +- i omega` (`Eq. 54`). -/
def rotGenMat (sigma omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sigma, omega; -omega, sigma]

/-- Matrix exponential `exp(Q t)` for oscillatory linear flow (`Eq. 55`). -/
noncomputable def rotFlowMat (sigma omega t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp (sigma * t) * Real.cos (omega * t), Real.exp (sigma * t) * Real.sin (omega * t);
     -Real.exp (sigma * t) * Real.sin (omega * t), Real.exp (sigma * t) * Real.cos (omega * t)]

/-- Perturbed linear-regime Jacobian `A(mu, eps)` (`Eq. 42`). -/
def perturbedJac (a b mu eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a - mu, -(b + eps); a, -b]

/-- Characteristic discriminant `Tr(A)^2 - 4 det(A)` of `perturbedJac`. -/
def perturbedDisc (a b mu eps : ℝ) : ℝ :=
  ((a - b) - mu) ^ 2 - 4 * (a * eps + b * mu)

/-- Exact slow eigenvalue branch `lambda_+ = (Tr + sqrt(Delta)) / 2` of `perturbedJac`. -/
noncomputable def perturbedLamSlow (a b mu eps : ℝ) : ℝ :=
  (((a - b) - mu) + Real.sqrt (perturbedDisc a b mu eps)) / 2

/-- Exact fast eigenvalue branch `lambda_- = (Tr - sqrt(Delta)) / 2` of `perturbedJac`. -/
noncomputable def perturbedLamFast (a b mu eps : ℝ) : ℝ :=
  (((a - b) - mu) - Real.sqrt (perturbedDisc a b mu eps)) / 2

/-- Corrected exact first-order slow eigenvalue `-(a eps + b mu) / (b - a)`. -/
noncomputable def lam1FirstOrderExact (a b mu eps : ℝ) : ℝ :=
  -(a * eps + b * mu) / (b - a)

/-- Corrected exact first-order fast eigenvalue `(a - b) + a (eps + mu) / (b - a)`. -/
noncomputable def lam2FirstOrderExact (a b mu eps : ℝ) : ℝ :=
  (a - b) + a * (eps + mu) / (b - a)

/-- Verbatim printed slow eigenvalue inline after `Eq. 42`, with sign error on `b * mu`. -/
noncomputable def lam1PrintedAfterEq42 (a b mu eps : ℝ) : ℝ :=
  (b * mu - a * eps) / (b - a)

/-- Verbatim printed fast eigenvalue inline after `Eq. 42`, violating Vieta's trace law. -/
noncomputable def lam2PrintedAfterEq42 (a b mu eps : ℝ) : ℝ :=
  (a - b) + 2 * a * (eps - mu) / (a - b)

/-- Exact eigenvector `[(b + lambda) / a, 1]` of `perturbedJac` for eigenvalue `lambda`. -/
noncomputable def eigVecExact (a b lam : ℝ) : Fin 2 → ℝ :=
  ![(b + lam) / a, 1]

/-- Verbatim printed slow eigenvector `u_1` in `Eq. 53`, dropping `1 / a` on `lambda_1`. -/
noncomputable def eigVec1PrintedEq53 (a b lam1 : ℝ) : Fin 2 → ℝ :=
  ![b / a + lam1, 1]

/-- Verbatim printed fast eigenvector `u_2` in `Eq. 53`, confusing `lambda_2` with `lambda_2 - (a - b)`. -/
def eigVec2PrintedEq53 (lam2 : ℝ) : Fin 2 → ℝ :=
  ![1 + lam2, 1]

/-- Universal avalanche temporal profile `S(t, T) = T^{gamma - 1} F(t / T)` (`Eqs. 1, 45`). -/
noncomputable def avalancheProfile (F : ℝ → ℝ) (gamma T t : ℝ) : ℝ :=
  T ^ (gamma - 1) * F (t / T)

/-- Continuous Pareto power-law log-likelihood for `N` avalanches above `s_min` (`Eq. 44`). -/
noncomputable def paretoLogLik (N : ℕ) (sMin sumLog alpha : ℝ) : ℝ :=
  (N : ℝ) * Real.log (alpha - 1) - (N : ℝ) * Real.log sMin - alpha * sumLog

/-- Hill / Clauset maximum-likelihood power-law exponent `alpha* = 1 + N / sumLog` (`Eq. 44`). -/
noncomputable def paretoMLE (N : ℕ) (sumLog : ℝ) : ℝ :=
  1 + (N : ℝ) / sumLog

/-- Exact mean postsynaptic potential deflection `<Delta V>` (corrected `Eq. 46`). -/
noncomputable def meanDeltaVExact
    (C g0 tau kEE nE wEE kEI nI wEI VRe VRi VE : ℝ) : ℝ :=
  (kEE * nE) * (1 / C) * g0 * wEE * tau * (VRe - VE) +
    (kEI * nI) * (1 / C) * g0 * wEI * tau * (VRi - VE)

/-- Verbatim printed `Eq. 46`, erroneously using `w_E` and `(V_Rexc - V_E)` in the inhibitory term. -/
noncomputable def meanDeltaVPrintedEq46
    (C g0 tau kEE nE wEE kEI nI wE VRe VE : ℝ) : ℝ :=
  (kEE * nE) * (1 / C) * g0 * wEE * tau * (VRe - VE) +
    (kEI * nI) * (1 / C) * g0 * wE * tau * (VRe - VE)

/-- Exact postsynaptic potential variance `<Delta V^2>` with capacitance factor `1 / C^2` (corrected `Eq. 47`). -/
noncomputable def varDeltaVExact
    (C g0 tau kEE nE wEE kEI nI wEI VRe VRi Vth : ℝ) : ℝ :=
  (1 / C ^ 2) * tau ^ 2 * g0 ^ 2 *
    (kEE * nE * wEE ^ 2 * (VRe - Vth) ^ 2 + kEI * nI * wEI ^ 2 * (VRi - Vth) ^ 2)

/-- Verbatim printed `Eq. 47`, omitting `1 / C^2`. -/
def varDeltaVPrintedEq47
    (g0 tau kEE nE wEE kEI nI wEI VRe VRi Vth : ℝ) : ℝ :=
  tau ^ 2 * g0 ^ 2 *
    (kEE * nE * wEE ^ 2 * (VRe - Vth) ^ 2 + kEI * nI * wEI ^ 2 * (VRi - Vth) ^ 2)

/-- Fokker-Planck stationary probability density slope at threshold `V_th` (`Eq. 49`). -/
noncomputable def fpThresholdSlope (C rhoE De Di VRe VRi Vth : ℝ) : ℝ :=
  -(2 * C ^ 2 * rhoE) / (De * (VRe - Vth) ^ 2 + Di * (VRi - Vth) ^ 2)

/-- Exact Fokker-Planck branching ratio `sigma^E` retaining `k_EE, k_EI` (corrected `Eq. 50`). -/
noncomputable def branchingRatioExact
    (tau g0 kEE kEI wEE wEI rE rI De Di VRe VRi Vth : ℝ) : ℝ :=
  (tau ^ 2 * g0 ^ 2 *
    (kEE * wEE ^ 2 * rE * (VRe - Vth) ^ 2 + kEI * wEI ^ 2 * rI * (VRi - Vth) ^ 2)) /
    (De * (VRe - Vth) ^ 2 + Di * (VRi - Vth) ^ 2)

/-- Verbatim printed `Eq. 50`, omitting synaptic connection counts `k_EE, k_EI`. -/
noncomputable def branchingRatioPrintedEq50
    (tau g0 wEE wEI rE rI De Di VRe VRi Vth : ℝ) : ℝ :=
  (tau ^ 2 * g0 ^ 2 *
    (wEE ^ 2 * rE * (VRe - Vth) ^ 2 + wEI ^ 2 * rI * (VRi - Vth) ^ 2)) /
    (De * (VRe - Vth) ^ 2 + Di * (VRi - Vth) ^ 2)

/-- Statement 1: Single-neuron conductance-based LIF mean-field response (`Eqs. 2-8, 12`),
    improper exponential synaptic conductance integral (`Eq. 5`), exact periodic-firing
    inhibitory cutoff (`Eq. 6`), exact LIF ODE solution and Erratum 1 audit (`Eq. 8` missing
    `1 / C`), and linear Poisson tangent-plane self-consistency reduction (`Eqs. 14-18`). -/
def StatementConductanceLIFMeanFieldAndLinearPoisson : Prop :=
  (∀ gL gE0 gI0 wE wI rE rI tau VL VRe VRi Vth : ℝ,
    0 < gL → 0 < gE0 → 0 < gI0 → 0 < wE → 0 < wI → 0 < tau →
    0 ≤ rE → 0 ≤ rI → VRi < VL → VL < Vth → Vth < VRe →
    0 < totalConductance gL gE0 gI0 wE wI rE rI tau ∧
    VRi < stationaryPotential gL gE0 gI0 wE wI rE rI tau VL VRe VRi ∧
    stationaryPotential gL gE0 gI0 wE wI rE rI tau VL VRe VRi < VRe ∧
    (Vth < stationaryPotential gL gE0 gI0 wE wI rE rI tau VL VRe VRi ↔
      rI < periodicInhCutoff gL gE0 gI0 wE wI rE tau VL VRe VRi Vth) ∧
    (VRe = 0 →
      periodicInhCutoff gL gE0 gI0 wE wI rE tau VL 0 VRi Vth =
        (gL * (Vth - VL) + gE0 * wE * rE * tau * Vth) / (gI0 * wI * tau * (VRi - Vth)))) ∧
  (∀ g0 w r tau t : ℝ, 0 < tau →
    Filter.Tendsto
      (fun a : ℝ => ∫ s in a..t, g0 * w * r * Real.exp (-(t - s) / tau))
      Filter.atBot (nhds (g0 * w * r * tau))) ∧
  (∀ C gTot Vrest Vth Vst : ℝ,
    0 < C → 0 < gTot → Vrest < Vth → Vth < Vst →
    (∀ t : ℝ,
      HasDerivAt (lifMembraneTraj C gTot Vrest Vst)
        ((gTot / C) * (Vst - lifMembraneTraj C gTot Vrest Vst t)) t) ∧
    lifMembraneTraj C gTot Vrest Vst 0 = Vrest ∧
    0 < lifExactISI C gTot Vrest Vth Vst ∧
    lifMembraneTraj C gTot Vrest Vst (lifExactISI C gTot Vrest Vth Vst) = Vth ∧
    lifRateExact C gTot Vrest Vth Vst = (lifExactISI C gTot Vrest Vth Vst)⁻¹ ∧
    lifRatePrintedEq8 gTot Vrest Vth Vst = C * lifRateExact C gTot Vrest Vth Vst ∧
    (C ≠ 1 → lifRatePrintedEq8 gTot Vrest Vth Vst ≠ lifRateExact C gTot Vrest Vth Vst)) ∧
  (lifRateExact 200 10 (-65) (-50) (-35) = (20 * Real.log 2)⁻¹ ∧
   lifRatePrintedEq8 10 (-65) (-50) (-35) = 200 * lifRateExact 200 10 (-65) (-50) (-35) ∧
   lifRatePrintedEq8 10 (-65) (-50) (-35) ≠ lifRateExact 200 10 (-65) (-50) (-35)) ∧
  (∀ rO0 rE0 rI0 k alphaOI betaOE C0 rE rI : ℝ,
    (rE - rE0 = k * (rI - rI0) →
      linearPoissonPlane rO0 rE0 rI0 k alphaOI betaOE rE rI - rO0 = alphaOI * (rI - rI0)) ∧
    linearPoissonPlane rO0 rE0 rI0 k alphaOI betaOE rE rI0 - rO0 = betaOE * (rE - rE0) ∧
    (rE0 = k * rI0 + C0 → betaOE ≠ 0 →
      (linearPoissonPlane rO0 rE0 rI0 k alphaOI betaOE rE rI = rE ↔
        (1 / betaOE - 1) * rE =
          -k * rI - C0 + (alphaOI / betaOE) * (rI - rI0) + (1 / betaOE) * rO0) ∧
      (linearPoissonPlane rO0 rE0 rI0 k alphaOI betaOE rE rI = rE →
        rE - (k * rI + C0) = (rE - rO0 - alphaOI * (rI - rI0)) / betaOE)))

/-- Statement 2: Sparse homogeneous E-I linearized nullcline intersection (`Eqs. 22-26, 34`),
    exact logistic-gain derivatives (`Eq. 31`), verbatim audit of Errata 2 and 3 (`Eq. 30`
    and `Eq. 32`), exact codimension-2 Bogdanov-Takens characterization with inhibition-dominance
    factor `1 - (1 + u)^{-2}` (`Eq. 33`), and nilpotent Jordan normal form (`Eqs. 35, 51`). -/
def StatementLinearizedNullclinesAndLogisticBTAudit : Prop :=
  (∀ tau g0 gL VRe VL VP cEE cEI cIE cII rExt lamIE : ℝ,
    tau ≠ 0 → cIE * cEI - cEE * cII ≠ 0 →
    let rE := nullclineEInter tau g0 gL VRe VL VP cEE cEI cIE cII rExt lamIE
    let rI := nullclineIInter tau g0 gL VRe VL VP cEE cEI cIE cII rExt lamIE
    tau * cEE * rE + tau * cEI * rI + tau * g0 * (VRe - VP) * rExt + gL * (VL - VP) = 0 ∧
    tau * cIE * rE + tau * cII * rI + tau * g0 * (VRe - VP) * lamIE + gL * (VL - VP) = 0) ∧
  (∀ cEE cEI cIE cII d rExtE rExtI : ℝ,
    cIE ≠ 0 → cII ≠ 0 → cEE ≠ 0 →
    ((cEI / cEE = cII / cIE ↔ cEE = cIE * cEI / cII) ∧
     ((d - rExtE) / cEE = (d - rExtI) / cIE ↔ rExtE = (cEE / cIE) * (rExtI - d) + d))) ∧
  (∀ rmax k alpha y : ℝ, 0 < rmax → 0 < alpha →
    let h := logisticGainRaw rmax k alpha y
    HasDerivAt (logisticGainRaw rmax k alpha) (k * h * (1 - h / rmax)) y ∧
    HasDerivAt (fun a => logisticGainRaw rmax k a y) (-(1 / alpha) * h * (1 - h / rmax)) alpha) ∧
  (∀ cIE cII k d gL VL Vth rmax z0 alpha rExtI rExtE rI : ℝ,
    cIE ≠ 0 → 0 < k → 0 < alpha → 0 < rI + z0 → rI + z0 < rmax →
    let rE := logisticInhNullclineExact cIE cII k d gL VL Vth rmax z0 alpha rExtI rI
    logisticGainRaw rmax k alpha (cIE * rE + cII * rI + d * rExtI + gL * (VL - Vth)) = rI + z0 ∧
    logisticInhNullclinePrintedEq30 cIE cII k d gL rmax z0 alpha rExtE rI - rE =
      (d * (rExtI - rExtE) + gL * (VL - Vth - 1)) / cIE) ∧
  (logisticInhNullclinePrintedEq30 1 (-1) 1 1 1 100 0 1 230 50 -
     logisticInhNullclineExact 1 (-1) 1 1 1 (-65) (-50) 100 0 1 150 50 = -96 ∧
   logisticJacExact 1 (-1) 1 (-1) 1 0 10 1 0 0 0 0 = -(1 / 10 : ℝ) ∧
   logisticJacPrintedEq32 1 (-1) 1 (-1) 0 10 0 0 0 0 = -1 ∧
   logisticJacExact 1 (-1) 1 (-1) 2 0 10 0 5 5 0 0 = 4 ∧
   logisticJacPrintedEq32 1 (-1) 1 (-1) 0 10 5 5 0 0 = 3 / 2) ∧
  (∀ cEE cEI cIE cII pE pI : ℝ,
    0 < cEE → 0 < cIE → cEI < 0 → cII < 0 → 0 < pE → 0 < pI →
    let u := -cII * pI
    let J := logisticReducedJac cEE cEI cIE cII pE pI
    (J.trace = 0 ∧ J.det = 0 ↔
      cEE = (cIE * cEI / cII) * (1 - 1 / (1 + u) ^ 2) ∧
      pE = (1 + u) ^ 2 / (cIE * (-cEI) * pI)) ∧
    0 < (cIE * cEI / cII) * (1 - 1 / (1 + u) ^ 2) ∧
    (cIE * cEI / cII) * (1 - 1 / (1 + u) ^ 2) < cIE * cEI / cII ∧
    (J.trace = 0 ∧ J.det = 0 → J = btJacobian (1 + u) (-cEI * pE))) ∧
  (∀ alpha beta : ℝ, 0 < alpha → 0 < beta →
    (btJacobian alpha beta).trace = 0 ∧
    (btJacobian alpha beta).det = 0 ∧
    btJacobian alpha beta * btJacobian alpha beta = 0 ∧
    btTransformInv alpha beta * btTransform alpha beta = 1 ∧
    btTransformInv alpha beta * btJacobian alpha beta * btTransform alpha beta = !![0, 1; 0, 0])

/-- Statement 3: Slope-matched linear-regime Jacobian `A(mu)` (`Eq. 37`), exact
    diagonalization (`Eqs. 38-39`), closed-form ODE flow with exact conserved mode `E - I`
    and exponential convergence to the balanced manifold `E = (b / a) I` (`Eqs. 40-41, 52`),
    and real canonical oscillatory flow with Hopf norm invariance and periodicity (`Eqs. 54-55`). -/
def StatementLinearRegimeDecouplingAndOscillatoryFlow : Prop :=
  (∀ a b mu : ℝ, a ≠ 0 →
    (slopeMatchedJac a b mu).trace = (a - b) - mu ∧
    (slopeMatchedJac a b mu).det = 0 ∧
    (slopeMatchedJac a b mu).mulVec ![b / a, 1] = 0 ∧
    (slopeMatchedJac a b mu).mulVec ![(a - mu) / a, 1] =
      ((a - b) - mu) • ![(a - mu) / a, 1]) ∧
  (∀ a b E I : ℝ, a ≠ 0 → a ≠ b →
    decouplingMatInv a b * decouplingMat a b = 1 ∧
    decouplingMatInv a b * slopeMatchedJac a b 0 * decouplingMat a b = !![0, 0; 0, a - b] ∧
    (decouplingMatInv a b).mulVec ![E, I] =
      ![(a / (a - b)) * (I - E), (a / (a - b)) * (E - (b / a) * I)]) ∧
  (∀ a b E0 I0 : ℝ, a ≠ 0 → a ≠ b →
    linearSolE a b E0 I0 0 = E0 ∧
    linearSolI a b E0 I0 0 = I0 ∧
    (∀ t : ℝ,
      HasDerivAt (linearSolE a b E0 I0)
        (a * linearSolE a b E0 I0 t - b * linearSolI a b E0 I0 t) t ∧
      HasDerivAt (linearSolI a b E0 I0)
        (a * linearSolE a b E0 I0 t - b * linearSolI a b E0 I0 t) t ∧
      linearSolE a b E0 I0 t - linearSolI a b E0 I0 t = E0 - I0 ∧
      linearSolE a b E0 I0 t - (b / a) * linearSolI a b E0 I0 t =
        (E0 - (b / a) * I0) * Real.exp ((a - b) * t)) ∧
    (a < b →
      Filter.Tendsto (linearSolE a b E0 I0) Filter.atTop (nhds ((b / (a - b)) * (I0 - E0))) ∧
      Filter.Tendsto (linearSolI a b E0 I0) Filter.atTop (nhds ((a / (a - b)) * (I0 - E0))))) ∧
  (∀ sigma omega t : ℝ, ∀ u0 : Fin 2 → ℝ,
    rotFlowMat sigma omega 0 = 1 ∧
    (rotFlowMat sigma omega t).det = Real.exp (2 * sigma * t) ∧
    (∀ i j : Fin 2,
      HasDerivAt (fun s => rotFlowMat sigma omega s i j)
        ((rotGenMat sigma omega * rotFlowMat sigma omega t) i j) t) ∧
    ((rotFlowMat sigma omega t).mulVec u0 0) ^ 2 +
      ((rotFlowMat sigma omega t).mulVec u0 1) ^ 2 =
      Real.exp (2 * sigma * t) * (u0 0 ^ 2 + u0 1 ^ 2) ∧
    (0 < omega →
      rotFlowMat 0 omega (t + 2 * Real.pi / omega) = rotFlowMat 0 omega t))

/-- Statement 4: Perturbed linear-regime Jacobian `A(mu, eps)` (`Eq. 42`), Routh-Hurwitz
    stability, Hopf and nilpotent BT boundaries, exact first-order eigenvalue derivatives
    (`HasDerivAt`), exact eigenvector formula, and verbatim audit of Erratum 4 (sign error in
    printed `lambda_1`, trace violation in printed `lambda_2`, and invalid printed `Eq. 53`
    eigenvectors). -/
def StatementPerturbedJacobianStabilityAndEigenErrataAudit : Prop :=
  (∀ a b mu eps : ℝ,
    (perturbedJac a b mu eps).trace = (a - b) - mu ∧
    (perturbedJac a b mu eps).det = a * eps + b * mu ∧
    (0 < a →
      ((perturbedJac a b mu eps).trace < 0 ∧ 0 < (perturbedJac a b mu eps).det ↔
        a < b + mu ∧ -(b / a) * mu < eps)) ∧
    (0 ≤ perturbedDisc a b mu eps →
      perturbedLamSlow a b mu eps + perturbedLamFast a b mu eps = (a - b) - mu ∧
      perturbedLamSlow a b mu eps * perturbedLamFast a b mu eps = a * eps + b * mu ∧
      (perturbedLamSlow a b mu eps < 0 ∧ perturbedLamFast a b mu eps < 0 ↔
        (a - b) - mu < 0 ∧ 0 < a * eps + b * mu)) ∧
    (a ≠ 0 →
      ((perturbedJac a b mu eps).trace = 0 ∧ (perturbedJac a b mu eps).det = 0 ↔
        mu = a - b ∧ eps = -(b / a) * (a - b))) ∧
    (a ≠ 0 →
      perturbedJac a b (a - b) (-(b / a) * (a - b)) *
        perturbedJac a b (a - b) (-(b / a) * (a - b)) = 0)) ∧
  (∀ a b mu eps : ℝ, a < b →
    HasDerivAt (fun s => perturbedLamSlow a b (s * mu) (s * eps))
      (lam1FirstOrderExact a b mu eps) 0 ∧
    HasDerivAt (fun s => perturbedLamFast a b (s * mu) (s * eps))
      (a * (eps + mu) / (b - a)) 0 ∧
    lam1FirstOrderExact a b mu eps + lam2FirstOrderExact a b mu eps = (a - b) - mu ∧
    lam1FirstOrderExact a b mu eps * lam2FirstOrderExact a b mu eps - (a * eps + b * mu) =
      -(a * (eps + mu) * (a * eps + b * mu)) / (b - a) ^ 2 ∧
    lam1PrintedAfterEq42 a b mu eps - lam1FirstOrderExact a b mu eps = 2 * b * mu / (b - a) ∧
    lam1PrintedAfterEq42 a b mu eps + lam2PrintedAfterEq42 a b mu eps - ((a - b) - mu) =
      (3 * a * eps - (a + 2 * b) * mu) / (a - b)) ∧
  (0 < perturbedDisc 1 2 (1 / 10) 0 ∧
   perturbedLamSlow 1 2 (1 / 10) 0 < 0 ∧
   perturbedLamFast 1 2 (1 / 10) 0 < 0 ∧
   lam1FirstOrderExact 1 2 (1 / 10) 0 = -(1 / 5 : ℝ) ∧
   lam1PrintedAfterEq42 1 2 (1 / 10) 0 = 1 / 5 ∧
   lam1PrintedAfterEq42 1 2 (1 / 10) 0 + lam2PrintedAfterEq42 1 2 (1 / 10) 0 = -(3 / 5 : ℝ) ∧
   (perturbedJac 1 2 (1 / 10) (-(1 / 5))).det = 0 ∧
   perturbedLamSlow 1 2 (1 / 10) (-(1 / 5)) = 0 ∧
   lam1FirstOrderExact 1 2 (1 / 10) (-(1 / 5)) = 0 ∧
   lam1PrintedAfterEq42 1 2 (1 / 10) (-(1 / 5)) = 2 / 5) ∧
  (∀ a b mu eps lam : ℝ, a ≠ 0 →
    (lam ^ 2 - ((a - b) - mu) * lam + (a * eps + b * mu) = 0 →
      (perturbedJac a b mu eps).mulVec (eigVecExact a b lam) = lam • eigVecExact a b lam) ∧
    (perturbedJac a b mu eps).mulVec (eigVec1PrintedEq53 a b lam) 1 -
      lam * eigVec1PrintedEq53 a b lam 1 = (a - 1) * lam ∧
    (perturbedJac a b mu eps).mulVec (eigVec2PrintedEq53 lam) 1 -
      lam * eigVec2PrintedEq53 lam 1 = (a - b) + (a - 1) * lam) ∧
  ((perturbedJac 2 3 0 0).mulVec (eigVecExact 2 3 (-1)) = (-1 : ℝ) • eigVecExact 2 3 (-1) ∧
   (perturbedJac 2 3 0 0).mulVec (eigVec2PrintedEq53 (-1)) 1 -
     (-1 : ℝ) * eigVec2PrintedEq53 (-1) 1 = -2 ∧
   perturbedLamSlow 2 3 (1 / 10) 0 ≠ 0 ∧
   (perturbedJac 2 3 (1 / 10) 0).mulVec
       (eigVec1PrintedEq53 2 3 (perturbedLamSlow 2 3 (1 / 10) 0)) 1 -
     perturbedLamSlow 2 3 (1 / 10) 0 *
       eigVec1PrintedEq53 2 3 (perturbedLamSlow 2 3 (1 / 10) 0) 1 ≠ 0)

/-- Statement 5: Scale-free avalanche temporal-profile collapse integral (`Eqs. 1, 45`) and
    directed-percolation scaling relation, strict global optimality of the Pareto MLE (`Eq. 44`),
    exact Fokker-Planck absorbing-boundary branching ratio `sigma^E = 1` (`Eqs. 46-50`), and
    verbatim audit of Erratum 5 (`Eq. 46` inhibitory reversal-potential typo precluding balance,
    `Eq. 47` missing `1 / C^2`, and `Eq. 50` missing `k_EE, k_EI` collapsing `sigma^E <= 1/50`). -/
def StatementAvalancheScalingMLEAndBranchingRatioAudit : Prop :=
  (∀ (F : ℝ → ℝ) (gamma T : ℝ), 0 < T →
    (∫ t in (0 : ℝ)..T, avalancheProfile F gamma T t) =
      T ^ gamma * (∫ u in (0 : ℝ)..1, F u)) ∧
  (∀ tau alpha gamma : ℝ, 1 < tau → 1 < alpha → 0 < gamma →
    (gamma = (alpha - 1) / (tau - 1) ↔ alpha - 1 = gamma * (tau - 1))) ∧
  (((2 : ℝ) - 1) / ((3 / 2 : ℝ) - 1) = 2) ∧
  (∀ (N : ℕ) (sMin sumLog : ℝ), 1 ≤ N → 0 < sMin → 0 < sumLog →
    1 < paretoMLE N sumLog ∧
    ∀ alpha : ℝ, 1 < alpha → alpha ≠ paretoMLE N sumLog →
      paretoLogLik N sMin sumLog alpha < paretoLogLik N sMin sumLog (paretoMLE N sumLog)) ∧
  (∀ C g0 tau kEE nE wEE kEI nI wEI wE VRe VRi VE : ℝ,
    0 < C → 0 < g0 → 0 < tau → 0 < kEE → 0 < nE → 0 < wEE →
    0 < kEI → 0 < nI → 0 < wEI → 0 < wE → VRi < VE → VE < VRe →
    (meanDeltaVExact C g0 tau kEE nE wEE kEI nI wEI VRe VRi VE = 0 ↔
      (kEI * nI * wEI) / (kEE * nE * wEE) = (VRe - VE) / (VE - VRi)) ∧
    0 < meanDeltaVPrintedEq46 C g0 tau kEE nE wEE kEI nI wE VRe VE) ∧
  (meanDeltaVExact 1 1 5 200 1 1 50 1 (228 / 23) 0 (-80) (-57) = 0 ∧
   meanDeltaVPrintedEq46 1 1 5 200 1 1 50 1 1 0 (-57) = 71250) ∧
  (∀ Vth dV pSlope : ℝ,
    (∫ v in (Vth - dV)..Vth, pSlope * (v - Vth)) = -(dV ^ 2 / 2) * pSlope) ∧
  (∀ C g0 tau kEE kEI NE NI wEE wEI rE rI VRe VRi Vth : ℝ,
    0 < C → 0 < g0 → 0 < tau → 0 < kEE → 0 < kEI → 0 < NE → 0 < NI →
    0 < wEE → 0 < wEI → 0 < rE → 0 < rI → VRe ≠ Vth → VRi ≠ Vth →
    let nE := NE * rE
    let nI := NI * rI
    let De := tau ^ 2 * g0 ^ 2 * kEE * wEE ^ 2 * rE
    let Di := tau ^ 2 * g0 ^ 2 * kEI * wEI ^ 2 * rI
    varDeltaVPrintedEq47 g0 tau (kEE / NE) nE wEE (kEI / NI) nI wEI VRe VRi Vth =
      C ^ 2 * varDeltaVExact C g0 tau (kEE / NE) nE wEE (kEI / NI) nI wEI VRe VRi Vth ∧
    (1 / nE) * (-(NE * varDeltaVExact C g0 tau (kEE / NE) nE wEE (kEI / NI) nI wEI VRe VRi Vth / 2) *
      fpThresholdSlope C rE De Di VRe VRi Vth) =
      branchingRatioExact tau g0 kEE kEI wEE wEI rE rI De Di VRe VRi Vth ∧
    branchingRatioExact tau g0 kEE kEI wEE wEI rE rI De Di VRe VRi Vth = 1 ∧
    min kEE⁻¹ kEI⁻¹ ≤ branchingRatioPrintedEq50 tau g0 wEE wEI rE rI De Di VRe VRi Vth ∧
    branchingRatioPrintedEq50 tau g0 wEE wEI rE rI De Di VRe VRi Vth ≤ max kEE⁻¹ kEI⁻¹ ∧
    (200 ≤ kEE → 50 ≤ kEI →
      branchingRatioPrintedEq50 tau g0 wEE wEI rE rI De Di VRe VRi Vth ≤ 1 / 50))

theorem nonvacuous :
    ∃ (u : ℝ), 0 < u ∧
      1 - 1 / (1 + u) ^ 2 = 3 / 4 ∧
      lam1FirstOrderExact 1 2 (1 / 10) 0 = -(1 / 5 : ℝ) ∧
      lam1PrintedAfterEq42 1 2 (1 / 10) 0 = 1 / 5 ∧
      meanDeltaVExact 1 1 5 200 1 1 50 1 (228 / 23) 0 (-80) (-57) = 0 ∧
      meanDeltaVPrintedEq46 1 1 5 200 1 1 50 1 1 0 (-57) = 71250 := by
  refine ⟨1, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold lam1FirstOrderExact; norm_num
  · unfold lam1PrintedAfterEq42; norm_num
  · unfold meanDeltaVExact; norm_num
  · unfold meanDeltaVPrintedEq46; norm_num

end BioProblems.ConductanceEIAvalanchesBT
