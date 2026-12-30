import Mathlib

/-!
# On the Stability and Dynamics of Stochastic Spiking Neuron Models: Nonlinear Hawkes Process and Point Process GLMs

Formal specification for Felipe Gerhard, Moritz Deger, and Wilson Truccolo (2017),
*PLoS Computational Biology* 13(2): e1005390
(DOI:10.1371/journal.pcbi.1005390, PMC5325182, PMID:28234899).

Encodes:
1. Nonlinear Hawkes conditional intensity nonlinearities (Eqs. `(1)-(3)`, `(10)`, S1 Fig),
   quasi-renewal (QR) survivor/ISI renewal identity and integration by parts (Eqs. `(4)-(8)`,
   `(11)-(16)`), universal absolute-refractory ceiling `f(A_0) < 1 / tau_ref = lambda_max`,
   exact closed-form vanishing-filter transfer `c / (1 + c tau_ref)` with exact stability
   threshold `c < 9 / tau_ref` (auditing the Discussion/Eq. `(35)` claim), and global
   uniqueness/stability of the QR fixed point for arbitrary non-positive (inhibitory) kernels.
2. Single-exponential nonlinear Hawkes QR dynamics (unnumbered Eq. 1, Eqs. `(12)-(16)`,
   Figs. 3 and 5): exact integrability, sign, and sandwich bounds for the QR tail integral
   `G(s) = int_s^infty (exp(J exp(-u/tau)) - 1) du`, monotonicity and continuity of the
   transfer function `f(A_0)`, universal fixed-point existence in `(0, lambda_max)`, and
   rigorous verification of all three canonical Fig. 5B dynamical regimes at `c = 5 s^-1`,
   `tau = 20 ms`, `tau_ref = 2 ms`: stable (`J = -1`), fragile/metastable with at least
   three fixed points (`J = 1`), and divergent with no fixed point `<= 450 s^-1` (`J = 3`).
3. Regular spiking limit, finite-`K` intermittent bursting vs sustained tonic firing,
   two-exponential geometric series (Eqs. `(20)-(26)`, unnumbered Eq. 2, Fig. 7), and
   verbatim audit of two published errata:
   - Erratum 1: Eq. `(25)` line 2 prints upper summation limit `k = 0..K` (`K + 1` terms,
     equaling the `(K + 1)`-spike sum) instead of `k = 0..K-1`, contradicting lines 1, 3, and 4
     by `eta((K + 1) x)`.
   - Erratum 2: Text immediately following Eq. `(26)` calls the linear boundary a
     "maximum `J_a^max` from which on Eq (26) is true", whereas `{J_a : Eq. (26) holds}`
     is unbounded above (`[J_a^crit(J_r), +infty)`) and `J_a^crit(J_r)` is its minimum.
4. Fragile-model regular-divergence probability product and divergence-time upper bound
   (Eqs. `(17)-(19)`), exact right-censored exponential survival integral and MLE derivation
   with strict global optimality and rate-parameter concavity (Eqs. `(27)-(32)`), and
   verbatim audit of Erratum 3: Eq. `(32)`'s discrete forbidden gap
   `(N T / 2, (N - 1) T)` proves that for the paper's `N = 48, T = 1000 s` protocol every
   finite estimate satisfies `T_hat <= 24000 s` or `47000 s <= T_hat <= 48000 s`, rendering
   the reported upper endpoint `T_hat_div = 45000 s` strictly unattainable.
5. Discrete-time PP-GLM Poisson log-likelihood and L2-penalized cost function
   (Eqs. `(33)-(35)`, Fig. 10): global strict convexity and uniqueness of the regularized
   MLE, exact mean-rate calibration `sum_i lambda_i Delta = sum_i n_i` and L2 score
   equations, zero-spike non-existence boundary (unpenalized `I_0`) vs positive-spike
   coercivity, feasibility of the Eq. `(35)` clamped non-positive initialization whenever
   `c < 9 / tau_ref`, reset-condition renewal constant transfer bound, and Fig. 10B
   predictive power `PP = 2 * AUC - 1`.
-/

namespace BioProblems.NonlinearHawkesSpikingStability

/-- Linear-rectifier nonlinearity `phi_rect(x) = [x + 1]_+` matched to `exp(x)` at `x = 0`
    (S1 Fig). -/
def linRectifier (x : ℝ) : ℝ :=
  max (x + 1) 0

/-- Smooth exponential-to-linear softplus nonlinearity `phi_soft(x) = log(1 + exp(x))`
    (S1 Fig). -/
noncomputable def softplus (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp x)

/-- Quasi-renewal effective kernel `gamma(u) = exp(eta(u)) - 1` (Eqs. `(5)`, `(12)`). -/
noncomputable def qrGamma (eta : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (eta u) - 1

/-- Quasi-renewal tail integral `G(tau) = int_tau^infty gamma(u) du` (Eq. `(12)`). -/
noncomputable def qrTailIntegral (eta : ℝ → ℝ) (tau : ℝ) : ℝ :=
  ∫ u in Set.Ioi tau, qrGamma eta u

/-- Post-refractory quasi-renewal conditional intensity function
    `lambda_0(tau; A_0) = c exp(eta(tau) + A_0 int_tau^infty gamma(u) du)` (Eq. `(12)`). -/
noncomputable def qrCIF (c : ℝ) (eta : ℝ → ℝ) (A0 tau : ℝ) : ℝ :=
  c * Real.exp (eta tau + A0 * qrTailIntegral eta tau)

/-- Steady-state survivor function `S_0(tau)` with absolute refractory period `tau_ref`
    (`S_0(tau) = 1` on `[0, tau_ref]` and `exp(-int_{tau_ref}^tau lam(u) du)` for `tau > tau_ref`;
    Eqs. `(6)`, `(13)`). -/
noncomputable def survivorFromHazard (tref : ℝ) (lam : ℝ → ℝ) (tau : ℝ) : ℝ :=
  if tau ≤ tref then 1 else Real.exp (-(∫ u in tref..tau, lam u))

/-- Steady-state inter-spike interval density `P_0(tau) = S_0(tau) lambda_0(tau)`
    with `P_0(tau) = 0` inside the absolute refractory period `[0, tau_ref]`
    (Eqs. `(7)`, `(14)`). -/
noncomputable def isiDensityFromHazard (tref : ℝ) (lam : ℝ → ℝ) (tau : ℝ) : ℝ :=
  if tau ≤ tref then 0 else survivorFromHazard tref lam tau * lam tau

/-- Quasi-renewal survivor function `S_0(tau; A_0)` for baseline `c`, absolute refractory
    period `tau_ref`, post-refractory kernel `eta`, and assumed past firing rate `A_0`. -/
noncomputable def qrSurvivor (c tref : ℝ) (eta : ℝ → ℝ) (A0 tau : ℝ) : ℝ :=
  survivorFromHazard tref (qrCIF c eta A0) tau

/-- Quasi-renewal transfer function `f(A_0) = (int_0^infty S_0(tau; A_0) dtau)^{-1}`
    using `S_0(tau) = 1` on `[0, tau_ref]` (Eqs. `(8)`, `(15)-(16)`). -/
noncomputable def qrTransfer (c tref : ℝ) (eta : ℝ → ℝ) (A0 : ℝ) : ℝ :=
  (tref + ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A0 tau)⁻¹

/-- Maximum firing rate permitted by the absolute refractory period `lambda_max = 1 / tau_ref`
    (Fig. 3; `500 s^-1` for `tau_ref = 2 ms`). -/
noncomputable def lambdaMax (tref : ℝ) : ℝ :=
  tref⁻¹

/-- Unphysiological firing-rate threshold `lambda_thr = 0.9 * lambda_max`
    (Fig. 3; `450 s^-1` for `tau_ref = 2 ms`). -/
noncomputable def lambdaThr (tref : ℝ) : ℝ :=
  (9 / 10 : ℝ) * lambdaMax tref

/-- Single-exponential post-refractory spike-history kernel `eta(s) = J exp(-s / tau)`
    (unnumbered Eq. 1, Fig. 5). -/
noncomputable def singleExpKernel (J tau s : ℝ) : ℝ :=
  J * Real.exp (-s / tau)

/-- Sum-of-two-exponentials post-refractory spike-history kernel
    `eta(s) = J_r exp(-s / tau_r) + J_a exp(-s / tau_a)` (unnumbered Eq. 2, Fig. 7). -/
noncomputable def twoExpKernel (Jr Ja tr ta s : ℝ) : ℝ :=
  Jr * Real.exp (-s / tr) + Ja * Real.exp (-s / ta)

/-- Finite regular-spiking history sum `sum_{k=1}^K eta(k x)` (Eqs. `(21)`, `(24)`). -/
def regSpikePartialSum (eta : ℝ → ℝ) (x : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, eta (((k + 1 : ℕ) : ℝ) * x)

/-- Regular-spiking conditional intensity after `K` spikes spaced by `x`:
    `lambda_reg^K(x) = c exp(sum_{k=1}^K eta(k x))` (Eq. `(21)`). -/
noncomputable def regSpikeIntensity (c : ℝ) (eta : ℝ → ℝ) (x : ℝ) (K : ℕ) : ℝ :=
  c * Real.exp (regSpikePartialSum eta x K)

/-- Approximate mean output inter-spike interval in the regular spiking limit
    `mu_reg(x) = tau_ref + lambda_reg^{-1}(x)` (Eq. `(22)`). -/
noncomputable def regMeanISI (tref lam : ℝ) : ℝ :=
  tref + lam⁻¹

/-- Right-hand side threshold `-ln[c (x - tau_ref)]` of the regular-spiking sustainability
    condition (Eqs. `(23)-(26)`). -/
noncomputable def regThresholdRHS (c tref x : ℝ) : ℝ :=
  -Real.log (c * (x - tref))

/-- Verbatim printed Eq. `(25)` line 2 with upper summation index `K` (`k = 0..K`,
    containing `K + 1` terms instead of `K` terms). -/
noncomputable def eq25Line2Printed (Jr Ja tr ta x : ℝ) (K : ℕ) : ℝ :=
  Jr * Real.exp (-x / tr) * (∑ k ∈ Finset.range (K + 1), Real.exp (-((k : ℝ) * x) / tr)) +
    Ja * Real.exp (-x / ta) * (∑ k ∈ Finset.range (K + 1), Real.exp (-((k : ℝ) * x) / ta))

/-- Exact Eq. `(25)` line 3 closed form for `sum_{k=1}^K (J_r e^{-k x/tau_r} + J_a e^{-k x/tau_a})`. -/
noncomputable def eq25Line3Exact (Jr Ja tr ta x : ℝ) (K : ℕ) : ℝ :=
  Jr * Real.exp (-x / tr) * ((1 - Real.exp (-((K : ℝ) * x) / tr)) / (1 - Real.exp (-x / tr))) +
    Ja * Real.exp (-x / ta) * ((1 - Real.exp (-((K : ℝ) * x) / ta)) / (1 - Real.exp (-x / ta)))

/-- Exact Eq. `(25)` line 4 simplified geometric sum. -/
noncomputable def eq25Line4Exact (Jr Ja tr ta x : ℝ) (K : ℕ) : ℝ :=
  Jr * ((1 - Real.exp (-((K : ℝ) * x) / tr)) / (Real.exp (x / tr) - 1)) +
    Ja * ((1 - Real.exp (-((K : ℝ) * x) / ta)) / (Real.exp (x / ta) - 1))

/-- Exact Eq. `(26)` infinite-horizon (`K -> infty`) regular-spiking sum
    `J_r (exp(x/tau_r) - 1)^{-1} + J_a (exp(x/tau_a) - 1)^{-1}`. -/
noncomputable def eq26LimitSum (Jr Ja tr ta x : ℝ) : ℝ :=
  Jr * (Real.exp (x / tr) - 1)⁻¹ + Ja * (Real.exp (x / ta) - 1)⁻¹

/-- Exact linear boundary `J_a^crit(J_r)` in the `(J_r, J_a)` plane defined by equality in
    Eq. `(26)`. -/
noncomputable def eq26CritJa (c tref Jr tr ta x : ℝ) : ℝ :=
  (Real.exp (x / ta) - 1) * (regThresholdRHS c tref x - Jr * (Real.exp (x / tr) - 1)⁻¹)

/-- Fragile-model regular-divergence probability product
    `p_reg(x) = prod_{k=1}^K (1 - exp(-H_k))` where `H_k` is the `k`-th interval hazard
    integral (Eq. `(17)`). -/
noncomputable def fragileRegProb (K : ℕ) (H : ℕ → ℝ) : ℝ :=
  ∏ k ∈ Finset.range K, (1 - Real.exp (-(H k)))

/-- Right-censored exponential log-likelihood as written in Eq. `(28)` for `k` observed
    divergence times `y` and `N_c` right-censored trials of length `T`. -/
noncomputable def censoredLogLikEq28 {k : ℕ} (Nc : ℕ) (T : ℝ) (y : Fin k → ℝ) (Tdiv : ℝ) : ℝ :=
  (∑ i : Fin k, Real.log ((1 / Tdiv) * Real.exp (-(y i) / Tdiv))) +
    (Nc : ℝ) * Real.log (Real.exp (-T / Tdiv))

/-- Simplified right-censored exponential log-likelihood in Eq. `(29)`. -/
noncomputable def censoredLogLikEq29 (N Nc : ℕ) (T sumY Tdiv : ℝ) : ℝ :=
  -(((N - Nc : ℕ) : ℝ) * Real.log Tdiv) - (Nc : ℝ) * T / Tdiv - sumY / Tdiv

/-- First derivative (score) of the censored log-likelihood in Eq. `(30)`. -/
noncomputable def censoredScoreEq30 (N Nc : ℕ) (T sumY Tdiv : ℝ) : ℝ :=
  -(((N - Nc : ℕ) : ℝ) / Tdiv) + (Nc : ℝ) * T / Tdiv ^ 2 + sumY / Tdiv ^ 2

/-- Closed-form right-censored maximum-likelihood estimator `T_hat_div` in Eq. `(32)`. -/
noncomputable def censoredMLEEq32 (N Nc : ℕ) (T sumY : ℝ) : ℝ :=
  ((Nc : ℝ) * T + sumY) / ((N - Nc : ℕ) : ℝ)

/-- Linear predictor `I_0 + sum_j beta_j x_j` for a discrete-time PP-GLM bin. -/
def ppGlmLinearPred {p : ℕ} (x : Fin p → ℝ) (I0 : ℝ) (beta : Fin p → ℝ) : ℝ :=
  I0 + ∑ j : Fin p, beta j * x j

/-- Discrete-time Poisson PP-GLM log-likelihood `sum_i (n_i log(lambda_i Delta) - lambda_i Delta)`
    with `lambda_i = exp(I_0 + sum_j beta_j X_{ij})` (Eq. `(33)`). -/
noncomputable def ppGlmLogLikEq33 {M p : ℕ} (dt : ℝ) (n : Fin M → ℝ) (X : Fin M → Fin p → ℝ)
    (I0 : ℝ) (beta : Fin p → ℝ) : ℝ :=
  ∑ i : Fin M,
    (n i * Real.log (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt) -
      Real.exp (ppGlmLinearPred (X i) I0 beta) * dt)

/-- L2-regularized PP-GLM cost function `C(I_0, beta) = -log L + alpha sum_j beta_j^2`
    (Eq. `(34)`). -/
noncomputable def ppGlmRegCostEq34 {M p : ℕ} (dt alpha : ℝ) (n : Fin M → ℝ)
    (X : Fin M → Fin p → ℝ) (I0 : ℝ) (beta : Fin p → ℝ) : ℝ :=
  -ppGlmLogLikEq33 dt n X I0 beta + alpha * ∑ j : Fin p, (beta j) ^ 2

/-- Basis-expanded spike-history kernel `eta(s) = sum_j beta_j B_j(s)` (Eqs. `(33)-(35)`). -/
def basisKernel {p : ℕ} (beta : Fin p → ℝ) (B : Fin p → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin p, beta j * B j s

/-- Clamped initialization for Eq. `(35)` stabilization-constrained MLE: positive coefficients
    are set to zero, `beta_j^init = min(beta_j, 0)`. -/
def clampedInitBeta {p : ℕ} (beta : Fin p → ℝ) : Fin p → ℝ :=
  fun j => min (beta j) 0

/-- Predictive power `PP = 2 * AUC - 1` (Fig. 10B). -/
def predictivePower (auc : ℝ) : ℝ :=
  2 * auc - 1

/-- Statement 1: Nonlinearity dominance (S1 Fig), exact QR renewal integration-by-parts
    identity and universal refractory bounds (Eqs. `(6)-(8)`, `(12)-(16)`), exact
    vanishing-filter closed form and `c < 9 / tau_ref` stability threshold, and global
    fixed-point uniqueness and physiological stability for arbitrary bounded non-positive
    (inhibitory) spike-history kernels. -/
def StatementQRTransferFunctionAndRefractoryBounds : Prop :=
  (∀ x : ℝ,
    0 ≤ linRectifier x ∧ linRectifier x ≤ Real.exp x ∧
    (linRectifier x = Real.exp x ↔ x = 0) ∧
    max x 0 < softplus x ∧ softplus x < Real.exp x) ∧
  (linRectifier 0 = 1 ∧ softplus 0 = Real.log 2 ∧ softplus 0 < 1) ∧
  (∀ (tref m M : ℝ) (lam : ℝ → ℝ),
    0 < tref → 0 < m → m ≤ M → ContinuousOn lam (Set.Ici tref) →
    (∀ u : ℝ, tref ≤ u → m ≤ lam u ∧ lam u ≤ M) →
    (∀ tau : ℝ, tref < tau →
      HasDerivAt (survivorFromHazard tref lam) (-isiDensityFromHazard tref lam tau) tau) ∧
    (∫ tau in Set.Ioi tref, isiDensityFromHazard tref lam tau = 1) ∧
    (∫ tau in Set.Ioi tref, tau * isiDensityFromHazard tref lam tau =
      tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau) ∧
    (m / (1 + m * tref) ≤ (tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau)⁻¹ ∧
      (tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau)⁻¹ ≤ M / (1 + M * tref) ∧
      M / (1 + M * tref) < lambdaMax tref)) ∧
  (∀ c tref A0 : ℝ, 0 < c → 0 < tref →
    qrTransfer c tref (fun _ => 0) A0 = c / (1 + c * tref)) ∧
  (∀ c tref : ℝ, 0 < c → 0 < tref →
    (c / (1 + c * tref) < lambdaThr tref ↔ c < 9 / tref)) ∧
  (qrTransfer 4500 (1 / 500) (fun _ => 0) 450 = 450 ∧ 450 = lambdaThr (1 / 500)) ∧
  (∀ (c tref B : ℝ) (eta : ℝ → ℝ),
    0 < c → 0 < tref → 0 ≤ B →
    ContinuousOn eta (Set.Ici tref) →
    (∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ 0) →
    MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref) →
    AntitoneOn (qrTransfer c tref eta) (Set.Ici 0) ∧
    ContinuousOn (qrTransfer c tref eta) (Set.Ici 0) ∧
    (∀ A1 A2 : ℝ, 0 ≤ A1 → A1 < A2 →
      (qrTransfer c tref eta A2 - A2) - (qrTransfer c tref eta A1 - A1) ≤ -(A2 - A1)) ∧
    (∃! Ahat : ℝ, 0 ≤ Ahat ∧ qrTransfer c tref eta Ahat = Ahat) ∧
    (∀ Ahat : ℝ, 0 ≤ Ahat → qrTransfer c tref eta Ahat = Ahat →
      0 < Ahat ∧ Ahat ≤ c / (1 + c * tref) ∧ (c < 9 / tref → Ahat < lambdaThr tref)))

/-- Statement 2: Single-exponential nonlinear Hawkes QR dynamics (unnumbered Eq. 1,
    Eqs. `(12)-(16)`, Figs. 3 and 5): exact integrability, sign preservation, and sandwich
    bounds for the QR tail integral; general continuity, monotonicity, refractory ceiling,
    and universal fixed-point existence; and rigorous verification of all three Fig. 5B
    canonical models (`c = 5 s^-1, tau = 20 ms, tau_ref = 2 ms`):
    `J = -1` (stable), `J = 1` (fragile/metastable with at least three fixed points), and
    `J = 3` (divergent with no fixed point `<= lambda_thr = 450 s^-1`). -/
def StatementSingleExpQRThreePhaseClassification : Prop :=
  (∀ J tau s : ℝ, 0 < tau →
    MeasureTheory.IntegrableOn (qrGamma (singleExpKernel J tau)) (Set.Ioi s) ∧
    (J < 0 → qrTailIntegral (singleExpKernel J tau) s < 0) ∧
    (J = 0 → qrTailIntegral (singleExpKernel J tau) s = 0) ∧
    (0 < J → 0 < qrTailIntegral (singleExpKernel J tau) s) ∧
    (0 ≤ J →
      J * tau * Real.exp (-s / tau) ≤ qrTailIntegral (singleExpKernel J tau) s ∧
      qrTailIntegral (singleExpKernel J tau) s ≤
        J * tau * Real.exp (-s / tau) * Real.exp (J * Real.exp (-s / tau)))) ∧
  (∀ c J tau tref : ℝ, 0 < c → 0 < tau → 0 < tref →
    ContinuousOn (qrTransfer c tref (singleExpKernel J tau)) (Set.Ici 0) ∧
    (J ≤ 0 → AntitoneOn (qrTransfer c tref (singleExpKernel J tau)) (Set.Ici 0)) ∧
    (0 ≤ J → MonotoneOn (qrTransfer c tref (singleExpKernel J tau)) (Set.Ici 0)) ∧
    (∀ A0 : ℝ, 0 ≤ A0 →
      0 < qrTransfer c tref (singleExpKernel J tau) A0 ∧
      qrTransfer c tref (singleExpKernel J tau) A0 < lambdaMax tref) ∧
    (∃ Ahat : ℝ, 0 < Ahat ∧ Ahat < lambdaMax tref ∧
      qrTransfer c tref (singleExpKernel J tau) Ahat = Ahat)) ∧
  ((∃! Ahat : ℝ, 0 ≤ Ahat ∧
      qrTransfer 5 (1 / 500) (singleExpKernel (-1) (1 / 50)) Ahat = Ahat) ∧
    (∀ Ahat : ℝ, 0 ≤ Ahat →
      qrTransfer 5 (1 / 500) (singleExpKernel (-1) (1 / 50)) Ahat = Ahat →
      0 < Ahat ∧ Ahat < 5 ∧ Ahat < lambdaThr (1 / 500))) ∧
  (∃ A1 A2 A3 : ℝ,
    0 < A1 ∧ A1 < 20 ∧ 20 < A2 ∧ A2 < lambdaThr (1 / 500) ∧
    lambdaThr (1 / 500) < A3 ∧ A3 < lambdaMax (1 / 500) ∧
    qrTransfer 5 (1 / 500) (singleExpKernel 1 (1 / 50)) A1 = A1 ∧
    qrTransfer 5 (1 / 500) (singleExpKernel 1 (1 / 50)) A2 = A2 ∧
    qrTransfer 5 (1 / 500) (singleExpKernel 1 (1 / 50)) A3 = A3) ∧
  ((∀ A0 : ℝ, 0 ≤ A0 → A0 ≤ lambdaThr (1 / 500) →
      A0 < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0) ∧
    (∃ Ahat : ℝ, lambdaThr (1 / 500) < Ahat ∧ Ahat < lambdaMax (1 / 500) ∧
      qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) Ahat = Ahat) ∧
    (∀ Ahat : ℝ, 0 ≤ Ahat →
      qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) Ahat = Ahat →
      lambdaThr (1 / 500) < Ahat ∧ Ahat < lambdaMax (1 / 500)))

/-- Statement 3: Regular spiking limit, finite-`K` intermittent bursting vs permanent tonic
    firing (Eqs. `(20)-(26)`, Fig. 7), and verbatim audit of Erratum 1 (Eq. `(25)` line 2
    off-by-one upper summation limit `K` instead of `K - 1`) and Erratum 2 (text after
    Eq. `(26)` mislabeling the lower threshold `J_a^crit(J_r)` as a "maximum `J_a^max`
    from which on Eq (26) is true"). -/
def StatementRegularSpikingLimitBurstingAndEq25Eq26Errata : Prop :=
  (∀ (c tref x S : ℝ), 0 < c → 0 < tref → tref < x →
    (regMeanISI tref (c * Real.exp S) ≤ x ↔ regThresholdRHS c tref x ≤ S)) ∧
  (∀ (c tref M : ℝ) (S : ℝ → ℝ), 0 < c → 0 < tref →
    (∀ x : ℝ, tref < x → S x ≤ M) →
    ∀ x : ℝ, tref < x → x < tref + c⁻¹ * Real.exp (-M) →
      S x < regThresholdRHS c tref x) ∧
  (∀ (Jr Ja tr ta x : ℝ) (K : ℕ), 0 < tr → 0 < ta → 0 < x →
    regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K = eq25Line3Exact Jr Ja tr ta x K ∧
    eq25Line3Exact Jr Ja tr ta x K = eq25Line4Exact Jr Ja tr ta x K) ∧
  (∀ (Jr Ja tr ta x : ℝ), 0 < tr → 0 < ta → 0 < x →
    Filter.Tendsto (fun K : ℕ => regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K)
      Filter.atTop (nhds (eq26LimitSum Jr Ja tr ta x))) ∧
  (∀ (Jr Ja tr ta x : ℝ) (K : ℕ), 0 < tr → 0 < ta → 0 < x →
    eq25Line2Printed Jr Ja tr ta x K - regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K =
      twoExpKernel Jr Ja tr ta (((K + 1 : ℕ) : ℝ) * x) ∧
    (twoExpKernel Jr Ja tr ta (((K + 1 : ℕ) : ℝ) * x) ≠ 0 →
      eq25Line2Printed Jr Ja tr ta x K ≠ regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K ∧
      eq25Line2Printed Jr Ja tr ta x K ≠ eq25Line4Exact Jr Ja tr ta x K)) ∧
  (eq25Line4Exact 1 0 (1 / 50) (1 / 10) (1 / 450) 0 = 0 ∧
    0 < eq25Line2Printed 1 0 (1 / 50) (1 / 10) (1 / 450) 0 ∧
    eq25Line2Printed 5 (-2) (1 / 50) (1 / 10) (1 / 450) 10 <
      eq25Line4Exact 5 (-2) (1 / 50) (1 / 10) (1 / 450) 10) ∧
  (∀ (c tref Jr Ja tr ta x : ℝ), 0 < c → 0 < tref → tref < x → 0 < tr → 0 < ta →
    (regThresholdRHS c tref x ≤ eq26LimitSum Jr Ja tr ta x ↔
      eq26CritJa c tref Jr tr ta x ≤ Ja) ∧
    IsLeast {j : ℝ | regThresholdRHS c tref x ≤ eq26LimitSum Jr j tr ta x}
      (eq26CritJa c tref Jr tr ta x) ∧
    (¬ ∃ M : ℝ, ∀ j : ℝ, regThresholdRHS c tref x ≤ eq26LimitSum Jr j tr ta x → j ≤ M)) ∧
  (regThresholdRHS 5 (1 / 500) (1 / 450) <
      regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) 3 ∧
    eq26LimitSum 8 (-5 / 2) (1 / 50) (1 / 10) (1 / 450) <
      regThresholdRHS 5 (1 / 500) (1 / 450) ∧
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
      regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) K <
        regThresholdRHS 5 (1 / 500) (1 / 450))

/-- Statement 4: Fragile-model regular-divergence probability product and divergence-time
    upper bound (Eqs. `(17)-(19)`), exact right-censored exponential survival integral and
    MLE derivation with strict global maximality and rate-parameter concavity (Eqs. `(27)-(32)`),
    and verbatim audit of Erratum 3: Eq. `(32)`'s discrete forbidden gap
    `(N T / 2, (N - 1) T)` proving that `T_hat_div = 45000 s` is strictly impossible for
    the paper's `N = 48, T = 1000 s` protocol. -/
def StatementFragileDivergenceRateAndCensoredMLEAudit : Prop :=
  (∀ (K : ℕ) (H : ℕ → ℝ),
    (∀ k : ℕ, 0 ≤ H k) →
    0 ≤ fragileRegProb K H ∧
    fragileRegProb (K + 1) H ≤ fragileRegProb K H ∧
    (0 < K → fragileRegProb K H < 1) ∧
    ((∀ k : ℕ, k < K → 0 < H k) → 0 < fragileRegProb K H) ∧
    (∀ A0 rdiv : ℝ, 0 < A0 → (∀ k : ℕ, k < K → 0 < H k) →
      A0 * fragileRegProb K H ≤ rdiv →
      rdiv⁻¹ ≤ (A0 * fragileRegProb K H)⁻¹)) ∧
  (∀ (eta : ℝ → ℝ) (A0 t t1 : ℝ),
    MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi (t - t1)) →
    ∫ t' in Set.Iio t1, qrGamma eta (t - t') * A0 = A0 * qrTailIntegral eta (t - t1)) ∧
  (∀ (T Tdiv : ℝ), 0 < Tdiv →
    ∫ y in Set.Ioi T, (1 / Tdiv) * Real.exp (-y / Tdiv) = Real.exp (-T / Tdiv)) ∧
  (∀ (N Nc : ℕ) (T : ℝ) (y : Fin (N - Nc) → ℝ),
    Nc < N → 0 < T →
    let sumY := ∑ i : Fin (N - Nc), y i
    0 < (Nc : ℝ) * T + sumY →
    let That := censoredMLEEq32 N Nc T sumY
    0 < That ∧
    (∀ Tdiv : ℝ, 0 < Tdiv →
      censoredLogLikEq28 Nc T y Tdiv = censoredLogLikEq29 N Nc T sumY Tdiv ∧
      HasDerivAt (censoredLogLikEq29 N Nc T sumY) (censoredScoreEq30 N Nc T sumY Tdiv) Tdiv ∧
      (censoredScoreEq30 N Nc T sumY Tdiv = 0 ↔ Tdiv = That)) ∧
    HasDerivAt (censoredScoreEq30 N Nc T sumY)
      (-(((N - Nc : ℕ) : ℝ) / That ^ 2)) That ∧
    (∀ Tdiv : ℝ, 0 < Tdiv → Tdiv ≠ That →
      censoredLogLikEq29 N Nc T sumY Tdiv < censoredLogLikEq29 N Nc T sumY That) ∧
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun r : ℝ => censoredLogLikEq29 N Nc T sumY r⁻¹)) ∧
  (∀ (N Nc : ℕ) (T : ℝ) (y : Fin (N - Nc) → ℝ),
    3 ≤ N → Nc < N → 0 < T →
    (∀ i : Fin (N - Nc), 0 ≤ y i ∧ y i ≤ T) →
    let That := censoredMLEEq32 N Nc T (∑ i : Fin (N - Nc), y i)
    (N - Nc = 1 → ((N - 1 : ℕ) : ℝ) * T ≤ That ∧ That ≤ (N : ℝ) * T) ∧
    (2 ≤ N - Nc → That ≤ (N : ℝ) * T / 2) ∧
    ¬ (((N : ℝ) * T / 2) < That ∧ That < ((N - 1 : ℕ) : ℝ) * T)) ∧
  (∀ (Nc : ℕ) (y : Fin (48 - Nc) → ℝ),
    Nc < 48 → (∀ i : Fin (48 - Nc), 0 ≤ y i ∧ y i ≤ 1000) →
    censoredMLEEq32 48 Nc 1000 (∑ i : Fin (48 - Nc), y i) ≠ 45000)

/-- Statement 5: Discrete-time PP-GLM log-likelihood and L2-penalized cost function
    (Eqs. `(33)-(35)`, Fig. 10): global strict convexity and uniqueness of the regularized
    MLE, exact mean-rate calibration `sum_i lambda_i Delta = sum_i n_i` and L2 score
    equations, zero-spike non-existence boundary vs positive-spike coercivity, feasibility
    of Eq. `(35)`'s clamped non-positive initialization under `c < 9 / tau_ref`, reset-condition
    renewal constant transfer bound, and Fig. 10B predictive power `PP = 2 * AUC - 1`. -/
def StatementRegularizedPPGLMCostConvexityAndStabilization : Prop :=
  (∀ (M p : ℕ) (dt alpha : ℝ) (n : Fin M → ℝ) (X : Fin M → Fin p → ℝ),
    0 < M → 0 < dt → 0 < alpha →
    (∀ (I1 I2 : ℝ) (b1 b2 : Fin p → ℝ) (t : ℝ),
      0 < t → t < 1 → (I1 ≠ I2 ∨ b1 ≠ b2) →
      ppGlmRegCostEq34 dt alpha n X ((1 - t) * I1 + t * I2)
        (fun j => (1 - t) * b1 j + t * b2 j) <
        (1 - t) * ppGlmRegCostEq34 dt alpha n X I1 b1 +
          t * ppGlmRegCostEq34 dt alpha n X I2 b2) ∧
    (∀ (I1 I2 : ℝ) (b1 b2 : Fin p → ℝ),
      (∀ I b, ppGlmRegCostEq34 dt alpha n X I1 b1 ≤ ppGlmRegCostEq34 dt alpha n X I b) →
      (∀ I b, ppGlmRegCostEq34 dt alpha n X I2 b2 ≤ ppGlmRegCostEq34 dt alpha n X I b) →
      I1 = I2 ∧ b1 = b2)) ∧
  (∀ (M p : ℕ) (dt alpha : ℝ) (n : Fin M → ℝ) (X : Fin M → Fin p → ℝ)
      (I0 : ℝ) (beta : Fin p → ℝ),
    0 < dt →
    HasDerivAt (fun I : ℝ => ppGlmRegCostEq34 dt alpha n X I beta)
      (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i)) I0 ∧
    ((∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i)) = 0 ↔
      ∑ i : Fin M, Real.exp (ppGlmLinearPred (X i) I0 beta) * dt = ∑ i : Fin M, n i) ∧
    (∀ j : Fin p,
      HasDerivAt (fun v : ℝ => ppGlmRegCostEq34 dt alpha n X I0 (Function.update beta j v))
        ((∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i) * X i j) +
          2 * alpha * beta j) (beta j))) ∧
  (∀ (M p : ℕ) (dt alpha : ℝ) (X : Fin M → Fin p → ℝ),
    0 < M → 0 < dt → 0 < alpha →
    (∀ (I0 : ℝ) (beta : Fin p → ℝ), 0 < ppGlmRegCostEq34 dt alpha (fun _ => 0) X I0 beta) ∧
    (∀ eps : ℝ, 0 < eps → ∃ I0 : ℝ, ppGlmRegCostEq34 dt alpha (fun _ => 0) X I0 (fun _ => 0) < eps)) ∧
  (∀ (M p : ℕ) (dt alpha : ℝ) (n : Fin M → ℝ) (X : Fin M → Fin p → ℝ),
    0 < M → 0 < dt → 0 < alpha →
    (∀ i : Fin M, 0 ≤ n i) → 0 < ∑ i : Fin M, n i →
    ∀ K : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ (I0 : ℝ) (beta : Fin p → ℝ),
        R ≤ |I0| + ∑ j : Fin p, |beta j| →
        K ≤ ppGlmRegCostEq34 dt alpha n X I0 beta) ∧
  (∀ (p : ℕ) (I0 tref : ℝ) (beta : Fin p → ℝ) (B : Fin p → ℝ → ℝ),
    0 < tref → Real.exp I0 < 9 / tref →
    (∀ j : Fin p, ContinuousOn (B j) (Set.Ici tref)) →
    (∀ j : Fin p, ∃ Mj : ℝ, ∀ s : ℝ, tref ≤ s → 0 ≤ B j s ∧ B j s ≤ Mj) →
    (∀ j : Fin p, MeasureTheory.IntegrableOn (B j) (Set.Ioi tref)) →
    let etaInit := basisKernel (clampedInitBeta beta) B
    (∀ s : ℝ, tref ≤ s → etaInit s ≤ 0) ∧
    (∃! Ahat : ℝ, 0 ≤ Ahat ∧ qrTransfer (Real.exp I0) tref etaInit Ahat = Ahat) ∧
    (∀ Ahat : ℝ, 0 ≤ Ahat → qrTransfer (Real.exp I0) tref etaInit Ahat = Ahat →
      0 < Ahat ∧ Ahat < lambdaThr tref)) ∧
  (∀ (c tref : ℝ) (eta : ℝ → ℝ) (B : ℝ),
    0 < c → 0 < tref → 0 ≤ B →
    ContinuousOn eta (Set.Ici tref) →
    (∀ s : ℝ, tref ≤ s → |eta s| ≤ B) →
    0 < qrTransfer c tref eta 0 ∧ qrTransfer c tref eta 0 < lambdaMax tref) ∧
  (∀ auc : ℝ, 0 ≤ auc → auc ≤ 1 →
    -1 ≤ predictivePower auc ∧ predictivePower auc ≤ 1 ∧
    (predictivePower auc = 0 ↔ auc = 1 / 2) ∧
    (predictivePower auc = 1 ↔ auc = 1))

theorem nonvacuous :
    ∃ (c tref tau Jr Ja : ℝ),
      0 < c ∧ 0 < tref ∧ 0 < tau ∧ 0 < Jr ∧ Ja < 0 ∧
      lambdaMax tref = 500 ∧
      lambdaThr tref = 450 ∧
      qrTransfer c tref (fun _ => 0) 0 = 500 / 101 ∧
      censoredMLEEq32 48 47 1000 500 = 47500 ∧
      predictivePower 1 = 1 := by
  refine ⟨5, 1 / 500, 1 / 50, 8, -5 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lambdaMax; norm_num
  · unfold lambdaThr lambdaMax; norm_num
  · have hzero : qrTailIntegral (fun _ => 0) = fun _ => 0 := by
      funext s; simp [qrTailIntegral, qrGamma]
    have hcif : qrCIF 5 (fun _ => 0) 0 = fun _ => 5 := by
      funext u; simp [qrCIF, hzero]
    have hsurv : ∀ u : ℝ, (1 / 500 : ℝ) < u →
        qrSurvivor 5 (1 / 500) (fun _ => 0) 0 u = Real.exp (-5 * (u - 1 / 500)) := by
      intro u hu
      have hnot : ¬ u ≤ (1 / 500 : ℝ) := not_le.mpr hu
      simp only [qrSurvivor, survivorFromHazard, hnot, ↓reduceIte, hcif,
        intervalIntegral.integral_const, smul_eq_mul]
      congr 1; ring
    have hint : ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (fun _ => 0) 0 u = 1 / 5 := by
      have heq : Set.EqOn (qrSurvivor 5 (1 / 500) (fun _ => 0) 0)
          (fun u => Real.exp (-5 * (u - 1 / 500))) (Set.Ioi (1 / 500 : ℝ)) :=
        fun u hu => hsurv u hu
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq]
      have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -(1 / 5 : ℝ) * Real.exp (-5 * (u - 1 / 500)))
          (Real.exp (-5 * (x - 1 / 500))) x := fun x =>
        (((Real.hasDerivAt_exp (-5 * (x - 1 / 500))).comp x
          (((hasDerivAt_id' x).sub_const (1 / 500 : ℝ)).const_mul (-5))).const_mul
          (-(1 / 5 : ℝ))).congr_deriv (by ring)
      have htend : Filter.Tendsto (fun u : ℝ => -(1 / 5 : ℝ) * Real.exp (-5 * (u - 1 / 500)))
          Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun u : ℝ => -5 * (u - 1 / 500)) Filter.atTop Filter.atBot :=
          (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -(1 / 500 : ℝ)))).const_mul_atTop_of_neg
            (by norm_num : (-5 : ℝ) < 0)
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(1 / 5 : ℝ))
      have hint0 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ => hderiv x)
        (by
          have h : MeasureTheory.IntegrableOn
              (fun u : ℝ => Real.exp (5 * (1 / 500 : ℝ)) * Real.exp (-5 * u))
              (Set.Ioi (1 / 500 : ℝ)) :=
            (integrableOn_exp_mul_Ioi (a := (-5 : ℝ)) (by norm_num) (1 / 500 : ℝ)).const_mul
              (Real.exp (5 * (1 / 500 : ℝ)))
          refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
          dsimp only; rw [← Real.exp_add]; congr 1; ring)
        htend
      simpa [sub_self, Real.exp_zero] using hint0
    rw [qrTransfer, hint]
    norm_num
  · unfold censoredMLEEq32; norm_num
  · unfold predictivePower; norm_num

end BioProblems.NonlinearHawkesSpikingStability
