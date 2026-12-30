import Mathlib

/-!
# The Response of a Classical Hodgkin-Huxley Neuron to an Inhibitory Input Pulse

Formal specification for Christoph Börgers, Martin Krupa, and Stan Gielen (2010),
*Journal of Computational Neuroscience* 28(3): 509-526
(DOI:10.1007/s10827-010-0233-8, PMC2880705, PMID:20387110).

Encodes the mathematical models, display equations `(1)-(28)` and unnumbered equations
`(Equa)-(Equl)`, and bifurcation/synchronization mechanisms from the paper, together with
a verbatim audit of the published Wang-Buzsáki I-cell equations:
1. Type I theta neuron (`Eqs. (1)-(3), (25)-(28)`, `Equa`, `Equh-Equl`): saddle-node
   bifurcation on an invariant cycle, exact double-angle fixed points, exact tangent-half-angle
   solution and firing period `T = pi / sqrt(I)`, exact inhibitory quasi-steady-state
   lifetime `t_SN = tau_i ln(g / I)` and initial contraction rate `2 sqrt(g - I)`, exact
   closed-form integrated contraction exponent
   `Lambda_exact = 4 tau_i (sqrt(g - I) - sqrt(I) arctan(sqrt((g - I) / I)))`,
   and sharp universal overestimation theorem `(3 / 2) Lambda_exact < tau_i / tau_0`
   explaining the empirical tight-synchronization threshold `tau_i >= 6 tau_0` (`Eq. (26)`).
2. Classical Hodgkin-Huxley 4D conductance-based neuron and Ermentrout-Kopell synapse
   (`Eqs. (4)-(16), (18)`, `Equd-Equf`): removable-singularity extension, strict positivity
   and monotonicity of all six rate functions (`alpha_m, beta_m, alpha_h, beta_h, alpha_n,
   beta_n`) and steady-state gates (`m_inf, h_inf, n_inf`), exact logistic equivalence and
   positive invariance of the synaptic gating ODE (`ds/dt = rho(V)(1 - s)/tau_R - s/tau_D`),
   and exact positively invariant voltage-gating trapping box `[V_lo, V_hi] x [0, 1]^3`
   under arbitrary conductance inhibition `g s(t) (V_syn - V)`.
3. Exact 4x4 arrowhead Jacobian spectral theory, Routh-Hurwitz Hopf criterion, and
   shunting vs. hyperpolarizing inhibition (`Eqs. (4)-(15)`, Table 1, Section 3.5):
   exact characteristic polynomial, negative trace, steady-state `I-V` slope determinant
   identity `det(J(g)) = (r_1 r_2 r_3 / C) (I_steady'(V) + g)` ruling out saddle-node
   bifurcations whenever `I_steady'(V) > 0`, exact quartic Hurwitz factorization
   `H_3 = 2 u (p + q) ((p + u)^2 + omega^2) ((q + u)^2 + omega^2)` characterizing Hopf
   stability bi-implicatively, pure-shunting equilibrium pinning at `V_syn = V_eq`, and
   universal high-conductance shunting stabilization via the exact cubic leading coefficient
   `(r_1 + r_2)(r_1 + r_3)(r_2 + r_3) > 0`.
4. Slow passage through a Hopf bifurcation under exponentially decaying inhibition
   (`Eqs. (15)-(16)`, Sections 3.6-3.7 & 4.2, Baer-Erneux-Rinzel delay effect):
   exact closed-form complex-focus amplitude ODE `dr/dt = (mu_0 - kappa g e^{-t/tau_i}) r`,
   exponential spiral contraction depth `mu_0 tau_i (rho - 1 - ln rho)` strictly increasing
   in both `g` and `tau_i`, unique Baer-Erneux-Rinzel exit time `t_buf > t_H` obeying
   `tau_i (rho - 1) < t_buf < tau_i rho` (linear post-Hopf delay vs. logarithmic `t_H`),
   exponentially tiny remaining inhibition at escape, and universal positive lower bound
   `delta / mu_0 < t_1 - t_2` on escape-time spread (with near-Hopf amplification
   `delta / (eps mu_0)`), proving why stronger or slower inhibition breaks Type II synchrony.
5. Wang-Buzsáki I-cell model (`Eqs. (6)-(7), (19)-(24)`, `Equc`, Section 2.6), verbatim
   published erratum audit of the omitted `Q_10` temperature factor `phi = 5`, and E/I
   network conductance/heterogeneity laws (`Eqs. (17)-(18)`): exact `phi`-invariance of
   equilibria and saddle-node condition `det(J_WB(phi)) = phi^2 det(J_WB(1))` alongside
   the exact 5x gating-rate slowdown and trace shift `4 (r_h + r_n) > 0` produced by the
   printed `phi = 1` equations, plus all-to-all conductance bounds and Gaussian drive
   threshold crossing in `Eq. (17)`.
-/

namespace BioProblems.HodgkinHuxleyInhibitoryPulse

/-! ## Section 1: Type I theta neuron definitions (Eqs. `(1)-(3)`, `(25)-(28)`) -/

/-- Theta neuron vector field `dtheta/dt = 1 - cos(theta) + I * (1 + cos(theta))` (Eq. `(1)`). -/
noncomputable def thetaFlow (I theta : ℝ) : ℝ :=
  1 - Real.cos theta + I * (1 + Real.cos theta)

/-- Derivative of `thetaFlow I` with respect to `theta`: `(1 - I) * sin(theta)`. -/
noncomputable def thetaFlowDeriv (I theta : ℝ) : ℝ :=
  (1 - I) * Real.sin theta

/-- Stable fixed point `theta_0^- = -arccos((1 + I) / (1 - I))` for `I < 0` (Eq. `(2)`). -/
noncomputable def thetaFPNeg (I : ℝ) : ℝ :=
  -Real.arccos ((1 + I) / (1 - I))

/-- Unstable fixed point `theta_0^+ = +arccos((1 + I) / (1 - I))` for `I < 0` (Eq. `(2)`). -/
noncomputable def thetaFPPos (I : ℝ) : ℝ :=
  Real.arccos ((1 + I) / (1 - I))

/-- Exact uninhibited firing period `T = pi / sqrt(I)` for `I > 0` (unnumbered `Equa`). -/
noncomputable def thetaPeriod (I : ℝ) : ℝ :=
  Real.pi / Real.sqrt I

/-- Exact trajectory `theta(t) = 2 * arctan(sqrt(I) * tan(sqrt(I) * t))` solving Eq. `(1)`
    for `I > 0` on `(-T/2, T/2)`. -/
noncomputable def thetaSol (I t : ℝ) : ℝ :=
  2 * Real.arctan (Real.sqrt I * Real.tan (Real.sqrt I * t))

/-- Decaying inhibitory input drive `J(t) = I - g * exp(-(t - t_star) / tau_i)` for `t >= t_star`
    (Eqs. `(3)`, `(25)`). -/
noncomputable def thetaInhDrive (I g tau_i t_star t : ℝ) : ℝ :=
  I - g * Real.exp (-(t - t_star) / tau_i)

/-- Quasi-steady-state lifetime `t_SN = tau_i * ln(g / I)` (unnumbered `Equk`). -/
noncomputable def thetaQSSLifetime (I g tau_i : ℝ) : ℝ :=
  tau_i * Real.log (g / I)

/-- Paper's characteristic time constant `tau_0 = 1 / (2 * sqrt(g - I) * ln(g / I))` (Eq. `(28)`). -/
noncomputable def thetaTau0 (I g : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (g - I) * Real.log (g / I))

/-- Paper's constant-rate contraction proxy `tau_i / tau_0 = 2 * tau_i * sqrt(g - I) * ln(g / I)`
    (Eqs. `(26)-(28)`, `Equl`). -/
noncomputable def thetaProxyContraction (I g tau_i : ℝ) : ℝ :=
  tau_i / thetaTau0 I g

/-- Exact integrated contraction exponent
    `int_0^{tau_i ln(g/I)} 2 sqrt(g e^{-s/tau_i} - I) ds = 4 tau_i (sqrt(g - I) - sqrt(I) arctan(sqrt((g - I)/I)))`
    along the decaying quasi-steady state of Eq. `(25)`. -/
noncomputable def thetaExactContraction (I g tau_i : ℝ) : ℝ :=
  4 * tau_i * (Real.sqrt (g - I) - Real.sqrt I * Real.arctan (Real.sqrt ((g - I) / I)))

/-- Exact antiderivative of the instantaneous contraction rate `2 sqrt(g e^{-s/tau_i} - I)`
    along the decaying quasi-steady state on `[0, tau_i ln(g / I)]`. -/
noncomputable def thetaContractionAntideriv (I g tau_i s : ℝ) : ℝ :=
  -4 * tau_i *
    (Real.sqrt (g * Real.exp (-s / tau_i) - I) -
      Real.sqrt I * Real.arctan (Real.sqrt ((g * Real.exp (-s / tau_i) - I) / I)))

/-! ## Section 2: Classical Hodgkin-Huxley & synaptic gating definitions (Eqs. `(4)-(16)`) -/

/-- Removable-singularity kernel `phi(x) = x / (1 - exp(-x))` extended continuously by `phi(0) = 1`,
    governing `alpha_m` and `alpha_n` in both Hodgkin-Huxley and Wang-Buzsáki models. -/
noncomputable def phiExpm1 (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (1 - Real.exp (-x))

/-- Classical Hodgkin-Huxley parameter record (Section 2.4). -/
structure HHParams where
  C : ℝ
  gNa : ℝ
  gK : ℝ
  gL : ℝ
  VNa : ℝ
  VK : ℝ
  VL : ℝ

/-- Paper's classical Hodgkin-Huxley squid giant axon parameters (Section 2.4, shifted so
    `V_rest approx -70 mV`). -/
noncomputable def classicalHHParams : HHParams where
  C := 1
  gNa := 120
  gK := 36
  gL := 3 / 10
  VNa := 45
  VK := -82
  VL := -(59387 / 1000)

/-- Classical HH `alpha_m(V) = ((V + 45)/10) / (1 - exp(-(V + 45)/10))` (Eq. `(8)`). -/
noncomputable def hhAlphaM (V : ℝ) : ℝ := phiExpm1 ((V + 45) / 10)

/-- Classical HH `beta_m(V) = 4 exp(-(V + 70)/18)` (Eq. `(9)`). -/
noncomputable def hhBetaM (V : ℝ) : ℝ := 4 * Real.exp (-(V + 70) / 18)

/-- Classical HH `alpha_h(V) = 0.07 exp(-(V + 70)/20)` (Eq. `(10)`). -/
noncomputable def hhAlphaH (V : ℝ) : ℝ := (7 / 100 : ℝ) * Real.exp (-(V + 70) / 20)

/-- Classical HH `beta_h(V) = 1 / (1 + exp(-(V + 40)/10))` (Eq. `(11)`). -/
noncomputable def hhBetaH (V : ℝ) : ℝ := 1 / (1 + Real.exp (-(V + 40) / 10))

/-- Classical HH `alpha_n(V) = ((V + 60)/100) / (1 - exp(-(V + 60)/10))` (Eq. `(12)`). -/
noncomputable def hhAlphaN (V : ℝ) : ℝ := (1 / 10 : ℝ) * phiExpm1 ((V + 60) / 10)

/-- Classical HH `beta_n(V) = 0.125 exp(-(V + 70)/80)` (Eq. `(13)`). -/
noncomputable def hhBetaN (V : ℝ) : ℝ := (1 / 8 : ℝ) * Real.exp (-(V + 70) / 80)

/-- Steady-state gating variable `x_inf = alpha / (alpha + beta)`. -/
noncomputable def gateInf (alpha beta : ℝ) : ℝ := alpha / (alpha + beta)

/-- First-order gating kinetics `dx/dt = alpha (1 - x) - beta x` (Eqs. `(5)-(7)`). -/
def gateDot (alpha beta x : ℝ) : ℝ := alpha * (1 - x) - beta * x

/-- Classical HH ionic current `g_Na m^3 h (V_Na - V) + g_K n^4 (V_K - V) + g_L (V_L - V)`. -/
def hhIonicCurrent (p : HHParams) (V m h n : ℝ) : ℝ :=
  p.gNa * m ^ 3 * h * (p.VNa - V) + p.gK * n ^ 4 * (p.VK - V) + p.gL * (p.VL - V)

/-- Conductance-based membrane potential ODE `dV/dt = (I_ionic + I + g * s * (V_syn - V)) / C`
    (Eqs. `(4)`, `(15)`, `(16)`). -/
noncomputable def hhVDot (p : HHParams) (I g s Vsyn V m h n : ℝ) : ℝ :=
  (hhIonicCurrent p V m h n + I + g * s * (Vsyn - V)) / p.C

/-- Ermentrout-Kopell smoothed Heaviside function `rho(V) = (1 + tanh(V / 4)) / 2`
    (unnumbered `Eque`). -/
noncomputable def rhoSmooth (V : ℝ) : ℝ :=
  (1 + Real.tanh (V / 4)) / 2

/-- Synaptic gating ODE `ds/dt = rho(V) (1 - s) / tau_R - s / tau_D` (unnumbered `Equd`). -/
noncomputable def synGateDot (tauR tauD V s : ℝ) : ℝ :=
  rhoSmooth V * (1 - s) / tauR - s / tauD

/-- Synaptic gating steady state `s_inf(V) = (rho(V)/tau_R) / (rho(V)/tau_R + 1/tau_D)`. -/
noncomputable def synGateInf (tauR tauD V : ℝ) : ℝ :=
  (rhoSmooth V / tauR) / (rhoSmooth V / tauR + 1 / tauD)

/-! ## Section 3: 4x4 Arrowhead Jacobian & Routh-Hurwitz Hopf definitions -/

/-- General 4x4 arrowhead Jacobian of a conductance-based HH equilibrium `(V, m, h, n)`. -/
def arrowhead4 (a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-a0,  b1,  b2,  b3;
      c1, -r1,   0,   0;
      c2,   0, -r2,   0;
      c3,   0,   0, -r3]

/-- Quartic characteristic polynomial coefficients `(c3, c2, c1, c0)` of `arrowhead4`:
    `det(lam I - J) = lam^4 + c3 lam^3 + c2 lam^2 + c1 lam + c0`. -/
def charC3 (a0 r1 r2 r3 : ℝ) : ℝ :=
  a0 + r1 + r2 + r3

def charC2 (a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 : ℝ) : ℝ :=
  a0 * (r1 + r2 + r3) + (r1 * r2 + r1 * r3 + r2 * r3) - (b1 * c1 + b2 * c2 + b3 * c3)

def charC1 (a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 : ℝ) : ℝ :=
  a0 * (r1 * r2 + r1 * r3 + r2 * r3) + r1 * r2 * r3 -
    (b1 * c1 * (r2 + r3) + b2 * c2 * (r1 + r3) + b3 * c3 * (r1 + r2))

def charC0 (a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 : ℝ) : ℝ :=
  a0 * r1 * r2 * r3 - (b1 * c1 * r2 * r3 + b2 * c2 * r1 * r3 + b3 * c3 * r1 * r2)

/-- Third Routh-Hurwitz determinant `H_3 = c3 * c2 * c1 - c1^2 - c3^2 * c0` for a monic
    quartic `lam^4 + c3 lam^3 + c2 lam^2 + c1 lam + c0`. -/
def hurwitzH3 (c3 c2 c1 c0 : ℝ) : ℝ :=
  c3 * c2 * c1 - c1 ^ 2 - c3 ^ 2 * c0

/-! ## Section 4: Slow passage through a Hopf bifurcation (Baer-Erneux-Rinzel delay) -/

/-- Exact log-amplitude exponent `Phi(t) = mu_0 * t - kappa * g * tau_i * (1 - exp(-t / tau_i))`
    solving `dr/dt = (mu_0 - kappa * g * exp(-t / tau_i)) * r` with `r(0) = r_0`. -/
noncomputable def hopfLogAmp (mu0 kappa g tau_i t : ℝ) : ℝ :=
  mu0 * t - kappa * g * tau_i * (1 - Real.exp (-t / tau_i))

/-- Hopf crossing time `t_H = tau_i * ln(kappa * g / mu_0)` at which the focus switches from
    attracting (`mu(t) < 0`) to repelling (`mu(t) > 0`). -/
noncomputable def hopfCrossTime (mu0 kappa g tau_i : ℝ) : ℝ :=
  tau_i * Real.log (kappa * g / mu0)

/-- Maximum spiral contraction depth `D = mu_0 * tau_i * (rho - 1 - ln(rho))` attained at `t_H`,
    where `rho = kappa * g / mu_0 > 1`. -/
noncomputable def hopfTrapDepth (mu0 kappa g tau_i : ℝ) : ℝ :=
  mu0 * tau_i * (kappa * g / mu0 - 1 - Real.log (kappa * g / mu0))

/-! ## Section 5: Wang-Buzsáki I-cell model & `phi = 5` temperature-factor audit -/

/-- Paper's Wang-Buzsáki I-cell parameters (Section 2.6). -/
noncomputable def wangBuzsakiParams : HHParams where
  C := 1
  gNa := 35
  gK := 9
  gL := 1 / 10
  VNa := 55
  VK := -90
  VL := -65

/-- Wang-Buzsáki `alpha_m(V) = 0.1 (V + 35) / (1 - exp(-(V + 35)/10))` (Eq. `(19)`). -/
noncomputable def wbAlphaM (V : ℝ) : ℝ := phiExpm1 ((V + 35) / 10)

/-- Wang-Buzsáki `beta_m(V) = 4 exp(-(V + 60)/18)` (Eq. `(20)`). -/
noncomputable def wbBetaM (V : ℝ) : ℝ := 4 * Real.exp (-(V + 60) / 18)

/-- Wang-Buzsáki `alpha_h(V) = 0.07 exp(-(V + 58)/20)` (Eq. `(21)`). -/
noncomputable def wbAlphaH (V : ℝ) : ℝ := (7 / 100 : ℝ) * Real.exp (-(V + 58) / 20)

/-- Wang-Buzsáki `beta_h(V) = 1 / (exp(-0.1 (V + 28)) + 1)` (Eq. `(22)`). -/
noncomputable def wbBetaH (V : ℝ) : ℝ := 1 / (Real.exp (-(1 / 10 : ℝ) * (V + 28)) + 1)

/-- Wang-Buzsáki `alpha_n(V) = 0.01 (V + 34) / (1 - exp(-0.1 (V + 34)))` (Eq. `(23)`). -/
noncomputable def wbAlphaN (V : ℝ) : ℝ := (1 / 10 : ℝ) * phiExpm1 ((V + 34) / 10)

/-- Wang-Buzsáki `beta_n(V) = 0.125 exp(-(V + 44)/80)` (Eq. `(24)`). -/
noncomputable def wbBetaN (V : ℝ) : ℝ := (1 / 8 : ℝ) * Real.exp (-(V + 44) / 80)

/-- `phi`-scaled Wang-Buzsáki gating time constants `tau_h(phi, V) = 1 / (phi * (alpha_h + beta_h))`
    and `tau_n(phi, V) = 1 / (phi * (alpha_n + beta_n))`. Canonical Wang & Buzsáki (1996) uses
    `phi = 5`; Section 2.6 verbatim omits `phi` (giving `phi = 1`). -/
noncomputable def wbTauH (phi V : ℝ) : ℝ := 1 / (phi * (wbAlphaH V + wbBetaH V))

noncomputable def wbTauN (phi V : ℝ) : ℝ := 1 / (phi * (wbAlphaN V + wbBetaN V))

/-- General 3x3 arrowhead Jacobian of the `phi`-scaled Wang-Buzsáki neuron `(V, h, n)` with
    instantaneous `m = m_inf(V)`. -/
def wbJacobian3 (phi a0 bh bn ch cn rh rn : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-a0,       bh,       bn;
      phi * ch, -phi * rh, 0;
      phi * cn,  0,       -phi * rn]

/-- Heterogeneous E-cell external drive `I_{e,j} = (1 + 0.2 X_j) I_e` (Eq. `(17)`). -/
noncomputable def hetDrive (Ie X : ℝ) : ℝ := (1 + (1 / 5 : ℝ) * X) * Ie

/-! ## The 5 Formal Statements -/

/-- Statement 1: Type I theta neuron saddle-node bifurcation, exact double-angle fixed points
    (Eq. `(2)`), exact tangent-half-angle ODE solution and period `T = pi / sqrt(I)` (`Equa`),
    inhibitory quasi-steady-state lifetime & contraction rate (`Equh-Equk`), exact closed-form
    integrated contraction via FTC, sharp universal overestimation `(3/2) Lambda_exact < tau_i/tau_0`,
    and Fig. 1 tight-synchronization verification (`I = 0.1, g = 0.25, tau_i = 10`). -/
def StatementThetaNeuronSaddleNodeAndExactContraction : Prop :=
  (∀ I : ℝ, I < 0 →
    thetaFlow I (thetaFPNeg I) = 0 ∧
    thetaFlow I (thetaFPPos I) = 0 ∧
    thetaFPPos I = 2 * Real.arccos (1 / Real.sqrt (1 - I)) ∧
    thetaFlowDeriv I (thetaFPNeg I) = -2 * Real.sqrt (-I) ∧
    thetaFlowDeriv I (thetaFPPos I) = 2 * Real.sqrt (-I) ∧
    thetaFlowDeriv I (thetaFPNeg I) < 0 ∧
    0 < thetaFlowDeriv I (thetaFPPos I)) ∧
  ((∀ theta : ℝ, 0 ≤ thetaFlow 0 theta) ∧
    thetaFlow 0 0 = 0 ∧ thetaFlowDeriv 0 0 = 0) ∧
  (∀ I : ℝ, 0 < I →
    (∀ theta : ℝ, 0 < thetaFlow I theta) ∧
    (∀ t : ℝ, -(thetaPeriod I / 2) < t → t < thetaPeriod I / 2 →
      HasDerivAt (thetaSol I) (thetaFlow I (thetaSol I t)) t) ∧
    Filter.Tendsto (thetaSol I) (nhdsWithin (thetaPeriod I / 2) (Set.Iio (thetaPeriod I / 2)))
      (nhds Real.pi) ∧
    Filter.Tendsto (thetaSol I) (nhdsWithin (-(thetaPeriod I / 2)) (Set.Ioi (-(thetaPeriod I / 2))))
      (nhds (-Real.pi))) ∧
  (∀ I g tau_i t_star t : ℝ, 0 < I → I < g → 0 < tau_i →
    (I < g * Real.exp (-(t - t_star) / tau_i) ↔ t - t_star < thetaQSSLifetime I g tau_i) ∧
    -thetaFlowDeriv (I - g) (thetaFPNeg (I - g)) = 2 * Real.sqrt (g - I)) ∧
  (∀ I g tau_i : ℝ, 0 < I → I < g → 0 < tau_i →
    (∀ s : ℝ, 0 ≤ s → s < thetaQSSLifetime I g tau_i →
      HasDerivAt (thetaContractionAntideriv I g tau_i)
        (2 * Real.sqrt (g * Real.exp (-s / tau_i) - I)) s) ∧
    thetaContractionAntideriv I g tau_i (thetaQSSLifetime I g tau_i) -
      thetaContractionAntideriv I g tau_i 0 = thetaExactContraction I g tau_i ∧
    0 < thetaExactContraction I g tau_i ∧
    thetaExactContraction I g tau_i < 4 * tau_i * Real.sqrt (g - I) ∧
    (3 / 2 : ℝ) * thetaExactContraction I g tau_i < thetaProxyContraction I g tau_i) ∧
  (6 * thetaTau0 (1 / 10) (1 / 4) ≤ 10)

/-- Statement 2: Classical Hodgkin-Huxley well-posedness and trapping region (Eqs. `(4)-(16)`,
    `(18)`, `Equd-Equf`): removable-singularity extension, strict positivity and monotonicity
    of all six rate functions and steady-state gates, inward-pointing `[0, 1]^3` gating flow,
    exact logistic identity and `[0, 1]` invariance of the Ermentrout-Kopell synaptic gate,
    and exact positively invariant voltage trapping interval under arbitrary conductance
    inhibition. -/
def StatementHodgkinHuxleyWellPosednessAndTrappingRegion : Prop :=
  ((∀ x : ℝ, 0 < phiExpm1 x) ∧
   phiExpm1 0 = 1 ∧
   Filter.Tendsto phiExpm1 (nhds 0) (nhds 1) ∧
   StrictMono phiExpm1) ∧
  (∀ V : ℝ,
    0 < hhAlphaM V ∧ 0 < hhBetaM V ∧
    0 < hhAlphaH V ∧ 0 < hhBetaH V ∧
    0 < hhAlphaN V ∧ 0 < hhBetaN V ∧
    0 < gateInf (hhAlphaM V) (hhBetaM V) ∧ gateInf (hhAlphaM V) (hhBetaM V) < 1 ∧
    0 < gateInf (hhAlphaH V) (hhBetaH V) ∧ gateInf (hhAlphaH V) (hhBetaH V) < 1 ∧
    0 < gateInf (hhAlphaN V) (hhBetaN V) ∧ gateInf (hhAlphaN V) (hhBetaN V) < 1 ∧
    0 < gateDot (hhAlphaM V) (hhBetaM V) 0 ∧ gateDot (hhAlphaM V) (hhBetaM V) 1 < 0 ∧
    0 < gateDot (hhAlphaH V) (hhBetaH V) 0 ∧ gateDot (hhAlphaH V) (hhBetaH V) 1 < 0 ∧
    0 < gateDot (hhAlphaN V) (hhBetaN V) 0 ∧ gateDot (hhAlphaN V) (hhBetaN V) 1 < 0) ∧
  (hhAlphaM (-45) = 1 ∧ hhAlphaN (-60) = 1 / 10 ∧
   StrictMono (fun V => gateInf (hhAlphaM V) (hhBetaM V)) ∧
   StrictAnti (fun V => gateInf (hhAlphaH V) (hhBetaH V)) ∧
   StrictMono (fun V => gateInf (hhAlphaN V) (hhBetaN V))) ∧
  ((∀ V : ℝ, rhoSmooth V = 1 / (1 + Real.exp (-(V / 2))) ∧
      0 < rhoSmooth V ∧ rhoSmooth V < 1 ∧ rhoSmooth (-V) = 1 - rhoSmooth V) ∧
   rhoSmooth 0 = 1 / 2 ∧ StrictMono rhoSmooth ∧
   (∀ tauR tauD V s : ℝ, 0 < tauR → 0 < tauD →
      0 < synGateDot tauR tauD V 0 ∧ synGateDot tauR tauD V 1 < 0 ∧
      0 < synGateInf tauR tauD V ∧ synGateInf tauR tauD V < tauD / (tauR + tauD) ∧
      synGateDot tauR tauD V s =
        -(rhoSmooth V / tauR + 1 / tauD) * (s - synGateInf tauR tauD V))) ∧
  (∀ (p : HHParams) (I g s Vsyn V m h n : ℝ),
    0 < p.C → 0 < p.gNa → 0 < p.gK → 0 < p.gL →
    0 ≤ g → 0 ≤ s → s ≤ 1 →
    0 ≤ m → m ≤ 1 → 0 ≤ h → h ≤ 1 → 0 ≤ n → n ≤ 1 →
    let Vlo := min (min p.VNa p.VK) (min p.VL Vsyn)
    let Vhi := max (max p.VNa p.VK) (max p.VL Vsyn)
    (V < Vlo + min I 0 / p.gL → 0 < hhVDot p I g s Vsyn V m h n) ∧
    (Vhi + max I 0 / p.gL < V → hhVDot p I g s Vsyn V m h n < 0)) ∧
  (∀ g s V m h n : ℝ,
    0 ≤ g → 0 ≤ s → s ≤ 1 →
    0 ≤ m → m ≤ 1 → 0 ≤ h → h ≤ 1 → 0 ≤ n → n ≤ 1 →
    (V < -82 → 0 < hhVDot classicalHHParams 12 g s (-80) V m h n) ∧
    (85 < V → hhVDot classicalHHParams 12 g s (-80) V m h n < 0) ∧
    (V < -82 → 0 < hhVDot classicalHHParams 12 g s (-65) V m h n) ∧
    (85 < V → hhVDot classicalHHParams 12 g s (-65) V m h n < 0))

/-- Statement 3: Exact 4x4 arrowhead Jacobian characteristic polynomial, steady-state `I-V`
    slope determinant identity (ruling out saddle-node bifurcations when `I_steady'(V) > 0`),
    exact quartic Routh-Hurwitz Hopf factorization & bi-implicative stability criterion,
    pure-shunting equilibrium pinning, and universal high-conductance shunting stabilization
    with exact cubic leading coefficient `(r1 + r2)(r1 + r3)(r2 + r3) > 0`. -/
def StatementArrowheadJacobianHopfAndShuntingStabilization : Prop :=
  (∀ a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 lam : ℝ,
    let J := arrowhead4 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3
    J.trace = -(a0 + r1 + r2 + r3) ∧
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J).det =
      (lam + a0) * (lam + r1) * (lam + r2) * (lam + r3) -
        b1 * c1 * (lam + r2) * (lam + r3) -
        b2 * c2 * (lam + r1) * (lam + r3) -
        b3 * c3 * (lam + r1) * (lam + r2) ∧
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J).det =
      lam ^ 4 + charC3 a0 r1 r2 r3 * lam ^ 3 +
        charC2 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 * lam ^ 2 +
        charC1 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 * lam +
        charC0 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 ∧
    J.det = charC0 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3) ∧
  (∀ a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 C g : ℝ,
    0 < r1 → 0 < r2 → 0 < r3 → 0 < C → 0 ≤ g →
    let Islope := C * (a0 - b1 * c1 / r1 - b2 * c2 / r2 - b3 * c3 / r3)
    (arrowhead4 (a0 + g / C) b1 b2 b3 c1 c2 c3 r1 r2 r3).det =
      (r1 * r2 * r3 / C) * (Islope + g) ∧
    (0 < Islope → 0 < (arrowhead4 (a0 + g / C) b1 b2 b3 c1 c2 c3 r1 r2 r3).det)) ∧
  (∀ c3 c2 c1 c0 : ℝ, 0 < c3 → 0 < c1 → hurwitzH3 c3 c2 c1 c0 = 0 →
    let om2 := c1 / c3
    0 < om2 ∧
    ∀ lam : ℝ,
      lam ^ 4 + c3 * lam ^ 3 + c2 * lam ^ 2 + c1 * lam + c0 =
        (lam ^ 2 + om2) * (lam ^ 2 + c3 * lam + (c2 - om2))) ∧
  (∀ u om p q : ℝ, 0 < p → 0 < q → om ≠ 0 →
    let c3 := 2 * u + p + q
    let c2 := u ^ 2 + om ^ 2 + 2 * u * (p + q) + p * q
    let c1 := (u ^ 2 + om ^ 2) * (p + q) + 2 * u * p * q
    let c0 := (u ^ 2 + om ^ 2) * p * q
    (∀ lam : ℝ,
      (lam ^ 2 + 2 * u * lam + (u ^ 2 + om ^ 2)) * (lam + p) * (lam + q) =
        lam ^ 4 + c3 * lam ^ 3 + c2 * lam ^ 2 + c1 * lam + c0) ∧
    hurwitzH3 c3 c2 c1 c0 =
      2 * u * (p + q) * ((p + u) ^ 2 + om ^ 2) * ((q + u) ^ 2 + om ^ 2) ∧
    (0 < hurwitzH3 c3 c2 c1 c0 ↔ 0 < u) ∧
    (hurwitzH3 c3 c2 c1 c0 = 0 ↔ u = 0) ∧
    (hurwitzH3 c3 c2 c1 c0 < 0 ↔ u < 0)) ∧
  (∀ (p : HHParams) (I Veq m h n Vsyn g : ℝ),
    hhIonicCurrent p Veq m h n + I = 0 →
    (Vsyn = Veq → hhIonicCurrent p Veq m h n + I + g * (Vsyn - Veq) = 0) ∧
    (Vsyn < Veq → 0 < g → hhIonicCurrent p Veq m h n + I + g * (Vsyn - Veq) < 0)) ∧
  (∀ a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 C : ℝ,
    0 < r1 → 0 < r2 → 0 < r3 → 0 < C →
    ∃ gCrit : ℝ, 0 < gCrit ∧ ∀ g : ℝ, gCrit ≤ g →
      let a := a0 + g / C
      0 < charC3 a r1 r2 r3 ∧
      0 < charC2 a b1 b2 b3 c1 c2 c3 r1 r2 r3 ∧
      0 < charC1 a b1 b2 b3 c1 c2 c3 r1 r2 r3 ∧
      0 < charC0 a b1 b2 b3 c1 c2 c3 r1 r2 r3 ∧
      0 < hurwitzH3 (charC3 a r1 r2 r3) (charC2 a b1 b2 b3 c1 c2 c3 r1 r2 r3)
            (charC1 a b1 b2 b3 c1 c2 c3 r1 r2 r3) (charC0 a b1 b2 b3 c1 c2 c3 r1 r2 r3))

/-- Statement 4: Baer-Erneux-Rinzel slow passage through a Hopf bifurcation under exponentially
    decaying inhibition `g(t) = g e^{-t/tau_i}` (Sections 3.6-3.7 & 4.2): exact amplitude ODE
    solution, deepest spiral contraction at `t_H = tau_i ln(kappa g / mu_0)`, monotonicity of
    trapping depth in `g` and `tau_i`, unique Baer-Erneux-Rinzel exit time `t_buf > t_H` with
    linear sandwich `tau_i (rho - 1) < t_buf < tau_i rho`, exponentially decayed inhibition at
    escape, strict monotonicity of `t_buf` and `t_buf - t_H` in `g` and `tau_i`, and universal
    positive lower bound `delta / mu_0 < t_1 - t_2` on escape-time spread (plus near-Hopf
    amplification `delta / (eps mu_0)`). -/
def StatementSlowPassageHopfDelayAndDesynchronization : Prop :=
  (∀ mu0 kappa g tau_i r0 t : ℝ, 0 < tau_i →
    HasDerivAt (fun s => r0 * Real.exp (hopfLogAmp mu0 kappa g tau_i s))
      ((mu0 - kappa * g * Real.exp (-t / tau_i)) *
        (r0 * Real.exp (hopfLogAmp mu0 kappa g tau_i t))) t) ∧
  (∀ mu0 kappa g tau_i : ℝ, 0 < mu0 → 0 < kappa → mu0 < kappa * g → 0 < tau_i →
    let tH := hopfCrossTime mu0 kappa g tau_i
    0 < tH ∧
    hopfLogAmp mu0 kappa g tau_i tH = -hopfTrapDepth mu0 kappa g tau_i ∧
    0 < hopfTrapDepth mu0 kappa g tau_i ∧
    (∀ t : ℝ, t ≠ tH → hopfLogAmp mu0 kappa g tau_i tH < hopfLogAmp mu0 kappa g tau_i t)) ∧
  (∀ mu0 kappa g1 g2 tau1 tau2 : ℝ,
    0 < mu0 → 0 < kappa → mu0 < kappa * g1 → g1 < g2 → 0 < tau1 → tau1 < tau2 →
    hopfTrapDepth mu0 kappa g1 tau1 < hopfTrapDepth mu0 kappa g2 tau1 ∧
    hopfTrapDepth mu0 kappa g1 tau1 < hopfTrapDepth mu0 kappa g1 tau2) ∧
  (∀ mu0 kappa g tau_i : ℝ, 0 < mu0 → 0 < kappa → mu0 < kappa * g → 0 < tau_i →
    let rho := kappa * g / mu0
    let tH := hopfCrossTime mu0 kappa g tau_i
    ∃! tBuf : ℝ, tH < tBuf ∧ hopfLogAmp mu0 kappa g tau_i tBuf = 0 ∧
      tau_i * (rho - 1) < tBuf ∧ tBuf < tau_i * rho ∧
      tau_i * (rho - 1 - Real.log rho) < tBuf - tH ∧ tBuf - tH < tau_i * (rho - Real.log rho) ∧
      g * Real.exp (-tBuf / tau_i) < g * Real.exp (-(rho - 1))) ∧
  (∀ mu0 kappa g1 g2 tau1 tau2 tB1 tB2 : ℝ,
    0 < mu0 → 0 < kappa → mu0 < kappa * g1 → g1 < g2 → 0 < tau1 → tau1 < tau2 →
    hopfCrossTime mu0 kappa g1 tau1 < tB1 → hopfLogAmp mu0 kappa g1 tau1 tB1 = 0 →
    ((hopfCrossTime mu0 kappa g2 tau1 < tB2 → hopfLogAmp mu0 kappa g2 tau1 tB2 = 0 →
        tB1 < tB2 ∧
        tB1 - hopfCrossTime mu0 kappa g1 tau1 < tB2 - hopfCrossTime mu0 kappa g2 tau1) ∧
     (hopfCrossTime mu0 kappa g1 tau2 < tB2 → hopfLogAmp mu0 kappa g1 tau2 tB2 = 0 →
        tB1 < tB2 ∧
        tB1 - hopfCrossTime mu0 kappa g1 tau1 < tB2 - hopfCrossTime mu0 kappa g1 tau2))) ∧
  (∀ mu0 kappa g tau_i delta t1 t2 : ℝ,
    0 < mu0 → 0 < kappa → mu0 < kappa * g → 0 < tau_i → 0 < delta →
    hopfCrossTime mu0 kappa g tau_i ≤ t2 → t2 < t1 →
    hopfLogAmp mu0 kappa g tau_i t1 - hopfLogAmp mu0 kappa g tau_i t2 = delta →
    delta / mu0 < t1 - t2 ∧
    ∀ eps : ℝ, 0 < eps → eps < 1 →
      t1 ≤ hopfCrossTime mu0 kappa g tau_i + tau_i * Real.log (1 / (1 - eps)) →
      delta / (eps * mu0) ≤ t1 - t2)

/-- Statement 5: Wang-Buzsáki I-cell model (Eqs. `(6)-(7)`, `(19)-(24)`, `Equc`, Section 2.6),
    verbatim published erratum audit of the omitted `Q_10` temperature factor `phi = 5`, and
    E/I network conductance & heterogeneity laws (Eqs. `(17)-(18)`). -/
def StatementWangBuzsakiTemperatureErratumAndNetworkAudit : Prop :=
  (∀ V : ℝ,
    0 < wbAlphaM V ∧ 0 < wbBetaM V ∧
    0 < wbAlphaH V ∧ 0 < wbBetaH V ∧
    0 < wbAlphaN V ∧ 0 < wbBetaN V ∧
    0 < gateInf (wbAlphaM V) (wbBetaM V) ∧ gateInf (wbAlphaM V) (wbBetaM V) < 1 ∧
    0 < gateInf (wbAlphaH V) (wbBetaH V) ∧ gateInf (wbAlphaH V) (wbBetaH V) < 1 ∧
    0 < gateInf (wbAlphaN V) (wbBetaN V) ∧ gateInf (wbAlphaN V) (wbBetaN V) < 1 ∧
    wbTauH 1 V = 5 * wbTauH 5 V ∧
    wbTauN 1 V = 5 * wbTauN 5 V) ∧
  (wbAlphaM (-35) = 1 ∧ wbAlphaN (-34) = 1 / 10) ∧
  (∀ phi a0 bh bn ch cn rh rn lam : ℝ,
    let J := wbJacobian3 phi a0 bh bn ch cn rh rn
    J.trace = -(a0 + phi * (rh + rn)) ∧
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J).det =
      (lam + a0) * (lam + phi * rh) * (lam + phi * rn) -
        phi * bh * ch * (lam + phi * rn) -
        phi * bn * cn * (lam + phi * rh) ∧
    J.det = phi ^ 2 * (wbJacobian3 1 a0 bh bn ch cn rh rn).det ∧
    (0 < phi → (J.det = 0 ↔ (wbJacobian3 1 a0 bh bn ch cn rh rn).det = 0)) ∧
    (0 < rh → 0 < rn →
      J.det = -phi ^ 2 * rh * rn * (a0 - bh * ch / rh - bn * cn / rn))) ∧
  (∀ a0 bh bn ch cn rh rn : ℝ, 0 < rh → 0 < rn →
    (wbJacobian3 1 a0 bh bn ch cn rh rn).trace -
      (wbJacobian3 5 a0 bh bn ch cn rh rn).trace = 4 * (rh + rn) ∧
    0 < (wbJacobian3 1 a0 bh bn ch cn rh rn).trace -
      (wbJacobian3 5 a0 bh bn ch cn rh rn).trace) ∧
  (∀ (N : ℕ) (gMax : ℝ) (s : Fin N → ℝ),
    0 < N → 0 ≤ gMax → (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
    0 ≤ ∑ j : Fin N, (gMax / (N : ℝ)) * s j ∧
    ∑ j : Fin N, (gMax / (N : ℝ)) * s j ≤ gMax ∧
    ((∑ j : Fin N, (gMax / (N : ℝ)) * s j = gMax ∧ 0 < gMax) → ∀ j, s j = 1)) ∧
  (∀ Ie I1 X : ℝ, 0 < Ie →
    (0 < hetDrive Ie X ↔ -5 < X) ∧
    (I1 < hetDrive Ie X ↔ 5 * (I1 / Ie - 1) < X) ∧
    ∀ s V : ℝ, (1 / 20 : ℝ) * s * (0 - V) = -(1 / 20 : ℝ) * s * V)

theorem nonvacuous :
    ∃ (I g tau_i mu0 kappa : ℝ),
      0 < I ∧ I < g ∧ 0 < tau_i ∧ 0 < mu0 ∧ 0 < kappa ∧ mu0 < kappa * g ∧
      thetaFlow 0 0 = 0 ∧
      hhAlphaM (-45) = 1 ∧
      hhAlphaN (-60) = 1 / 10 ∧
      wbAlphaM (-35) = 1 ∧
      wbAlphaN (-34) = 1 / 10 ∧
      rhoSmooth 0 = 1 / 2 ∧
      (wbJacobian3 1 1 1 1 1 1 1 1).trace -
        (wbJacobian3 5 1 1 1 1 1 1 1).trace = 8 := by
  refine ⟨1 / 10, 1 / 4, 10, 4 / 100, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold thetaFlow; simp
  · unfold hhAlphaM phiExpm1; norm_num
  · unfold hhAlphaN phiExpm1; norm_num
  · unfold wbAlphaM phiExpm1; norm_num
  · unfold wbAlphaN phiExpm1; norm_num
  · unfold rhoSmooth; norm_num
  · simp [wbJacobian3, Matrix.trace_fin_three]; norm_num

end BioProblems.HodgkinHuxleyInhibitoryPulse
