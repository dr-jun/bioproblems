import Mathlib

/-!
# Single-Neuron Critical Intermittency in a Stochastic Hodgkin-Huxley Model

Formal specification for Konstantinos Varvaras, Fotios K. Diakonos, and
Efstratios K. Kosmidis (2025), *European Journal of Neuroscience* 62(12): e70355
(DOI:10.1111/ejn.70355, PMC12710146, PMID:41404905).

Encodes all 13 display equations, both parameter tables (Tables 1 and 2), and
analytical/algorithmic claims from the paper, together with verbatim formal audits
of four verified published discrepancies:
1. Method of Critical Fluctuations (MCF) critical map (Eq. `(1)`), exact continuum
   escape-time derivation of the laminar-length power law `P(l) ~ l^(-p)` with
   `p = z / (z - 1)` (Eq. `(2)`), exact three-regime finite/infinite mean dichotomy
   (`1 < z < 2` finite mean vs `z = 2` logarithmic and `z > 2` algebraic divergence,
   covering all observed `p_2 in (1, 1.53]`), Eq. `(3)` stretched power-law /
   exponential-cutoff fit `f(l) = p_1 l^(-p_2) exp(-l p_3)` elasticity and crossover,
   plus verbatim audits of two published discrepancies:
   (i) Section 3.1 derives `ln(Phi_bar) = (p_2 - 1) ln(1 / u)` from `Phi_bar = u Phi_bar^z`
   without stating the domain constraint `u > 1` (needed for `Phi_bar in (0, 1)` and
   shrinking laminar width as `p_2` increases) and then asserts that `ln(Phi_bar)` is
   proportional to the spiking rate—which is linear and strictly negative/decreasing
   for `u > 1`, contradicting the next sentence and Figure 4's exponential growth of
   firing rate in `p_2 - 1` (corrected via `R ~ 1 / Phi_bar = exp((p_2 - 1) ln u)`,
   i.e. `ln R` affine in `-ln Phi_bar`);
   (ii) Figure 6c-d specifies `phi_0 = -6 mV, phi_R = -14 mV` (`phi_0 > phi_R`), for
   which the verbatim Section 2.1 predicate `phi_0 <= Phi <= phi_R` is empty unless
   oriented as `[min(phi_0, phi_R), max(phi_0, phi_R)]`.
2. Continuous-time Markov chain for single-neuron voltage-gated `Na+` (8 states, 20
   transitions, Eq. `(7)`) and `K+` (5 states, 8 transitions, Eq. `(6)`) channels
   (13 states, 28 transitions total; `N_Na = 1800, N_K = 540` at Table 1 `A = 30 um^2`):
   exact generator probability conservation, product-form binomial stationary
   distribution, edgewise detailed balance and Kolmogorov plaquette cycle criterion,
   exact dynamical binomial-manifold invariance and first-moment reduction to
   Hodgkin-Huxley gating ODE Eq. `(5)`, and `1 / A` finite-area channel-noise
   conductance variance scaling.
3. Chow-White / Gillespie stochastic integrator (Eqs. `(8)-(13)`, Section 2.3):
   exact propensity conservation `sum_{z=1}^{28} psi_z = lambda`, closed-form
   equilibrium escape rates, exponential waiting-time density and inverse-transform
   sampling, exact piecewise-constant exponential-Euler voltage trapping and
   `200 kHz / 3125 Hz = 64` decimation, plus verbatim audits of two Section 2.3 errata:
   (i) Eq. `(10)` defines the inter-event waiting time `t_tr = ln(r_1^(-1)) / lambda`
   and the text updates `t_1 = t_0 + t_tr`, yet the same sentence instructs integrating
   Eq. `(4)` over `Delta t = t_tr - t_0` (differing from `t_1 - t_0 = t_tr` by `-t_0`
   and integrating backward in time whenever `t_0 > t_tr`, with probability
   `1 - exp(-lambda t_0) -> 1`);
   (ii) closed sampling intervals `r_1 in [0, 1]` (singular `r_1^(-1)` at `r_1 = 0`)
   and `r_2 in [0, lambda]` with `r_2 <= psi_1 => mu = 1` (selecting an empty-state
   zero-rate transition at `r_2 = 0` when `psi_1 = 0`), vs exact unique positive-rate
   partition selection on `r_2 in (0, lambda]`.
4. Type-I Nowotny-Rabinovich / Traub-Miles Hodgkin-Huxley parameterization
   (Eqs. `(4)-(5)`, Tables 1-2, Section 3.3): exact equivalence with verbatim Table 2
   formulas, strict positivity, removable-singularity limits (`0.16, 1.28, 1.40 ms^(-1)`),
   and global strict monotonicity of all 6 rate functions and steady-state gating
   curves (`m_inf, n_inf` strictly increasing; `h_inf` strictly decreasing); inward
   trapping box; strict `I_ss^{noK}(V) < I_ss^{full}(V)` inequality for `V > E_K`;
   rigorous IVT + extreme-value proofs of the subthreshold resting potential
   `V_r(0) in (-64, -63) mV`, unstable threshold equilibrium `V_u(0) in (-59, -55) mV`,
   saddle-node fold `(V_c, I_c)` with `V_c in (-63, -55) mV`, `I_c > 0.35 uA/cm^2`,
   and `dI_ss/dV(V_c) = 0`; uniform subthreshold `K+` current negligibility
   (`|I_K(V)| < 0.03 uA/cm^2` on `[-65, -59] mV` vs `> 500 uA/cm^2` at `-7 mV`); and
   existence of the blocked-`K+` suprathreshold pinned equilibrium `V_supra in (-10, -7) mV`.
5. General 4D Hodgkin-Huxley arrow-matrix Jacobian determinant identity
   `det(J_4) = (r_m r_h r_n / C_m) * g_ss` (and 3D blocked-`K+` analog plus phase-space
   contraction `tr(J_4) < 0`), proving `det(J_4) = 0 <-> dI_ss/dV = 0`, together with
   the Type-I saddle-node normal form equilibrium dichotomy (`I_ex <, =, > I_c`),
   `(I_c - I_ex)^(-1/2)` critical slowing down and Ornstein-Uhlenbeck subthreshold
   variance divergence (`propto A^(-1) (I_c - I_ex)^(-1/2)`), and exact
   `(I_c - I_ex)^(3/2)` Kramers potential escape barrier.
-/

namespace BioProblems.StochasticHHCriticalIntermittency

/-! ## Section 1: Method of Critical Fluctuations (MCF) definitions (Eqs. `(1)-(3)`, Sec. 2.1 & 3.1) -/

/-- Critical 1D nonlinear intermittency map `Phi_{n+1} = Phi_n + u Phi_n^z + eps` (Eq. `(1)`). -/
noncomputable def mcfMap (u z eps phi : ℝ) : ℝ :=
  phi + u * phi ^ z + eps

/-- Laminar-length power-law exponent `p = z / (z - 1)` (Eq. `(2)`). -/
noncomputable def mcfExponent (z : ℝ) : ℝ :=
  z / (z - 1)

/-- Stretched power-law / exponential-cutoff laminar-length fitting function
    `f(l) = p_1 l^(-p_2) exp(-l p_3)` (Eq. `(3)`). -/
noncomputable def mcfFit (p1 p2 p3 l : ℝ) : ℝ :=
  p1 * l ^ (-p2) * Real.exp (-l * p3)

/-- Continuum escape (laminar waiting) time from initial reinjection `phi in (0, phiR]`
    to upper laminar boundary `phiR` under `dPhi/dt = u Phi^z` (`u > 0, z > 1`). -/
noncomputable def mcfWaitTime (u z phiR phi : ℝ) : ℝ :=
  (phi ^ (1 - z) - phiR ^ (1 - z)) / (u * (z - 1))

/-- Exact inverse reinjection coordinate `phi_in(l)` yielding laminar length `l >= 0`. -/
noncomputable def mcfReinject (u z phiR l : ℝ) : ℝ :=
  (phiR ^ (1 - z) + u * (z - 1) * l) ^ (-(1 / (z - 1)))

/-- Survival function `S(l) = P(L > l) = phi_in(l) / phiR` under uniform reinjection on `(0, phiR]`. -/
noncomputable def mcfSurvival (u z phiR l : ℝ) : ℝ :=
  mcfReinject u z phiR l / phiR

/-- Induced laminar-length probability density `P_MCF(l) = -dS/dl` scaling as `l^(-z / (z - 1))`
    (continuum derivation of Eq. `(2)`). -/
noncomputable def mcfDensity (u z phiR l : ℝ) : ℝ :=
  (u / phiR) * (phiR ^ (1 - z) + u * (z - 1) * l) ^ (-(z / (z - 1)))

/-- Truncated mean `int_0^L S(l) dl` in the finite-mean regime `1 < z < 2` (`p > 2`). -/
noncomputable def mcfTruncMeanLt (u z phiR L : ℝ) : ℝ :=
  (phiR ^ (1 - z) / (u * (2 - z))) *
    (1 - (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-((2 - z) / (z - 1))))

/-- Truncated mean `int_0^L S(l) dl` at the marginal boundary `z = 2` (`p = 2`). -/
noncomputable def mcfTruncMeanEq (u phiR L : ℝ) : ℝ :=
  Real.log (1 + u * phiR * L) / (u * phiR)

/-- Truncated mean `int_0^L S(l) dl` in the divergent-mean regime `z > 2` (`1 < p < 2`,
    which contains all critical exponents `p_2 in (1, 1.53]` reported in Varvaras et al. 2025). -/
noncomputable def mcfTruncMeanGt (u z phiR L : ℝ) : ℝ :=
  (phiR ^ (1 - z) / (u * (z - 2))) *
    ((1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ ((z - 2) / (z - 1)) - 1)

/-- Crossover order-parameter amplitude `Phi_bar = u^(-(p_2 - 1))` solving `Phi_bar = u Phi_bar^z`
    with `p_2 = z / (z - 1)` (Section 3.1). -/
noncomputable def mcfCrossover (u p2 : ℝ) : ℝ :=
  u ^ (-(p2 - 1))

/-! ## Section 2: 13-state, 28-transition ion-channel Markov chain (Eqs. `(5)-(7)`, Table 1) -/

/-- Hodgkin-Huxley gating variable ODE right-hand side `alpha (1 - x) - beta x` (Eq. `(5)`). -/
def gateODE (a b x : ℝ) : ℝ :=
  a * (1 - x) - b * x

/-- Steady-state gating open probability `x_inf = alpha / (alpha + beta)`. -/
noncomputable def gateInf (a b : ℝ) : ℝ :=
  a / (a + b)

/-- Binomial state occupancy `binom(4, k) n^k (1 - n)^(4 - k)` for the 5-state `K+` channel. -/
def binom4 (k : Fin 5) (n : ℝ) : ℝ :=
  (Nat.choose 4 k.val : ℝ) * n ^ k.val * (1 - n) ^ (4 - k.val)

/-- Partial derivative `d/dn [binom4 k n]` along the 1D `K+` binomial manifold. -/
def binom4Deriv (k : Fin 5) (n : ℝ) : ℝ :=
  match k.val with
  | 0 => -4 * (1 - n) ^ 3
  | 1 => 4 * (1 - n) ^ 3 - 12 * n * (1 - n) ^ 2
  | 2 => 12 * n * (1 - n) ^ 2 - 12 * n ^ 2 * (1 - n)
  | 3 => 12 * n ^ 2 * (1 - n) - 4 * n ^ 3
  | _ => 4 * n ^ 3

/-- Product-binomial occupancy `binom(3, i) m^i (1 - m)^(3 - i) h^j (1 - h)^(1 - j)`
    for the 8-state `Na+` channel (`i in Fin 4, j in Fin 2`). -/
def binom31 (ij : Fin 4 × Fin 2) (m h : ℝ) : ℝ :=
  (Nat.choose 3 ij.1.val : ℝ) * m ^ ij.1.val * (1 - m) ^ (3 - ij.1.val) *
    h ^ ij.2.val * (1 - h) ^ (1 - ij.2.val)

/-- Partial derivative `d/dm [binom31 (i, j) m h]` along the 2D `Na+` product-binomial manifold. -/
def binom31DerivM (ij : Fin 4 × Fin 2) (m h : ℝ) : ℝ :=
  let hFactor := h ^ ij.2.val * (1 - h) ^ (1 - ij.2.val)
  match ij.1.val with
  | 0 => -3 * (1 - m) ^ 2 * hFactor
  | 1 => (3 * (1 - m) ^ 2 - 6 * m * (1 - m)) * hFactor
  | 2 => (6 * m * (1 - m) - 3 * m ^ 2) * hFactor
  | _ => 3 * m ^ 2 * hFactor

/-- Partial derivative `d/dh [binom31 (i, j) m h]` along the 2D `Na+` product-binomial manifold. -/
def binom31DerivH (ij : Fin 4 × Fin 2) (m : ℝ) : ℝ :=
  let mFactor := (Nat.choose 3 ij.1.val : ℝ) * m ^ ij.1.val * (1 - m) ^ (3 - ij.1.val)
  match ij.2.val with
  | 0 => -mFactor
  | _ => mFactor

/-- 5-state `K+` Markov master-equation generator `(Q_K p)_k` (Eq. `(6)`). -/
def kMasterRHS (an bn : ℝ) (p : Fin 5 → ℝ) (k : Fin 5) : ℝ :=
  match k.val with
  | 0 => -4 * an * p 0 + bn * p 1
  | 1 => 4 * an * p 0 - (3 * an + bn) * p 1 + 2 * bn * p 2
  | 2 => 3 * an * p 1 - (2 * an + 2 * bn) * p 2 + 3 * bn * p 3
  | 3 => 2 * an * p 2 - (an + 3 * bn) * p 3 + 4 * bn * p 4
  | _ => an * p 3 - 4 * bn * p 4

/-- 8-state `Na+` Markov master-equation generator `(Q_Na q)_{i,j}` (Eq. `(7)`). -/
def naMasterRHS (am bm ah bh : ℝ) (q : Fin 4 × Fin 2 → ℝ) (ij : Fin 4 × Fin 2) : ℝ :=
  match ij.1.val, ij.2.val with
  | 0, 0 => -(3 * am + ah) * q (0, 0) + bm * q (1, 0) + bh * q (0, 1)
  | 1, 0 => 3 * am * q (0, 0) - (2 * am + bm + ah) * q (1, 0) + 2 * bm * q (2, 0) + bh * q (1, 1)
  | 2, 0 => 2 * am * q (1, 0) - (am + 2 * bm + ah) * q (2, 0) + 3 * bm * q (3, 0) + bh * q (2, 1)
  | 3, 0 => am * q (2, 0) - (3 * bm + ah) * q (3, 0) + bh * q (3, 1)
  | 0, 1 => -(3 * am + bh) * q (0, 1) + bm * q (1, 1) + ah * q (0, 0)
  | 1, 1 => 3 * am * q (0, 1) - (2 * am + bm + bh) * q (1, 1) + 2 * bm * q (2, 1) + ah * q (1, 0)
  | 2, 1 => 2 * am * q (1, 1) - (am + 2 * bm + bh) * q (2, 1) + 3 * bm * q (3, 1) + ah * q (2, 0)
  | _, _ => am * q (2, 1) - (3 * bm + bh) * q (3, 1) + ah * q (3, 0)

/-- Mean open `n`-gate fraction `(1 / 4) sum_k k p_k` across the 5-state `K+` chain. -/
noncomputable def kMeanOpen (p : Fin 5 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 5, (k.val : ℝ) * p k

/-- Mean open `m`-gate fraction `(1 / 3) sum_{i,j} i q_{i,j}` across the 8-state `Na+` chain. -/
noncomputable def naMeanM (q : Fin 4 × Fin 2 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 2, (i.val : ℝ) * q (i, j)

/-- Mean open `h`-gate fraction `sum_i q_{i,1}` across the 8-state `Na+` chain. -/
def naMeanH (q : Fin 4 × Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 4, q (i, 1)

/-- Macroscopic conductance variance `gbar^2 p_o (1 - p_o) / (rho A)` for `N = rho A`
    independent channels with open probability `p_o`. -/
noncomputable def channelConductanceVar (gbar rho A po : ℝ) : ℝ :=
  gbar ^ 2 * po * (1 - po) / (rho * A)

/-! ## Section 3: Chow-White / Gillespie stochastic integrator (Eqs. `(8)-(13)`, Sec. 2.3) -/

/-- State escape rate `gamma_{ij}` from `Na+` state `m_i h_j` (Eq. `(9)`). -/
def naEscapeRate (am bm ah bh : ℝ) (i : Fin 4) (j : Fin 2) : ℝ :=
  ((3 - i.val : ℕ) : ℝ) * am + (i.val : ℝ) * bm +
    ((1 - j.val : ℕ) : ℝ) * ah + (j.val : ℝ) * bh

/-- State escape rate `zeta_k` from `K+` state `n_k` (Eq. `(9)`). -/
def kEscapeRate (an bn : ℝ) (k : Fin 5) : ℝ :=
  ((4 - k.val : ℕ) : ℝ) * an + (k.val : ℝ) * bn

/-- Total channel-population escape rate `lambda` (Eq. `(9)`). -/
def totalEscapeLambda (am bm ah bh an bn : ℝ)
    (Nna : Fin 4 × Fin 2 → ℝ) (Nk : Fin 5 → ℝ) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 2, Nna (i, j) * naEscapeRate am bm ah bh i j) +
    ∑ k : Fin 5, Nk k * kEscapeRate an bn k

/-- Explicit 28-component directed transition propensity vector `psi_z` (`1 <= z <= 28`)
    corresponding to all 20 `Na+` and 8 `K+` transitions in Eqs. `(6)-(7)` and `(11)-(13)`. -/
def transitionPropensities (am bm ah bh an bn : ℝ)
    (Nna : Fin 4 × Fin 2 → ℝ) (Nk : Fin 5 → ℝ) : Fin 28 → ℝ :=
  ![3 * am * Nna (0, 0), 2 * am * Nna (1, 0), am * Nna (2, 0),
    bm * Nna (1, 0), 2 * bm * Nna (2, 0), 3 * bm * Nna (3, 0),
    3 * am * Nna (0, 1), 2 * am * Nna (1, 1), am * Nna (2, 1),
    bm * Nna (1, 1), 2 * bm * Nna (2, 1), 3 * bm * Nna (3, 1),
    ah * Nna (0, 0), ah * Nna (1, 0), ah * Nna (2, 0), ah * Nna (3, 0),
    bh * Nna (0, 1), bh * Nna (1, 1), bh * Nna (2, 1), bh * Nna (3, 1),
    4 * an * Nk 0, 3 * an * Nk 1, 2 * an * Nk 2, an * Nk 3,
    bn * Nk 1, 2 * bn * Nk 2, 3 * bn * Nk 3, 4 * bn * Nk 4]

/-- Exponential lifetime probability density `f(t) = lambda exp(-lambda (t - t_0))` (Eq. `(8)`). -/
noncomputable def expLifetimePDF (lam t0 t : ℝ) : ℝ :=
  lam * Real.exp (-lam * (t - t0))

/-- Gillespie waiting time `t_tr = ln(r_1^(-1)) / lambda` (Eq. `(10)`). -/
noncomputable def gillespieWaitTime (lam r1 : ℝ) : ℝ :=
  Real.log (r1⁻¹) / lam

/-- Verbatim Section 2.3 printed integration interval `Delta t = t_tr - t_0`. -/
noncomputable def gillespieDtPrinted (lam r1 t0 : ℝ) : ℝ :=
  gillespieWaitTime lam r1 - t0

/-- Cumulative propensity prefix sum `sum_{z < k} psi_z` used in Eq. `(13)`. -/
def cumPropensity {M : ℕ} (psi : Fin M → ℝ) (k : ℕ) : ℝ :=
  ∑ z : Fin M, if z.val < k then psi z else 0

/-- Exact piecewise-constant exponential-Euler solution of Eq. `(4)` during a waiting interval
    `[t_0, t_0 + Delta t]` with frozen total conductance `gtot > 0` and asymptotic potential `Vinf`. -/
noncomputable def affineVoltageSol (Cm gtot Vinf V0 t0 t : ℝ) : ℝ :=
  Vinf + (V0 - Vinf) * Real.exp (-(gtot / Cm) * (t - t0))

/-! ## Section 4: Type-I Hodgkin-Huxley parameterization (Eqs. `(4)-(5)`, Tables 1-2, Sec. 3.3) -/

/-- Membrane specific capacitance `C = 1 uF cm^(-2)` (Table 1). -/
def hhCm : ℝ := 1
/-- Sodium reversal potential `E_Na = 50 mV` (Table 1). -/
def hhENa : ℝ := 50
/-- Potassium reversal potential `E_K = -95 mV` (Table 1). -/
def hhEK : ℝ := -95
/-- Leak reversal potential `E_L = -63.563 mV` (Table 1). -/
noncomputable def hhEL : ℝ := -63563 / 1000
/-- Maximum sodium conductance `gbar_Na = 50 mS cm^(-2)` (Table 1). -/
def hhGNa : ℝ := 50
/-- Maximum potassium conductance `gbar_K = 10 mS cm^(-2)` (Table 1). -/
def hhGK : ℝ := 10
/-- Leak conductance `g_L = 0.187 mS cm^(-2)` (Table 1). -/
noncomputable def hhGL : ℝ := 187 / 1000
/-- Sodium channel density `rho_Na = 60 um^(-2)` (Table 1). -/
def hhRhoNa : ℝ := 60
/-- Potassium channel density `rho_K = 18 um^(-2)` (Table 1). -/
def hhRhoK : ℝ := 18
/-- Membrane patch area `A = 30 um^2` (Table 1). -/
def hhArea : ℝ := 30

/-- Smooth Bernoulli-like gate kernel `phi(x) = x / (1 - exp(-x))` extended by `phi(0) = 1`. -/
noncomputable def phiGate (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (1 - Real.exp (-x))

/-- `K+` activation opening rate `alpha_n(V)` in `ms^(-1)` (Table 2). -/
noncomputable def alphaN (V : ℝ) : ℝ :=
  (4 / 25 : ℝ) * phiGate ((V + 50) / 5)

/-- `K+` activation closing rate `beta_n(V) = 0.5 exp(-(V + 55) / 40)` in `ms^(-1)` (Table 2). -/
noncomputable def betaN (V : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-((V + 55) / 40))

/-- `Na+` activation opening rate `alpha_m(V)` in `ms^(-1)` (Table 2). -/
noncomputable def alphaM (V : ℝ) : ℝ :=
  (32 / 25 : ℝ) * phiGate ((V + 52) / 4)

/-- `Na+` activation closing rate `beta_m(V)` in `ms^(-1)` (Table 2). -/
noncomputable def betaM (V : ℝ) : ℝ :=
  (7 / 5 : ℝ) * phiGate (-((V + 25) / 5))

/-- `Na+` inactivation opening rate `alpha_h(V) = 0.128 exp(-(V + 48) / 18)` in `ms^(-1)` (Table 2). -/
noncomputable def alphaH (V : ℝ) : ℝ :=
  (16 / 125 : ℝ) * Real.exp (-((V + 48) / 18))

/-- `Na+` inactivation closing rate `beta_h(V) = 4 / (exp(-(V + 25) / 5) + 1)` in `ms^(-1)` (Table 2). -/
noncomputable def betaH (V : ℝ) : ℝ :=
  4 / (Real.exp (-((V + 25) / 5)) + 1)

/-- Steady-state sodium activation `m_inf(V)`. -/
noncomputable def mInf (V : ℝ) : ℝ := gateInf (alphaM V) (betaM V)
/-- Steady-state sodium inactivation `h_inf(V)`. -/
noncomputable def hInf (V : ℝ) : ℝ := gateInf (alphaH V) (betaH V)
/-- Steady-state potassium activation `n_inf(V)`. -/
noncomputable def nInf (V : ℝ) : ℝ := gateInf (alphaN V) (betaN V)

/-- Sodium ionic current `I_Na = gbar_Na m^3 h (E_Na - V)` (Eq. `(4)`). -/
def currNa (V m h : ℝ) : ℝ := hhGNa * m ^ 3 * h * (hhENa - V)
/-- Potassium ionic current `I_K = gbar_K n^4 (E_K - V)` (Eq. `(4)`). -/
def currK (V n : ℝ) : ℝ := hhGK * n ^ 4 * (hhEK - V)
/-- Leak ionic current `I_L = g_L (E_L - V)` (Eq. `(4)`). -/
noncomputable def currL (V : ℝ) : ℝ := hhGL * (hhEL - V)

/-- Deterministic Hodgkin-Huxley voltage ODE right-hand side `dV/dt` (Eq. `(4)`). -/
noncomputable def hhVDot (Iex V m h n : ℝ) : ℝ :=
  (currNa V m h + currK V n + currL V + Iex) / hhCm

/-- Steady-state outward ionic current `I_ss^{full}(V)` solving `hhVDot Iex V m_inf h_inf n_inf = 0 <-> Iex = I_ss^{full}(V)`. -/
noncomputable def steadyOutwardFull (V : ℝ) : ℝ :=
  -(currNa V (mInf V) (hInf V) + currK V (nInf V) + currL V)

/-- Steady-state outward ionic current `I_ss^{noK}(V)` for the blocked-`K+` model (`gbar_K = 0`, Sec. 3.3). -/
noncomputable def steadyOutwardBlockedK (V : ℝ) : ℝ :=
  -(currNa V (mInf V) (hInf V) + currL V)

/-! ## Section 5: 4D Hodgkin-Huxley Arrow Jacobian & Saddle-Node Normal Form (Sec. 3.4 & 4.1) -/

/-- General 4x4 Hodgkin-Huxley equilibrium Jacobian arrow matrix. -/
noncomputable def hhJacobian4 (Cm gtot bm bh bn rm rh rn sm sh sn : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(gtot / Cm), bm, bh, bn;
     rm * sm, -rm, 0, 0;
     rh * sh, 0, -rh, 0;
     rn * sn, 0, 0, -rn]

/-- General 3x3 blocked-`K+` Hodgkin-Huxley equilibrium Jacobian arrow matrix. -/
noncomputable def hhJacobian3 (Cm gtot bm bh rm rh sm sh : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(gtot / Cm), bm, bh;
     rm * sm, -rm, 0;
     rh * sh, 0, -rh]

/-- Type-I saddle-node normal form `dV/dt = ((a / 2) (V - V_c)^2 - (I_c - I_ex)) / C_m`. -/
noncomputable def snNormalForm (Cm a Vc Ic Iex V : ℝ) : ℝ :=
  ((a / 2) * (V - Vc) ^ 2 - (Ic - Iex)) / Cm

/-- Subthreshold stable resting potential `V_r(I_ex) = V_c - sqrt(2 (I_c - I_ex) / a)`. -/
noncomputable def snRestV (a Vc Ic Iex : ℝ) : ℝ :=
  Vc - Real.sqrt (2 * (Ic - Iex) / a)

/-- Unstable firing threshold equilibrium `V_u(I_ex) = V_c + sqrt(2 (I_c - I_ex) / a)`. -/
noncomputable def snThreshV (a Vc Ic Iex : ℝ) : ℝ :=
  Vc + Real.sqrt (2 * (Ic - Iex) / a)

/-- Linearization eigenvalue at `V_r(I_ex)`: `lambda_r = -sqrt(2 a (I_c - I_ex)) / C_m`. -/
noncomputable def snEigenvalueRest (Cm a Ic Iex : ℝ) : ℝ :=
  -Real.sqrt (2 * a * (Ic - Iex)) / Cm

/-- Critical-slowing-down recovery timescale `tau_rec = 1 / |lambda_r|`. -/
noncomputable def snRecoveryTime (Cm a Ic Iex : ℝ) : ℝ :=
  Cm / Real.sqrt (2 * a * (Ic - Iex))

/-- Stationary Ornstein-Uhlenbeck subthreshold membrane potential variance under
    channel-noise intensity `D_0 / A`: `sigma_V^2 = (C_m D_0) / (2 A sqrt(2 a (I_c - I_ex)))`. -/
noncomputable def snOUVariance (Cm a D0 A Ic Iex : ℝ) : ℝ :=
  (Cm * D0) / (2 * A * Real.sqrt (2 * a * (Ic - Iex)))

/-- Effective cubic saddle-node potential `U(V) = -(a / 6) (V - V_c)^3 + (I_c - I_ex) (V - V_c)`. -/
noncomputable def snPotential (a Vc Ic Iex V : ℝ) : ℝ :=
  -(a / 6) * (V - Vc) ^ 3 + (Ic - Iex) * (V - Vc)

/-! ## The 5 Formal Statements -/

/-- Statement 1: MCF critical map Eq. `(1)`, exact continuum escape-time derivation of Eq. `(2)`
    (`p = z / (z - 1)`), three-regime finite/infinite mean dichotomy (`z < 2`, `z = 2`, `z > 2`),
    Eq. `(3)` stretched power-law / exponential-cutoff elasticity & crossover, and verbatim audits
    of the Section 3.1 spiking-rate proportionality erratum (unstated `u > 1` constraint and
    linear/negative `ln Phi_bar` vs exponential/positive `1 / Phi_bar`) and Fig. 6c-d inverted
    laminar interval. -/
def StatementMCFCriticalMapPowerLawAndSpikingRateAudit : Prop :=
  (∀ z : ℝ, 1 < z →
    1 < mcfExponent z ∧
    mcfExponent z - 1 = 1 / (z - 1) ∧
    mcfExponent (mcfExponent z) = z) ∧
  (∀ z1 z2 : ℝ, 1 < z1 → z1 < z2 → mcfExponent z2 < mcfExponent z1) ∧
  (∀ u z phiR : ℝ, 0 < u → 1 < z → 0 < phiR →
    (∀ l : ℝ, 0 ≤ l →
      mcfWaitTime u z phiR (mcfReinject u z phiR l) = l ∧
      0 < mcfSurvival u z phiR l ∧ mcfSurvival u z phiR l ≤ 1 ∧
      HasDerivAt (mcfSurvival u z phiR) (-mcfDensity u z phiR l) l) ∧
    (∀ phi : ℝ, 0 < phi → phi ≤ phiR →
      mcfReinject u z phiR (mcfWaitTime u z phiR phi) = phi) ∧
    mcfSurvival u z phiR 0 = 1 ∧
    Filter.Tendsto (mcfSurvival u z phiR) Filter.atTop (nhds 0) ∧
    (z < 2 →
      mcfTruncMeanLt u z phiR 0 = 0 ∧
      (∀ L : ℝ, 0 ≤ L → HasDerivAt (mcfTruncMeanLt u z phiR) (mcfSurvival u z phiR L) L) ∧
      Filter.Tendsto (mcfTruncMeanLt u z phiR) Filter.atTop
        (nhds (phiR ^ (1 - z) / (u * (2 - z))))) ∧
    (z = 2 →
      mcfTruncMeanEq u phiR 0 = 0 ∧
      (∀ L : ℝ, 0 ≤ L → HasDerivAt (mcfTruncMeanEq u phiR) (mcfSurvival u 2 phiR L) L) ∧
      Filter.Tendsto (mcfTruncMeanEq u phiR) Filter.atTop Filter.atTop) ∧
    (2 < z →
      mcfTruncMeanGt u z phiR 0 = 0 ∧
      (∀ L : ℝ, 0 ≤ L → HasDerivAt (mcfTruncMeanGt u z phiR) (mcfSurvival u z phiR L) L) ∧
      Filter.Tendsto (mcfTruncMeanGt u z phiR) Filter.atTop Filter.atTop)) ∧
  (∀ p1 p2 p3 l : ℝ, 0 < p1 → 0 < l →
    0 < mcfFit p1 p2 p3 l ∧
    mcfFit p1 p2 0 l = p1 * l ^ (-p2) ∧
    HasDerivAt (mcfFit p1 p2 p3) (mcfFit p1 p2 p3 l * (-p2 / l - p3)) l ∧
    l * (mcfFit p1 p2 p3 l * (-p2 / l - p3)) / mcfFit p1 p2 p3 l = -p2 - p3 * l) ∧
  (∀ u z phiBar : ℝ, 0 < u → 1 < z → 0 < phiBar →
    let p2 := mcfExponent z
    (phiBar = u * phiBar ^ z ↔ Real.log phiBar = (p2 - 1) * Real.log (1 / u)) ∧
    (phiBar = u * phiBar ^ z ↔ phiBar = mcfCrossover u p2) ∧
    (mcfCrossover u p2 < 1 ↔ 1 < u) ∧
    (1 < u →
      Real.log (mcfCrossover u p2) < 0 ∧
      (∀ p2a p2b : ℝ, 1 < p2a → p2a < p2b →
        mcfCrossover u p2b < mcfCrossover u p2a ∧
        Real.log (mcfCrossover u p2b) < Real.log (mcfCrossover u p2a) ∧
        1 / mcfCrossover u p2a < 1 / mcfCrossover u p2b) ∧
      (∀ R0 : ℝ, 0 < R0 →
        R0 / mcfCrossover u p2 = R0 * Real.exp ((p2 - 1) * Real.log u) ∧
        Real.log ((R0 / mcfCrossover u p2) / R0) = -Real.log (mcfCrossover u p2))) ∧
    (u < 1 → 1 < mcfCrossover u p2)) ∧
  (∀ V : ℝ, ¬((-6 : ℝ) ≤ V ∧ V ≤ (-14 : ℝ)))

/-- Statement 2: Continuous-time 13-state, 28-transition ion-channel Markov chain
    (Eqs. `(6)-(7)`, Table 1): exact state/transition/channel counts, generator probability
    conservation, product-form binomial stationary distributions, edgewise detailed balance
    and Kolmogorov plaquette cycle symmetry, exact dynamical binomial-manifold invariance
    and arbitrary-state first-moment reduction to Eq. `(5)`, and `1 / A` channel-noise
    conductance variance scaling. -/
def StatementMarkovChainDetailedBalanceAndMeanFieldReduction : Prop :=
  (8 + 5 = 13 ∧ 20 + 8 = 28 ∧
   hhRhoNa * hhArea = 1800 ∧ hhRhoK * hhArea = 540 ∧
   hhRhoNa * hhArea + hhRhoK * hhArea = 2340) ∧
  (∀ (an bn : ℝ) (p : Fin 5 → ℝ),
    ∑ k : Fin 5, kMasterRHS an bn p k = 0) ∧
  (∀ (am bm ah bh : ℝ) (q : Fin 4 × Fin 2 → ℝ),
    ∑ i : Fin 4, ∑ j : Fin 2, naMasterRHS am bm ah bh q (i, j) = 0) ∧
  (∀ an bn : ℝ, 0 < an → 0 < bn →
    let ni := gateInf an bn
    let piK : Fin 5 → ℝ := fun k => binom4 k ni
    (0 < ni ∧ ni < 1) ∧
    (∀ k : Fin 5, 0 < piK k) ∧
    (∑ k : Fin 5, piK k = 1) ∧
    (piK 4 = ni ^ 4) ∧
    (piK 0 * (4 * an) = piK 1 * bn ∧
     piK 1 * (3 * an) = piK 2 * (2 * bn) ∧
     piK 2 * (2 * an) = piK 3 * (3 * bn) ∧
     piK 3 * an = piK 4 * (4 * bn)) ∧
    (∀ k : Fin 5, kMasterRHS an bn piK k = 0)) ∧
  (∀ am bm ah bh : ℝ, 0 < am → 0 < bm → 0 < ah → 0 < bh →
    let mi := gateInf am bm
    let hi := gateInf ah bh
    let piNa : Fin 4 × Fin 2 → ℝ := fun ij => binom31 ij mi hi
    (0 < mi ∧ mi < 1 ∧ 0 < hi ∧ hi < 1) ∧
    (∀ ij : Fin 4 × Fin 2, 0 < piNa ij) ∧
    (∑ i : Fin 4, ∑ j : Fin 2, piNa (i, j) = 1) ∧
    (piNa (3, 1) = mi ^ 3 * hi) ∧
    (∀ j : Fin 2,
      piNa (0, j) * (3 * am) = piNa (1, j) * bm ∧
      piNa (1, j) * (2 * am) = piNa (2, j) * (2 * bm) ∧
      piNa (2, j) * am = piNa (3, j) * (3 * bm)) ∧
    (∀ i : Fin 4, piNa (i, 0) * ah = piNa (i, 1) * bh) ∧
    (∀ c : ℝ, (c * am) * ah * ((4 - c) * bm) * bh = ah * (c * am) * bh * ((4 - c) * bm)) ∧
    (∀ ij : Fin 4 × Fin 2, naMasterRHS am bm ah bh piNa ij = 0)) ∧
  (∀ (an bn n : ℝ) (k : Fin 5),
    kMasterRHS an bn (fun j => binom4 j n) k = binom4Deriv k n * gateODE an bn n) ∧
  (∀ (am bm ah bh m h : ℝ) (ij : Fin 4 × Fin 2),
    naMasterRHS am bm ah bh (fun st => binom31 st m h) ij =
      binom31DerivM ij m h * gateODE am bm m + binom31DerivH ij m * gateODE ah bh h) ∧
  (∀ (an bn : ℝ) (p : Fin 5 → ℝ),
    (∑ k : Fin 5, p k = 1) →
    (1 / 4 : ℝ) * ∑ k : Fin 5, (k.val : ℝ) * kMasterRHS an bn p k =
      gateODE an bn (kMeanOpen p)) ∧
  (∀ (am bm ah bh : ℝ) (q : Fin 4 × Fin 2 → ℝ),
    (∑ i : Fin 4, ∑ j : Fin 2, q (i, j) = 1) →
    (1 / 3 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 2, (i.val : ℝ) * naMasterRHS am bm ah bh q (i, j) =
      gateODE am bm (naMeanM q) ∧
    (∑ i : Fin 4, naMasterRHS am bm ah bh q (i, 1)) =
      gateODE ah bh (naMeanH q)) ∧
  (∀ gbar rho A1 A2 po : ℝ, 0 < gbar → 0 < rho → 0 < A1 → A1 < A2 → 0 < po → po < 1 →
    0 < channelConductanceVar gbar rho A1 po ∧
    channelConductanceVar gbar rho A2 po < channelConductanceVar gbar rho A1 po ∧
    channelConductanceVar gbar rho (10 * A1) po = channelConductanceVar gbar rho A1 po / 10)

/-- Statement 3: Chow-White / Gillespie stochastic integrator (Eqs. `(8)-(13)`, Sec. 2.3):
    exact 28-transition propensity conservation `sum psi_z = lambda`, equilibrium escape
    rates, exponential lifetime PDF & inverse-transform sampling, verbatim audits of the
    Section 2.3 time-step contradiction (`Delta t = t_tr - t_0` vs `t_1 = t_0 + t_tr`) and
    closed-interval `[0, 1]` / `[0, lambda]` boundary singularities vs unique positive-rate
    selection on `(0, lambda]`, exact exponential-Euler voltage trapping, and `64x` decimation. -/
def StatementGillespieAlgorithmPropensityAndTimeStepErrata : Prop :=
  (∀ (am bm ah bh an bn : ℝ) (Nna : Fin 4 × Fin 2 → ℝ) (Nk : Fin 5 → ℝ),
    ∑ z : Fin 28, transitionPropensities am bm ah bh an bn Nna Nk z =
      totalEscapeLambda am bm ah bh an bn Nna Nk) ∧
  (∀ (am bm ah bh an bn : ℝ), 0 < am → 0 < bm → 0 < ah → 0 < bh → 0 < an → 0 < bn →
    let mi := gateInf am bm
    let hi := gateInf ah bh
    let ni := gateInf an bn
    (∑ i : Fin 4, ∑ j : Fin 2, binom31 (i, j) mi hi * naEscapeRate am bm ah bh i j) =
      6 * am * bm / (am + bm) + 2 * ah * bh / (ah + bh) ∧
    (∑ k : Fin 5, binom4 k ni * kEscapeRate an bn k) =
      8 * an * bn / (an + bn)) ∧
  (∀ (M : ℕ) (psi : Fin M → ℝ) (dt : ℝ),
    (∀ z, 0 ≤ psi z) → 0 < ∑ z : Fin M, psi z → 0 < dt →
    let lam := ∑ z : Fin M, psi z
    (∀ mu : Fin M, (psi mu * dt) / (∑ z : Fin M, psi z * dt) = psi mu / lam) ∧
    (∑ mu : Fin M, psi mu / lam = 1)) ∧
  (∀ lam t0 r1 : ℝ, 0 < lam → 0 < r1 → r1 ≤ 1 →
    (∀ t : ℝ, HasDerivAt (fun s => -Real.exp (-lam * (s - t0))) (expLifetimePDF lam t0 t) t) ∧
    Filter.Tendsto (fun T => 1 - Real.exp (-lam * (T - t0))) Filter.atTop (nhds 1) ∧
    0 ≤ gillespieWaitTime lam r1 ∧
    Real.exp (-lam * ((t0 + gillespieWaitTime lam r1) - t0)) = r1 ∧
    gillespieDtPrinted lam r1 t0 - ((t0 + gillespieWaitTime lam r1) - t0) = -t0 ∧
    (gillespieDtPrinted lam r1 t0 < 0 ↔ Real.exp (-lam * t0) < r1)) ∧
  (gillespieWaitTime 2000 (Real.exp (-1)) = 1 / 2000 ∧
   gillespieDtPrinted 2000 (Real.exp (-1)) 1 = -(1999 / 2000 : ℝ) ∧
   gillespieDtPrinted 2000 (Real.exp (-1)) 1 < 0 ∧
   ∀ lam B : ℝ, 0 < lam → ∃ r1 : ℝ, 0 < r1 ∧ r1 ≤ 1 ∧ B < gillespieWaitTime lam r1) ∧
  (∀ (M : ℕ) (psi : Fin M → ℝ) (r2 : ℝ),
    (∀ z, 0 ≤ psi z) → 0 < r2 → r2 ≤ ∑ z : Fin M, psi z →
    ∃! mu : Fin M,
      cumPropensity psi mu.val < r2 ∧ r2 ≤ cumPropensity psi (mu.val + 1) ∧ 0 < psi mu) ∧
  (let psi0 : Fin 2 → ℝ := ![0, 5]
   (0 : ℝ) ≤ psi0 0 ∧ psi0 0 = 0 ∧
   (∀ r2 : ℝ, 0 < r2 → r2 ≤ ∑ z : Fin 2, psi0 z →
     cumPropensity psi0 1 < r2 ∧ r2 ≤ cumPropensity psi0 2 ∧ 0 < psi0 1)) ∧
  (∀ Cm gtot Vinf V0 t0 t : ℝ, 0 < Cm → 0 < gtot → t0 ≤ t →
    HasDerivAt (affineVoltageSol Cm gtot Vinf V0 t0)
      (-(gtot / Cm) * (affineVoltageSol Cm gtot Vinf V0 t0 t - Vinf)) t ∧
    min V0 Vinf ≤ affineVoltageSol Cm gtot Vinf V0 t0 t ∧
    affineVoltageSol Cm gtot Vinf V0 t0 t ≤ max V0 Vinf) ∧
  (200000 = 64 * 3125 ∧ 64 = 2 ^ 6)

/-- Statement 4: Type-I Hodgkin-Huxley parameterization (Eqs. `(4)-(5)`, Tables 1-2, Sec. 3.3):
    exact equivalence with verbatim Table 2 formulas, strict positivity, removable-singularity
    limits, global monotonicity of all 6 rate functions and steady-state gating curves,
    inward trapping box, strict `I_ss^{noK} < I_ss^{full}` inequality for `V > E_K`,
    rigorous IVT + extreme-value proofs of resting potential `V_r(0) in (-64, -63) mV`,
    unstable equilibrium `V_u(0) in (-59, -55) mV`, saddle-node bifurcation `(V_c, I_c)`
    with `I_c > 0.35 uA/cm^2` and `dI_ss/dV(V_c) = 0`, uniform subthreshold `K+` negligibility
    vs suprathreshold dominance, and blocked-`K+` pinned fixed point `V_supra in (-10, -7) mV`. -/
def StatementTypeIHHRatePositivityAndBlockedKSubthreshold : Prop :=
  ((∀ V : ℝ, V ≠ -50 → alphaN V = -(32 / 1000 : ℝ) * (V + 50) / (Real.exp (-((V + 50) / 5)) - 1)) ∧
   (∀ V : ℝ, V ≠ -52 → alphaM V = -(32 / 100 : ℝ) * (V + 52) / (Real.exp (-((V + 52) / 4)) - 1)) ∧
   (∀ V : ℝ, V ≠ -25 → betaM V = (28 / 100 : ℝ) * (V + 25) / (Real.exp ((V + 25) / 5) - 1)) ∧
   Filter.Tendsto alphaN (nhds (-50)) (nhds (4 / 25)) ∧
   Filter.Tendsto alphaM (nhds (-52)) (nhds (32 / 25)) ∧
   Filter.Tendsto betaM (nhds (-25)) (nhds (7 / 5))) ∧
  (∀ V : ℝ,
    0 < alphaN V ∧ 0 < betaN V ∧ 0 < alphaM V ∧ 0 < betaM V ∧ 0 < alphaH V ∧ 0 < betaH V ∧
    0 < mInf V ∧ mInf V < 1 ∧ 0 < hInf V ∧ hInf V < 1 ∧ 0 < nInf V ∧ nInf V < 1) ∧
  (StrictMono alphaN ∧ StrictAnti betaN ∧ StrictMono nInf ∧
   StrictMono alphaM ∧ StrictAnti betaM ∧ StrictMono mInf ∧
   StrictAnti alphaH ∧ StrictMono betaH ∧ StrictAnti hInf) ∧
  (∀ V m h n : ℝ, 0 ≤ m → m ≤ 1 → 0 ≤ h → h ≤ 1 → 0 ≤ n → n ≤ 1 →
    0 < gateODE (alphaM V) (betaM V) 0 ∧ gateODE (alphaM V) (betaM V) 1 < 0 ∧
    0 < gateODE (alphaH V) (betaH V) 0 ∧ gateODE (alphaH V) (betaH V) 1 < 0 ∧
    0 < gateODE (alphaN V) (betaN V) 0 ∧ gateODE (alphaN V) (betaN V) 1 < 0 ∧
    0 < hhVDot 0 hhEK m h n ∧ hhVDot 0 hhENa m h n < 0) ∧
  (∀ V : ℝ, hhEK < V → steadyOutwardBlockedK V < steadyOutwardFull V) ∧
  (steadyOutwardFull (-64) < 0 ∧ 0 < steadyOutwardFull (-63) ∧
   (35 / 100 : ℝ) < steadyOutwardFull (-60) ∧ steadyOutwardFull (-55) < 0 ∧
   (∃ Vr : ℝ, -64 < Vr ∧ Vr < -63 ∧ steadyOutwardFull Vr = 0) ∧
   (∃ Vu : ℝ, -59 < Vu ∧ Vu < -55 ∧ steadyOutwardFull Vu = 0) ∧
   (∃ Vc : ℝ, -63 < Vc ∧ Vc < -55 ∧
     (35 / 100 : ℝ) < steadyOutwardFull Vc ∧
     deriv steadyOutwardFull Vc = 0)) ∧
  ((∀ V : ℝ, -65 ≤ V → V ≤ -59 → 0 < -currK V (nInf V) ∧ -currK V (nInf V) < 3 / 100) ∧
   500 < -currK (-7) (nInf (-7))) ∧
  (steadyOutwardBlockedK (-10) < 0 ∧ 0 < steadyOutwardBlockedK (-7) ∧
   ∃ Vsupra : ℝ, -10 < Vsupra ∧ Vsupra < -7 ∧ steadyOutwardBlockedK Vsupra = 0)

/-- Statement 5: General 4D Hodgkin-Huxley arrow-matrix Jacobian determinant identity
    `det(J_4) = (r_m r_h r_n / C_m) * g_ss` (and 3D blocked-`K+` analog plus phase-space
    volume contraction), exact Type-I saddle-node normal form equilibrium dichotomy
    (`I_ex <, =, > I_c`), exact `(I_c - I_ex)^(-1/2)` critical slowing down and
    Ornstein-Uhlenbeck subthreshold variance amplification (`propto A^(-1) (I_c - I_ex)^(-1/2)`),
    and exact `(I_c - I_ex)^(3/2)` Kramers potential escape barrier. -/
def StatementSaddleNodeArrowJacobianAndCriticalSlowingDown : Prop :=
  (∀ Cm gtot bm bh bn rm rh rn sm sh sn : ℝ, 0 < Cm → 0 < rm → 0 < rh → 0 < rn →
    let gss := gtot - Cm * (bm * sm + bh * sh + bn * sn)
    let J4 := hhJacobian4 Cm gtot bm bh bn rm rh rn sm sh sn
    J4.det = (rm * rh * rn / Cm) * gss ∧
    (J4.det = 0 ↔ gss = 0) ∧
    (0 < J4.det ↔ 0 < gss) ∧
    (J4.det < 0 ↔ gss < 0) ∧
    J4.trace = -(gtot / Cm) - rm - rh - rn ∧
    (0 < gtot → J4.trace < 0)) ∧
  (∀ Cm gtot bm bh rm rh sm sh : ℝ, 0 < Cm → 0 < rm → 0 < rh →
    let gss3 := gtot - Cm * (bm * sm + bh * sh)
    let J3 := hhJacobian3 Cm gtot bm bh rm rh sm sh
    J3.det = -(rm * rh / Cm) * gss3 ∧
    (J3.det = 0 ↔ gss3 = 0) ∧
    (J3.det < 0 ↔ 0 < gss3)) ∧
  (∀ Cm a Vc Ic Iex : ℝ, 0 < Cm → 0 < a →
    (Iex < Ic →
      snRestV a Vc Ic Iex < Vc ∧ Vc < snThreshV a Vc Ic Iex ∧
      (∀ V : ℝ, snNormalForm Cm a Vc Ic Iex V = 0 ↔
        V = snRestV a Vc Ic Iex ∨ V = snThreshV a Vc Ic Iex) ∧
      HasDerivAt (snNormalForm Cm a Vc Ic Iex) (snEigenvalueRest Cm a Ic Iex)
        (snRestV a Vc Ic Iex) ∧
      snEigenvalueRest Cm a Ic Iex < 0 ∧
      HasDerivAt (snNormalForm Cm a Vc Ic Iex) (-snEigenvalueRest Cm a Ic Iex)
        (snThreshV a Vc Ic Iex) ∧
      0 < -snEigenvalueRest Cm a Ic Iex ∧
      snRecoveryTime Cm a Ic Iex = 1 / |snEigenvalueRest Cm a Ic Iex|) ∧
    (Iex = Ic →
      (∀ V : ℝ, snNormalForm Cm a Vc Ic Iex V = 0 ↔ V = Vc) ∧
      HasDerivAt (snNormalForm Cm a Vc Ic Iex) 0 Vc) ∧
    (Ic < Iex →
      ∀ V : ℝ, (Iex - Ic) / Cm ≤ snNormalForm Cm a Vc Ic Iex V ∧
        0 < snNormalForm Cm a Vc Ic Iex V)) ∧
  (∀ Cm a D0 A1 A2 Vc Ic I1 I2 : ℝ,
    0 < Cm → 0 < a → 0 < D0 → 0 < A1 → A1 < A2 → I1 < I2 → I2 < Ic →
    snRestV a Vc Ic I1 < snRestV a Vc Ic I2 ∧
    snThreshV a Vc Ic I2 < snThreshV a Vc Ic I1 ∧
    snRecoveryTime Cm a Ic I1 < snRecoveryTime Cm a Ic I2 ∧
    snOUVariance Cm a D0 A1 Ic I1 < snOUVariance Cm a D0 A1 Ic I2 ∧
    snOUVariance Cm a D0 A2 Ic I1 < snOUVariance Cm a D0 A1 Ic I1 ∧
    snOUVariance Cm a D0 A1 Ic I2 / snOUVariance Cm a D0 A1 Ic I1 =
      Real.sqrt ((Ic - I1) / (Ic - I2))) ∧
  (∀ a Vc Ic Iex : ℝ, 0 < a → Iex < Ic →
    (∀ V : ℝ, HasDerivAt (snPotential a Vc Ic Iex)
      (-((a / 2) * (V - Vc) ^ 2 - (Ic - Iex))) V) ∧
    snPotential a Vc Ic Iex (snThreshV a Vc Ic Iex) -
      snPotential a Vc Ic Iex (snRestV a Vc Ic Iex) =
      (4 / 3 : ℝ) * Real.sqrt (2 / a) * (Ic - Iex) * Real.sqrt (Ic - Iex) ∧
    0 < snPotential a Vc Ic Iex (snThreshV a Vc Ic Iex) -
      snPotential a Vc Ic Iex (snRestV a Vc Ic Iex))

theorem nonvacuous :
    ∃ (u z phiR : ℝ),
      1 < u ∧ 1 < z ∧ 0 < phiR ∧
      mcfExponent z = 3 / 2 ∧
      mcfCrossover u (mcfExponent z) = 1 / 2 ∧
      hhRhoNa * hhArea = 1800 ∧
      hhRhoK * hhArea = 540 ∧
      gillespieDtPrinted 2000 (Real.exp (-1)) 1 < 0 := by
  refine ⟨4, 3, 1, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mcfExponent; norm_num
  · unfold mcfCrossover mcfExponent
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hrew : -((3 : ℝ) / (3 - 1) - 1) = -(1 / 2 : ℝ) := by norm_num
    rw [hrew, h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  · unfold hhRhoNa hhArea; norm_num
  · unfold hhRhoK hhArea; norm_num
  · unfold gillespieDtPrinted gillespieWaitTime
    rw [← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num

end BioProblems.StochasticHHCriticalIntermittency
