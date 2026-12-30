import Mathlib

/-!
# Mathematical Investigation of IP3-Dependent Calcium Dynamics in Astrocytes

Formal specification for G. Handy, M. Taheri, J. A. White, and A. Borisyuk (2017),
*Journal of Computational Neuroscience* 42:257–273 (DOI:10.1007/s10827-017-0640-1,
PMID:28353176, PMC5756620).

Encodes and audits all 16 display equations (Appendix Eqs. (1)–(4), FD1–FD16), Table 1
parameters, channel-blocker perturbations, and verified published errata:
1. **Coordinate Equivalence, Positive Invariance, Dissipativity & Basal Equilibrium**
   (Eqs. (1)–(3), FD1, FD4–FD14, Sect. 2, 3.1.1, 3.2.1, 3.2.4, 3.3.3): exact equivalence
   between `(c, c_tot, h)` and `(c, c_ER, h)` under `c_ER = (c_tot - c) * gamma`, exact
   partial-flux identity `dc/dt = J_partial + delta * J_SOC`, inward-pointing positive
   invariance of `{c >= 0, c_ER >= 0, h in [0, 1]}`, global dissipativity & Thapsigargin
   Phase III washout Lyapunov decay, exact invariance of equilibria `(c*, c_ER*, h*)` under
   `gamma, delta, a2`, universal `p`-independent bounds `c_min < c* < c_diag < c_max` and
   `c_ER* > c*`, existence for all `p >= 0`, and strict uniqueness at resting state `p = 0`.
2. **Exact 3D Jacobian Saddle-Node Reduction, Resting Stability & Verbatim FD7 `h^3`-Omission Erratum**
   (Eqs. (1)–(3), FD7–FD14, Sect. 3.1, 4.5): exact coordinate similarity
   `T * J_ctot * T⁻¹ = J_cER`, exact determinant identity
   `det(J) = gamma * delta * J_SOC'(c_ER*) * (-a2 * (Q2(p) + c*)) * dF_eq/dc` giving
   `det(J) = 0 <-> dF_eq/dc = 0` for `v_SOC > 0` and strict negativity `det(J) < 0` for
   `v_SOC = 0`, unconditional Routh-Hurwitz stability of the resting state `p = 0`, and
   verbatim audit of Appendix FD7's omission of the Li-Rinzel inactivation factor `h^3`
   (decoupling `h` and `a2` from `(c, c_tot)` in block lower-triangular form).
3. **Complete SOC Block (`v_SOC = 0`): Cubic Nullcline Erratum & High-IP3 Hopf Bifurcation Audit**
   (Sect. 3.2.1–3.2.2, FD2, Fig. 4E, Table 1): refutation of Sect. 3.2.1's claim that
   setting `J_SOC = 0` produces a "quartic" with a "unique solution" (it is a cubic of
   degree 3, with 3 distinct real roots on Table 1, unique only on `[0, ∞)`), exact
   `p`-independence of `c* = c_0*` and strict decrease of `c_ER*(p)`, exact factored trace
   identity, and formal refutation of Sect. 3.2.2's unqualified claim that sustained
   oscillations require `v_SOC > 0`: for exact Table 1 parameters at `v_SOC = 0`, `c2(0) > 0`,
   `H2(0) > 0`, `tr(J(100)) > 0`, and `det(J(p)) < 0` for all `p >= 0`, forcing a genuine
   Hopf bifurcation `p_H in (0, 100)` with purely imaginary eigenvalues `±i * sqrt(c1(p_H))`.
4. **Non-Competitive Blocker Comparative Statics & Verbatim FD12 SOC Hill-Exponent Erratum**
   (Sect. 3.2–3.3, 4.4, FD3, FD12, Table 1): exact resting-state comparative statics under
   non-competitive blockers of SOC, PMCA, SERCA, and `v_in` (including SERCA-block ER
   depletion with rising `c*` and falling `c_ER*`), IP3 monotonicity of `Q2(p)`, `h_inf`, and
   `m_inf^3 * h_inf^3` for `d1 < d3`, exact crossover identity
   `J_SOC^(2) - J_SOC^(4) = v_SOC * k^2 * c_ER^2 * (c_ER^2 - k^2) / ((k^2 + c_ER^2)(k^4 + c_ER^4))`
   and double Hill steepness at `c_ER = k_SOC`, plus exact proof on Table 1 that
   `c_ER,basal* > k_SOC = 90`, proving verbatim FD12 (`n = 2`, vs Cao et al. 2014's `n = 4`
   used in the numerical bifurcation curves) strictly inflates both basal `c*` and `c_ER*`.
5. **Explicit IP3 Transient Waveform (Eq. (4), FD15–FD16) & Cumulative Exposure Monotonicity**
   (Sect. 2.1, 3.1.1, FD15–FD16, Table 1): global continuity, exact decay-domain dichotomy
   (`r_dec > 0 <-> A > 0.005`), strict unimodality and peak `A` at `t* + d_rise`, exact
   calibration `p(t* + d_rise + d_decay) = 0.005`, non-differentiable corners at `t*` and
   `t* + d_rise`, closed-form rising and decaying AUC integrals, sharp bounds
   `(1/2) A d_rise < AUC_rise < A d_rise`, and strict monotonicity of `AUC_rise` in `r_rise`.
-/

namespace BioProblems.AstrocyteIP3CalciumDynamics

/-- Biophysical parameters of the Handy–Taheri–White–Borisyuk (2017) open-cell astrocyte
    IP3-dependent calcium ODE model (Table 1, Appendix Eqs. (1)–(3)). -/
structure AstroParams where
  gamma : ℝ
  vIP3R : ℝ
  vERLeak : ℝ
  vIn : ℝ
  kOut : ℝ
  vSERCA : ℝ
  kSERCA : ℝ
  vPMCA : ℝ
  kPMCA : ℝ
  vSOC : ℝ
  kSOC : ℝ
  delta : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  d5 : ℝ
  a2 : ℝ

/-- Biophysical admissibility allowing exact non-competitive channel knockouts
    (`vIn, vSERCA, vPMCA, vSOC >= 0`) while keeping intrinsic geometry and binding constants positive. -/
def AstroParams.Valid (P : AstroParams) : Prop :=
  0 < P.gamma ∧ 0 < P.vIP3R ∧ 0 < P.vERLeak ∧ 0 ≤ P.vIn ∧ 0 < P.kOut ∧
  0 ≤ P.vSERCA ∧ 0 < P.kSERCA ∧ 0 ≤ P.vPMCA ∧ 0 < P.kPMCA ∧
  0 ≤ P.vSOC ∧ 0 < P.kSOC ∧ 0 < P.delta ∧
  0 < P.d1 ∧ 0 < P.d2 ∧ 0 < P.d3 ∧ 0 < P.d5 ∧ 0 < P.a2

/-- Exact published Table 1 parameters of Handy et al. (2017) (PMC5756620). -/
noncomputable def table1Params : AstroParams :=
  { gamma := 54054 / 10000
    vIP3R := 222 / 1000
    vERLeak := 2 / 1000
    vIn := 5 / 100
    kOut := 12 / 10
    vSERCA := 9 / 10
    kSERCA := 1 / 10
    vPMCA := 10
    kPMCA := 25 / 10
    vSOC := 157 / 100
    kSOC := 90
    delta := 2 / 10
    d1 := 13 / 100
    d2 := 1049 / 1000
    d3 := 9434 / 10000
    d5 := 8234 / 100000
    a2 := 4 / 100 }

/-- Exact Table 1 parameter set under complete SOC channel block (`v_SOC = 0`, Sect. 3.2.2). -/
noncomputable def table1NoSOC : AstroParams :=
  { table1Params with vSOC := 0 }

/-- ER calcium concentration `c_ER = (c_tot - c) * gamma` (Appendix below Eq. (3)). -/
def cEROf (P : AstroParams) (c ctot : ℝ) : ℝ :=
  (ctot - c) * P.gamma

/-- Inverse coordinate map `c_tot = c + c_ER / gamma`. -/
noncomputable def ctotOf (P : AstroParams) (c cER : ℝ) : ℝ :=
  c + cER / P.gamma

/-- IP3 activation gate `m_∞(p) = p / (p + d_1)` (Appendix FD8). -/
noncomputable def mInf (P : AstroParams) (p : ℝ) : ℝ :=
  p / (p + P.d1)

/-- Cytosolic Ca2+ activation gate `n_∞(c) = c / (c + d_5)` (Appendix FD8). -/
noncomputable def nInf (P : AstroParams) (c : ℝ) : ℝ :=
  c / (c + P.d5)

/-- IP3-dependent Ca2+ inactivation dissociation constant `Q_2(p) = d_2 (p + d_1) / (p + d_3)`
    (Appendix FD9, correcting capital `P` typo). -/
noncomputable def q2Fn (P : AstroParams) (p : ℝ) : ℝ :=
  P.d2 * (p + P.d1) / (p + P.d3)

/-- Equilibrium IP3R inactivation gate `h_∞(c, p) = Q_2(p) / (Q_2(p) + c)` (Appendix FD9). -/
noncomputable def hInf (P : AstroParams) (c p : ℝ) : ℝ :=
  q2Fn P p / (q2Fn P p + c)

/-- IP3R inactivation time constant `tau_h(c, p) = 1 / (a_2 (Q_2(p) + c))` (Appendix FD9). -/
noncomputable def tauH (P : AstroParams) (c p : ℝ) : ℝ :=
  1 / (P.a2 * (q2Fn P p + c))

/-- Li-Rinzel IP3R open conductance `g_IP3R(c, p, h) = v_IP3R m_∞(p)^3 n_∞(c)^3 h^3`. -/
noncomputable def gIP3R (P : AstroParams) (c p h : ℝ) : ℝ :=
  P.vIP3R * mInf P p ^ 3 * nInf P c ^ 3 * h ^ 3

/-- Restored Li-Rinzel IP3R flux `J_IP3R(c, c_ER, p, h) = v_IP3R m_∞(p)^3 n_∞(c)^3 h^3 (c_ER - c)`. -/
noncomputable def jIP3R (P : AstroParams) (c cER p h : ℝ) : ℝ :=
  gIP3R P c p h * (cER - c)

/-- Verbatim Appendix FD7 printed IP3R flux omitting `h^3`:
    `J_IP3R^verbatim(c, c_ER, p) = v_IP3R m_∞(p)^3 n_∞(c)^3 (c_ER - c)`. -/
noncomputable def jIP3RVerbatim (P : AstroParams) (c cER p : ℝ) : ℝ :=
  P.vIP3R * mInf P p ^ 3 * nInf P c ^ 3 * (cER - c)

/-- ER-to-cytosol leak flux `J_ER_leak(c, c_ER) = v_ER_leak (c_ER - c)` (Appendix FD13). -/
def jERLeak (P : AstroParams) (c cER : ℝ) : ℝ :=
  P.vERLeak * (cER - c)

/-- SERCA pump Hill flux `J_SERCA(c) = v_SERCA c^(7/4) / (c^(7/4) + k_SERCA^(7/4))`
    (Appendix FD10, `1.75 = 7/4`). -/
noncomputable def jSERCA (P : AstroParams) (c : ℝ) : ℝ :=
  P.vSERCA * c ^ (7 / 4 : ℝ) / (c ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ))

/-- Exact derivative `J_SERCA'(c)` for `c > 0`. -/
noncomputable def jSERCADeriv (P : AstroParams) (c : ℝ) : ℝ :=
  (7 / 4 : ℝ) * P.vSERCA * c ^ (3 / 4 : ℝ) * P.kSERCA ^ (7 / 4 : ℝ) /
    (c ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ)) ^ 2

/-- PMCA pump Hill flux `J_PMCA(c) = v_PMCA c^2 / (c^2 + k_PMCA^2)` (Appendix FD11). -/
noncomputable def jPMCA (P : AstroParams) (c : ℝ) : ℝ :=
  P.vPMCA * c ^ 2 / (c ^ 2 + P.kPMCA ^ 2)

/-- Exact derivative `J_PMCA'(c)`. -/
noncomputable def jPMCADeriv (P : AstroParams) (c : ℝ) : ℝ :=
  2 * P.vPMCA * c * P.kPMCA ^ 2 / (c ^ 2 + P.kPMCA ^ 2) ^ 2

/-- Store-operated calcium (SOC) reverse Hill flux parameterized by Hill exponent `n`
    (`n = 2` verbatim Appendix FD12; `n = 4` Cao et al. 2014 / Handy et al. simulations). -/
noncomputable def jSOC (n : ℕ) (P : AstroParams) (cER : ℝ) : ℝ :=
  P.vSOC * P.kSOC ^ n / (P.kSOC ^ n + cER ^ n)

/-- Exact derivative `J_SOC'(c_ER)` for `n >= 1`. -/
noncomputable def jSOCDeriv (n : ℕ) (P : AstroParams) (cER : ℝ) : ℝ :=
  -(n : ℝ) * P.vSOC * P.kSOC ^ n * cER ^ (n - 1) / (P.kSOC ^ n + cER ^ n) ^ 2

/-- Additional plasma-membrane flux `J_ECS_add(c) = v_in - k_out * c` (Appendix FD14). -/
def jECSAdd (P : AstroParams) (c : ℝ) : ℝ :=
  P.vIn - P.kOut * c

/-- Net SOC-independent plasma-membrane efflux `phi(c) = k_out * c + J_PMCA(c) - v_in`. -/
noncomputable def phiPM (P : AstroParams) (c : ℝ) : ℝ :=
  P.kOut * c + jPMCA P c - P.vIn

/-- Exact derivative `phi'(c) = k_out + J_PMCA'(c)`. -/
noncomputable def phiPMDeriv (P : AstroParams) (c : ℝ) : ℝ :=
  P.kOut + jPMCADeriv P c

/-- Exact cubic clearing denominators of `J_ECS_add(c) - J_PMCA(c) = 0` at `v_SOC = 0` (Sect. 3.2.1). -/
def socZeroCubic (P : AstroParams) (c : ℝ) : ℝ :=
  P.kOut * c ^ 3 + (P.vPMCA - P.vIn) * c ^ 2 + P.kOut * P.kPMCA ^ 2 * c - P.vIn * P.kPMCA ^ 2

/-- Total plasma-membrane flux `J_PM = J_ECS_add(c) - J_PMCA(c) + J_SOC(c_ER)`. -/
noncomputable def jPM (n : ℕ) (P : AstroParams) (c cER : ℝ) : ℝ :=
  jECSAdd P c - jPMCA P c + jSOC n P cER

/-- Net ER-to-cytosol flux `J_ER_net = J_IP3R + J_ER_leak - J_SERCA`. -/
noncomputable def jERNet (P : AstroParams) (c cER p h : ℝ) : ℝ :=
  jIP3R P c cER p h + jERLeak P c cER - jSERCA P c

/-- Partial flux sum `J_partial` defined in Sect. 3.2.1 (FD1). -/
noncomputable def jPartial (P : AstroParams) (c cER p h : ℝ) : ℝ :=
  jERNet P c cER p h + P.delta * (jECSAdd P c - jPMCA P c)

/-- Right-hand side `dc/dt` of Eq. (1) in `(c, c_tot, h)` coordinates. -/
noncomputable def rhsC (n : ℕ) (P : AstroParams) (p c ctot h : ℝ) : ℝ :=
  jERNet P c (cEROf P c ctot) p h + P.delta * jPM n P c (cEROf P c ctot)

/-- Right-hand side `dc_tot/dt` of Eq. (2) in `(c, c_tot, h)` coordinates. -/
noncomputable def rhsCtot (n : ℕ) (P : AstroParams) (c ctot : ℝ) : ℝ :=
  P.delta * jPM n P c (cEROf P c ctot)

/-- Right-hand side `dh/dt` of Eq. (3). -/
noncomputable def rhsH (P : AstroParams) (p c h : ℝ) : ℝ :=
  (hInf P c p - h) / tauH P c p

/-- Induced ER calcium ODE right-hand side `dc_ER/dt = gamma * (dc_tot/dt - dc/dt)`. -/
noncomputable def rhsCER (P : AstroParams) (p c cER h : ℝ) : ℝ :=
  -P.gamma * jERNet P c cER p h

/-- Inverted `c_tot`-nullcline `c_ER = Psi_n(c) = k_SOC * (v_SOC / phi(c) - 1)^(1/n)`
    defined on `{c >= 0 | 0 < phi(c) < v_SOC}`. -/
noncomputable def psiER (n : ℕ) (P : AstroParams) (c : ℝ) : ℝ :=
  P.kSOC * (P.vSOC / phiPM P c - 1) ^ (1 / (n : ℝ))

/-- Reduced 1D steady-state residual `F_eq(c; p) = J_ER_net(c, Psi_n(c), p, h_∞(c, p))`. -/
noncomputable def fEq (n : ℕ) (P : AstroParams) (p c : ℝ) : ℝ :=
  jERNet P c (psiER n P c) p (hInf P c p)

/-- Linear coordinate-change matrix `T : (c, c_tot, h) ↦ (c, (c_tot - c) * gamma, h)`. -/
def coordTransform (gamma : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; -gamma, gamma, 0; 0, 0, 1]

/-- Inverse coordinate-change matrix `T⁻¹ : (c, c_ER, h) ↦ (c, c + c_ER / gamma, h)`. -/
noncomputable def coordTransformInv (gamma : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1, 1 / gamma, 0; 0, 0, 1]

/-- Symbolic 3×3 Jacobian in `(c, c_tot, h)` coordinates expressed via partial derivatives
    `ac = ∂_c J_ER_net`, `aE = ∂_{cER} J_ER_net`, `ah = ∂_h J_ER_net`,
    `bc = -phi'(c)`, `bE = J_SOC'(c_ER)`, `nc = ∂_c rhsH`, `nh = ∂_h rhsH`. -/
def jacCtot (gamma delta ac aE ah bc bE nc nh : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ac - gamma * aE + delta * (bc - gamma * bE), gamma * (aE + delta * bE), ah;
     delta * (bc - gamma * bE), gamma * delta * bE, 0;
     nc, 0, nh]

/-- Symbolic 3×3 Jacobian in `(c, c_ER, h)` coordinates. -/
def jacCER (gamma delta ac aE ah bc bE nc nh : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ac + delta * bc, aE + delta * bE, ah;
     -gamma * ac, -gamma * aE, -gamma * ah;
     nc, 0, nh]

/-- Monic characteristic polynomial coefficients `λ³ + c₂ λ² + c₁ λ + c₀` of `jacCER`
    (equivalently `jacCtot`), together with the Routh-Hurwitz Hopf invariant `H₂ = c₂ c₁ - c₀`. -/
def charC2 (gamma delta ac aE bc nh : ℝ) : ℝ :=
  -(ac + delta * bc - gamma * aE + nh)

def charC1 (gamma delta ac aE ah bc bE nc nh : ℝ) : ℝ :=
  gamma * delta * (ac * bE - aE * bc) +
    (ac + delta * bc - gamma * aE) * nh - ah * nc

def charC0 (gamma delta ac aE ah bc bE nc nh : ℝ) : ℝ :=
  -gamma * delta * (-aE * bc * nh + bE * (ac * nh - ah * nc))

def routhH2 (gamma delta ac aE ah bc bE nc nh : ℝ) : ℝ :=
  charC2 gamma delta ac aE bc nh * charC1 gamma delta ac aE ah bc bE nc nh -
    charC0 gamma delta ac aE ah bc bE nc nh

/-- Closed-form equilibrium ER calcium at `v_SOC = 0` given the unique positive root `c0`
    of `phi(c0) = 0`: `c_ER*(p) = c0 + J_SERCA(c0) / (g_IP3R(c0, p, h_∞(c0, p)) + v_ER_leak)`. -/
noncomputable def socZeroCER (P : AstroParams) (c0 p : ℝ) : ℝ :=
  c0 + jSERCA P c0 / (gIP3R P c0 p (hInf P c0 p) + P.vERLeak)

/-- Exact partial derivative `∂_c J_ER_net` at equilibrium `(c, c_ER, p, h_∞(c, p))`. -/
noncomputable def equilAc (P : AstroParams) (p c cER : ℝ) : ℝ :=
  let h := hInf P c p
  let dgdc := 3 * P.vIP3R * mInf P p ^ 3 * nInf P c ^ 2 * (P.d5 / (c + P.d5) ^ 2) * h ^ 3
  dgdc * (cER - c) - (gIP3R P c p h + P.vERLeak) - jSERCADeriv P c

/-- Exact partial derivative `∂_{cER} J_ER_net = g_IP3R + v_ER_leak`. -/
noncomputable def equilAE (P : AstroParams) (p c : ℝ) : ℝ :=
  gIP3R P c p (hInf P c p) + P.vERLeak

/-- Exact partial derivative `∂_h J_ER_net` at equilibrium `(c, c_ER, p, h_∞(c, p))`. -/
noncomputable def equilAh (P : AstroParams) (p c cER : ℝ) : ℝ :=
  let h := hInf P c p
  3 * P.vIP3R * mInf P p ^ 3 * nInf P c ^ 3 * h ^ 2 * (cER - c)

/-- Exact characteristic polynomial coefficients and Routh-Hurwitz invariant at `v_SOC = 0`. -/
noncomputable def socZeroC2 (P : AstroParams) (c0 p : ℝ) : ℝ :=
  charC2 P.gamma P.delta (equilAc P p c0 (socZeroCER P c0 p)) (equilAE P p c0)
    (-phiPMDeriv P c0) (-P.a2 * (q2Fn P p + c0))

noncomputable def socZeroC1 (P : AstroParams) (c0 p : ℝ) : ℝ :=
  charC1 P.gamma P.delta (equilAc P p c0 (socZeroCER P c0 p)) (equilAE P p c0)
    (equilAh P p c0 (socZeroCER P c0 p)) (-phiPMDeriv P c0) 0
    (-P.a2 * hInf P c0 p) (-P.a2 * (q2Fn P p + c0))

noncomputable def socZeroC0 (P : AstroParams) (c0 p : ℝ) : ℝ :=
  charC0 P.gamma P.delta (equilAc P p c0 (socZeroCER P c0 p)) (equilAE P p c0)
    (equilAh P p c0 (socZeroCER P c0 p)) (-phiPMDeriv P c0) 0
    (-P.a2 * hInf P c0 p) (-P.a2 * (q2Fn P p + c0))

noncomputable def socZeroH2 (P : AstroParams) (c0 p : ℝ) : ℝ :=
  routhH2 P.gamma P.delta (equilAc P p c0 (socZeroCER P c0 p)) (equilAE P p c0)
    (equilAh P p c0 (socZeroCER P c0 p)) (-phiPMDeriv P c0) 0
    (-P.a2 * hInf P c0 p) (-P.a2 * (q2Fn P p + c0))

/-- Rising-phase asymptote `S_∞ = A / (1 - exp(-r_rise * d_rise))` (Appendix FD16). -/
noncomputable def ip3SInf (A rRise dRise : ℝ) : ℝ :=
  A / (1 - Real.exp (-(rRise * dRise)))

/-- Exponential decay rate `r_dec = -(1 / d_decay) * log(0.005 / A)` (Appendix FD16). -/
noncomputable def ip3RDec (A dDecay : ℝ) : ℝ :=
  -(1 / dDecay) * Real.log ((1 / 200 : ℝ) / A)

/-- Explicit piecewise IP3 concentration waveform `p(t)` (Appendix Eq. (4), FD15). -/
noncomputable def ip3Wave (tStar A rRise dRise dDecay t : ℝ) : ℝ :=
  if t < tStar then 0
  else if t < tStar + dRise then
    ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar)))
  else
    A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise)))

/-- Closed-form rising-phase cumulative IP3 exposure `∫_{t*}^{t* + d_rise} p(t) dt`. -/
noncomputable def ip3RiseAUC (A rRise dRise : ℝ) : ℝ :=
  ip3SInf A rRise dRise * dRise - A / rRise

/-- Closed-form decaying-phase cumulative IP3 exposure `∫_{t* + d_rise}^∞ p(t) dt`. -/
noncomputable def ip3DecayAUC (A dDecay : ℝ) : ℝ :=
  A * dDecay / Real.log (200 * A)

/-- **Statement 1**: Coordinate equivalence `(c, c_tot, h) <-> (c, c_ER, h)` (Eqs. (1)–(3)),
    exact `J_partial` flux decomposition (FD1), positive invariance of `{c >= 0, c_ER >= 0,
    h in [0, 1]}`, global dissipativity & Thapsigargin Phase III washout (Sect. 3.2.4),
    `gamma/delta/a2`-invariance of steady states (Sect. 3.3.3), universal `p`-independent
    equilibrium brackets (`c_min < c* < c_diag < c_max` and `c_ER* > c*`), existence for all
    `p >= 0`, and strict uniqueness of the basal resting state (`p = 0`). -/
def StatementCoordinateEquivalencePositiveInvarianceAndBasalEquilibrium : Prop :=
  -- (a) Exact coordinate equivalence and FD1 J_partial identity
  (∀ (n : ℕ) (P : AstroParams) (p c ctot cER h : ℝ),
    P.Valid →
    cEROf P c (ctotOf P c cER) = cER ∧
    ctotOf P c (cEROf P c ctot) = ctot ∧
    P.gamma * (rhsCtot n P c ctot - rhsC n P p c ctot h) =
      rhsCER P p c (cEROf P c ctot) h ∧
    rhsC n P p c ctot h = jPartial P c (cEROf P c ctot) p h + P.delta * jSOC n P (cEROf P c ctot)) ∧
  -- (b) Positive invariance of {c >= 0, c_ER >= 0, h in [0, 1]} and global dissipativity
  (∀ (n : ℕ) (P : AstroParams) (p c cER h : ℝ),
    P.Valid → 0 ≤ p → 0 ≤ c → 0 ≤ cER → 0 ≤ h → h ≤ 1 →
    0 ≤ rhsC n P p 0 (ctotOf P 0 cER) h ∧
    0 ≤ rhsCER P p c 0 h ∧
    0 < rhsH P p c 0 ∧
    rhsH P p c 1 ≤ 0 ∧
    rhsCtot n P c (ctotOf P c cER) ≤ P.delta * (P.vIn + P.vSOC - P.kOut * c)) ∧
  -- (c) Phase III Thapsigargin + zero extracellular Ca2+ (v_in = v_SOC = v_SERCA = 0, p = 0):
  --     strict c_tot washout Lyapunov decay and unique (0, 0) washout equilibrium
  (∀ (n : ℕ) (P : AstroParams) (c cER : ℝ),
    P.Valid → P.vIn = 0 → P.vSOC = 0 → P.vSERCA = 0 → 0 ≤ c → 0 ≤ cER →
    rhsCtot n P c (ctotOf P c cER) ≤ -(P.delta * P.kOut * c) ∧
    (0 < c → rhsCtot n P c (ctotOf P c cER) < 0) ∧
    ((rhsC n P 0 c (ctotOf P c cER) 1 = 0 ∧ rhsCtot n P c (ctotOf P c cER) = 0) ↔
      c = 0 ∧ cER = 0)) ∧
  -- (d) Exact equilibrium invariance under (gamma, delta, a2), universal bracket & existence for all p >= 0
  (∀ (n : ℕ) (P : AstroParams) (p : ℝ),
    P.Valid → 0 < n → 0 < P.vSOC → 0 < P.vSERCA → 0 ≤ p →
    (∃! cMin : ℝ, 0 ≤ cMin ∧ phiPM P cMin = 0) ∧
    (∃! cMax : ℝ, 0 < cMax ∧ phiPM P cMax = P.vSOC) ∧
    (∀ c cER h : ℝ, 0 ≤ c → 0 ≤ cER →
      ((rhsC n P p c (ctotOf P c cER) h = 0 ∧
        rhsCtot n P c (ctotOf P c cER) = 0 ∧
        rhsH P p c h = 0) ↔
       (h = hInf P c p ∧
        jSOC n P cER = phiPM P c ∧
        (gIP3R P c p h + P.vERLeak) * (cER - c) = jSERCA P c))) ∧
    (∀ cMin cMax : ℝ, 0 ≤ cMin → phiPM P cMin = 0 → 0 < cMax → phiPM P cMax = P.vSOC →
      cMin < cMax ∧
      (∀ c cER h : ℝ, 0 ≤ c → 0 ≤ cER →
        rhsC n P p c (ctotOf P c cER) h = 0 →
        rhsCtot n P c (ctotOf P c cER) = 0 →
        rhsH P p c h = 0 →
        cMin < c ∧ c < cMax ∧ c < cER ∧ cER = psiER n P c ∧
        jPartial P c cER p h = -(P.delta * jSOC n P cER)) ∧
      (∃ cStar : ℝ, cMin < cStar ∧ cStar < cMax ∧
        cStar < psiER n P cStar ∧
        rhsC n P p cStar (ctotOf P cStar (psiER n P cStar)) (hInf P cStar p) = 0 ∧
        rhsCtot n P cStar (ctotOf P cStar (psiER n P cStar)) = 0 ∧
        rhsH P p cStar (hInf P cStar p) = 0))) ∧
  -- (e) Strict uniqueness of the resting basal equilibrium (p = 0) for all positive parameters
  (∀ (n : ℕ) (P : AstroParams),
    P.Valid → 0 < n → 0 < P.vSOC → 0 < P.vSERCA →
    ∃! cStar : ℝ, 0 < cStar ∧ 0 < phiPM P cStar ∧ phiPM P cStar < P.vSOC ∧
      fEq n P 0 cStar = 0)

/-- **Statement 2**: Exact 3×3 Jacobian coordinate similarity `T J_ctot T⁻¹ = J_cER`, exact
    saddle-node determinant reduction `det(J) = gamma * delta * J_SOC'(c_ER*) *
    (-a2 * (Q2(p) + c*)) * dF_eq/dc`, unconditional resting-state (`p = 0`) Routh-Hurwitz
    stability, and verbatim audit of Appendix FD7's omission of `h^3` in `J_IP3R`. -/
def StatementJacobianSaddleNodeReductionAndRestingStability : Prop :=
  -- (a) Symbolic 3x3 Jacobian similarity, trace, determinant, and characteristic polynomial identities
  (∀ gamma delta ac aE ah bc bE nc nh lam : ℝ,
    gamma ≠ 0 →
    coordTransform gamma * coordTransformInv gamma = 1 ∧
    coordTransformInv gamma * coordTransform gamma = 1 ∧
    (coordTransform gamma).det = gamma ∧
    coordTransform gamma * jacCtot gamma delta ac aE ah bc bE nc nh * coordTransformInv gamma =
      jacCER gamma delta ac aE ah bc bE nc nh ∧
    Matrix.trace (jacCtot gamma delta ac aE ah bc bE nc nh) =
      -(charC2 gamma delta ac aE bc nh) ∧
    Matrix.trace (jacCER gamma delta ac aE ah bc bE nc nh) =
      -(charC2 gamma delta ac aE bc nh) ∧
    (jacCtot gamma delta ac aE ah bc bE nc nh).det =
      -(charC0 gamma delta ac aE ah bc bE nc nh) ∧
    (jacCER gamma delta ac aE ah bc bE nc nh).det =
      -(charC0 gamma delta ac aE ah bc bE nc nh) ∧
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jacCER gamma delta ac aE ah bc bE nc nh).det =
      lam ^ 3 + charC2 gamma delta ac aE bc nh * lam ^ 2 +
        charC1 gamma delta ac aE ah bc bE nc nh * lam +
        charC0 gamma delta ac aE ah bc bE nc nh) ∧
  -- (b) Exact saddle-node determinant identity for v_SOC > 0 and strict det(J) < 0 for v_SOC = 0
  (∀ (n : ℕ) (P : AstroParams) (p c : ℝ),
    P.Valid → 0 < n → 0 ≤ p → 0 < c →
    (0 < P.vSOC → 0 < phiPM P c → phiPM P c < P.vSOC →
      let cER := psiER n P c
      let ac := equilAc P p c cER
      let aE := equilAE P p c
      let ah := equilAh P p c cER
      let bc := -phiPMDeriv P c
      let bE := jSOCDeriv n P cER
      let nc := -P.a2 * hInf P c p
      let nh := -P.a2 * (q2Fn P p + c)
      let dFeq := ac + ah * (-(q2Fn P p / (q2Fn P p + c) ^ 2)) + aE * (phiPMDeriv P c / bE)
      HasDerivAt (fEq n P p) dFeq c ∧
      (jacCtot P.gamma P.delta ac aE ah bc bE nc nh).det =
        P.gamma * P.delta * bE * nh * dFeq ∧
      ((jacCtot P.gamma P.delta ac aE ah bc bE nc nh).det = 0 ↔ dFeq = 0)) ∧
    (∀ cER : ℝ,
      let ac := equilAc P p c cER
      let aE := equilAE P p c
      let ah := equilAh P p c cER
      let bc := -phiPMDeriv P c
      let nc := -P.a2 * hInf P c p
      let nh := -P.a2 * (q2Fn P p + c)
      (jacCtot P.gamma P.delta ac aE ah bc 0 nc nh).det =
        -(P.gamma * P.delta * P.a2 * (q2Fn P p + c) * phiPMDeriv P c * aE) ∧
      (jacCtot P.gamma P.delta ac aE ah bc 0 nc nh).det < 0)) ∧
  -- (c) Unconditional resting-state (p = 0) Routh-Hurwitz stability (even for v_SOC = 0, v_PMCA = 0, v_SERCA = 0)
  (∀ (n : ℕ) (P : AstroParams) (c cER : ℝ),
    P.Valid → 0 < n → 0 < c → 0 ≤ cER →
    let ac := equilAc P 0 c cER
    let aE := equilAE P 0 c
    let ah := equilAh P 0 c cER
    let bc := -phiPMDeriv P c
    let bE := jSOCDeriv n P cER
    let nc := -P.a2 * hInf P c 0
    let nh := -P.a2 * (q2Fn P 0 + c)
    ah = 0 ∧
    0 < charC2 P.gamma P.delta ac aE bc nh ∧
    0 < charC1 P.gamma P.delta ac aE ah bc bE nc nh ∧
    0 < charC0 P.gamma P.delta ac aE ah bc bE nc nh ∧
    0 < routhH2 P.gamma P.delta ac aE ah bc bE nc nh) ∧
  -- (d) Audit of Verbatim Appendix FD7 Erratum (omission of h^3 in J_IP3R):
  --     exact block-triangular decoupling of h and a2 + strict flux overestimation
  (∀ (P : AstroParams) (p c cER h gamma delta ac aE bc bE nc nh lam : ℝ),
    P.Valid →
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jacCER gamma delta ac aE 0 bc bE nc nh).det =
      (lam - nh) *
        (lam ^ 2 - (ac + delta * bc - gamma * aE) * lam + gamma * delta * (ac * bE - aE * bc)) ∧
    (0 < p → 0 < c → c < cER → 0 < h → h < 1 →
      jIP3R P c cER p h < jIP3RVerbatim P c cER p))

/-- **Statement 3**: Complete SOC channel block (`v_SOC = 0`, Sect. 3.2.1–3.2.2, FD2, Fig. 4E):
    refutation of Sect. 3.2.1's "quartic" and real-uniqueness claim (degree-3 cubic with 3
    distinct real roots on Table 1, unique only on `[0, ∞)`), exact `p`-invariance of `c* = c0*`
    and decrease of `c_ER*(p)`, exact factored trace identity, and formal refutation of
    Sect. 3.2.2's categorical claim that oscillations require `v_SOC > 0` via an exact
    Hopf crossing `p_H in (0, 100)` with purely imaginary eigenvalues `±i * sqrt(c1(p_H))`. -/
def StatementCompleteSOCBlockCubicAndHopfErratum : Prop :=
  -- (a) Exact cubic reduction (degree 3, NOT quartic) and unique positive root c0*
  (∀ (P : AstroParams) (c : ℝ),
    P.Valid →
    (jECSAdd P c - jPMCA P c = 0 ↔ socZeroCubic P c = 0) ∧
    (0 < P.vIn →
      ∃! c0 : ℝ, 0 ≤ c0 ∧ socZeroCubic P c0 = 0)) ∧
  -- (b) Exact Table 1 refutation of real uniqueness: 3 distinct real roots (two negative, one positive)
  (∃ r1 r2 c0 : ℝ,
    -8 < r1 ∧ r1 < -7 ∧
    -1 < r2 ∧ r2 < -(1 / 2 : ℝ) ∧
    (223 / 500 : ℝ) ^ 4 < c0 ∧ c0 < (4461 / 10000 : ℝ) ^ 4 ∧
    socZeroCubic table1NoSOC r1 = 0 ∧
    socZeroCubic table1NoSOC r2 = 0 ∧
    socZeroCubic table1NoSOC c0 = 0) ∧
  -- (c) Exact p-invariance of c* = c0* and strict decrease of c_ER*(p) when d1 < d3
  (∀ (n : ℕ) (P : AstroParams) (c0 : ℝ),
    P.Valid → P.vSOC = 0 → 0 < P.vIn → 0 < P.vSERCA →
    0 < c0 → socZeroCubic P c0 = 0 →
    (∀ p c cER h : ℝ, 0 ≤ p → 0 ≤ c → 0 ≤ cER →
      ((rhsC n P p c (ctotOf P c cER) h = 0 ∧
        rhsCtot n P c (ctotOf P c cER) = 0 ∧
        rhsH P p c h = 0) ↔
       (c = c0 ∧ cER = socZeroCER P c0 p ∧ h = hInf P c0 p))) ∧
    (P.d1 < P.d3 →
      ∀ p1 p2 : ℝ, 0 ≤ p1 → p1 < p2 →
        socZeroCER P c0 p2 < socZeroCER P c0 p1)) ∧
  -- (d) Exact factored trace identity at v_SOC = 0 (eliminating c_ER* analytically)
  (∀ (P : AstroParams) (c0 p : ℝ),
    P.Valid → 0 < c0 → 0 ≤ p →
    let g := gIP3R P c0 p (hInf P c0 p);
    -(socZeroC2 P c0 p) =
      (jSERCA P c0 / c0) *
        ((3 * P.d5 / (c0 + P.d5)) * (g / (g + P.vERLeak)) -
          (7 / 4 : ℝ) * P.kSERCA ^ (7 / 4 : ℝ) / (c0 ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ))) -
      (g + P.vERLeak) * (P.gamma + 1) -
      P.delta * phiPMDeriv P c0 -
      P.a2 * (q2Fn P p + c0)) ∧
  -- (e) Formal refutation of Sect. 3.2.2 on exact Table 1 parameters at v_SOC = 0:
  --     Hurwitz stability at p = 0, positive trace (linear instability) at p = 100, and
  --     existence of an exact Hopf bifurcation p_H in (0, 100) with purely imaginary eigenvalues!
  (∀ c0 : ℝ, 0 < c0 → socZeroCubic table1NoSOC c0 = 0 →
    0 < socZeroC2 table1NoSOC c0 0 ∧
    0 < socZeroH2 table1NoSOC c0 0 ∧
    socZeroC2 table1NoSOC c0 100 < 0 ∧
    (∀ p : ℝ, 0 ≤ p → 0 < socZeroC0 table1NoSOC c0 p) ∧
    (∃ pH : ℝ, 0 < pH ∧ pH < 100 ∧
      0 < socZeroC2 table1NoSOC c0 pH ∧
      0 < socZeroC1 table1NoSOC c0 pH ∧
      0 < socZeroC0 table1NoSOC c0 pH ∧
      socZeroH2 table1NoSOC c0 pH = 0 ∧
      ∀ lam : ℝ,
        lam ^ 3 + socZeroC2 table1NoSOC c0 pH * lam ^ 2 +
          socZeroC1 table1NoSOC c0 pH * lam + socZeroC0 table1NoSOC c0 pH =
        (lam + socZeroC2 table1NoSOC c0 pH) * (lam ^ 2 + socZeroC1 table1NoSOC c0 pH)))

/-- **Statement 4**: Non-competitive channel-blocker comparative statics (Sect. 3.2–3.3, 4.4,
    FD3) and audit of Verbatim Appendix FD12 SOC Hill-exponent erratum (`n = 2` vs Cao et al.
    2014's `n = 4`). -/
def StatementChannelBlockComparativeStaticsAndSOCHillErratum : Prop :=
  -- (a) Exact resting-state (p = 0) comparative statics under non-competitive blockers:
  --     SOC block, v_in decrease, PMCA block, and SERCA block (ER store depletion)
  (∀ (n : ℕ) (P1 P2 : AstroParams) (c1 c2 : ℝ),
    0 < n → P1.Valid → P2.Valid →
    0 < P1.vSOC → 0 < P2.vSOC → 0 < P1.vSERCA → 0 < P2.vSERCA →
    0 < c1 → 0 < phiPM P1 c1 → phiPM P1 c1 < P1.vSOC → fEq n P1 0 c1 = 0 →
    0 < c2 → 0 < phiPM P2 c2 → phiPM P2 c2 < P2.vSOC → fEq n P2 0 c2 = 0 →
    -- SOC block (v_SOC1 < v_SOC2): lowers both c* and c_ER*
    ((P2 = { P1 with vSOC := P2.vSOC } ∧ P1.vSOC < P2.vSOC →
      c1 < c2 ∧ psiER n P1 c1 < psiER n P2 c2) ∧
     -- Basal leak reduction (v_in1 < v_in2, Sect. 3.3.3): lowers both c* and c_ER*
     (P2 = { P1 with vIn := P2.vIn } ∧ P1.vIn < P2.vIn →
      c1 < c2 ∧ psiER n P1 c1 < psiER n P2 c2) ∧
     -- PMCA block (v_PMCA1 < v_PMCA2, Sect. 3.3.2): raises both c* and c_ER*
     (P2 = { P1 with vPMCA := P2.vPMCA } ∧ P1.vPMCA < P2.vPMCA →
      c2 < c1 ∧ psiER n P2 c2 < psiER n P1 c1) ∧
     -- SERCA block (v_SERCA1 < v_SERCA2, Sect. 3.3.1): raises c* while depleting c_ER*
     (P2 = { P1 with vSERCA := P2.vSERCA } ∧ P1.vSERCA < P2.vSERCA →
      c2 < c1 ∧ psiER n P1 c1 < psiER n P2 c2))) ∧
  -- (b) Strict IP3 monotonicity of Q2(p), h_inf(c, p), and open factor m_inf^3 h_inf^3 for d1 < d3
  (∀ (P : AstroParams) (c p1 p2 : ℝ),
    P.Valid → P.d1 < P.d3 → 0 < c → 0 ≤ p1 → p1 < p2 →
    q2Fn P p1 < q2Fn P p2 ∧
    hInf P c p1 < hInf P c p2 ∧
    mInf P p1 ^ 3 * hInf P c p1 ^ 3 < mInf P p2 ^ 3 * hInf P c p2 ^ 3) ∧
  -- (c) Exact SOC reverse-Hill crossover identity comparing verbatim FD12 (n = 2) vs Cao 2014 (n = 4)
  (∀ (P : AstroParams) (cER : ℝ),
    P.Valid → 0 < P.vSOC → 0 < cER →
    jSOC 2 P cER - jSOC 4 P cER =
      P.vSOC * P.kSOC ^ 2 * cER ^ 2 * (cER ^ 2 - P.kSOC ^ 2) /
        ((P.kSOC ^ 2 + cER ^ 2) * (P.kSOC ^ 4 + cER ^ 4)) ∧
    (jSOC 4 P cER < jSOC 2 P cER ↔ P.kSOC < cER) ∧
    (jSOC 2 P cER < jSOC 4 P cER ↔ cER < P.kSOC) ∧
    jSOC 2 P P.kSOC = P.vSOC / 2 ∧
    jSOC 4 P P.kSOC = P.vSOC / 2 ∧
    jSOCDeriv 4 P P.kSOC = 2 * jSOCDeriv 2 P P.kSOC ∧
    jSOCDeriv 4 P P.kSOC = -(P.vSOC / P.kSOC)) ∧
  -- (d) Exact Table 1 basal distortion proof: basal c_ER* > k_SOC = 90, so verbatim FD12 (n = 2)
  --     strictly overestimates BOTH basal cytosolic Ca2+ and basal ER Ca2+ relative to n = 4!
  (∀ c2 c4 : ℝ,
    0 < c2 → 0 < phiPM table1Params c2 → phiPM table1Params c2 < table1Params.vSOC →
    fEq 2 table1Params 0 c2 = 0 →
    0 < c4 → 0 < phiPM table1Params c4 → phiPM table1Params c4 < table1Params.vSOC →
    fEq 4 table1Params 0 c4 = 0 →
    table1Params.kSOC < psiER 4 table1Params c4 ∧
    c4 < c2 ∧
    psiER 4 table1Params c4 < psiER 2 table1Params c2)

/-- **Statement 5**: Explicit piecewise IP3 transient waveform `p(t)` (Appendix Eq. (4),
    FD15–FD16, Sect. 2.1 & 3.1.1): global continuity, decay-domain dichotomy (`A > 0.005`),
    strict unimodality and unique peak `A`, exact calibration `p(t* + d_rise + d_decay) = 0.005`,
    non-differentiable corner slopes, closed-form AUC integrals, sharp bounds
    `(1/2) A d_rise < AUC_rise < A d_rise`, and strict rise-rate exposure monotonicity. -/
def StatementIP3WaveformAnalysisAndExposureMonotonicity : Prop :=
  -- (a) Exact continuity, S_inf > A, and decay-rate dichotomy at threshold A = 0.005 uM
  (∀ tStar A rRise dRise dDecay : ℝ,
    0 < A → 0 < rRise → 0 < dRise → 0 < dDecay →
    A < ip3SInf A rRise dRise ∧
    Continuous (ip3Wave tStar A rRise dRise dDecay) ∧
    (0 < ip3RDec A dDecay ↔ (1 / 200 : ℝ) < A) ∧
    (ip3RDec A dDecay = 0 ↔ A = 1 / 200) ∧
    (ip3RDec A dDecay < 0 ↔ A < 1 / 200)) ∧
  -- (b) Strict unimodality, exact peak A, exact decay threshold 0.005 uM, and corner derivatives
  (∀ tStar A rRise dRise dDecay : ℝ,
    (1 / 200 : ℝ) < A → 0 < rRise → 0 < dRise → 0 < dDecay →
    let p := ip3Wave tStar A rRise dRise dDecay
    StrictMonoOn p (Set.Icc tStar (tStar + dRise)) ∧
    StrictAntiOn p (Set.Ici (tStar + dRise)) ∧
    p tStar = 0 ∧
    p (tStar + dRise) = A ∧
    p (tStar + dRise + dDecay) = 1 / 200 ∧
    (∀ t : ℝ, 0 ≤ p t ∧ p t ≤ A) ∧
    (∀ t : ℝ, t ≠ tStar + dRise → p t < A) ∧
    HasDerivWithinAt p 0 (Set.Iic tStar) tStar ∧
    HasDerivWithinAt p (ip3SInf A rRise dRise * rRise) (Set.Ici tStar) tStar ∧
    HasDerivWithinAt p (ip3SInf A rRise dRise * rRise * Real.exp (-(rRise * dRise)))
      (Set.Iic (tStar + dRise)) (tStar + dRise) ∧
    HasDerivWithinAt p (-(A * ip3RDec A dDecay))
      (Set.Ici (tStar + dRise)) (tStar + dRise)) ∧
  -- (c) Exact closed-form rising and decaying cumulative IP3 exposure integrals
  (∀ tStar A rRise dRise dDecay : ℝ,
    (1 / 200 : ℝ) < A → 0 < rRise → 0 < dRise → 0 < dDecay →
    let p := ip3Wave tStar A rRise dRise dDecay
    (∫ t in tStar..(tStar + dRise), p t) = ip3RiseAUC A rRise dRise ∧
    (∀ T : ℝ, tStar + dRise ≤ T →
      (∫ t in (tStar + dRise)..T, p t) =
        ip3DecayAUC A dDecay * (1 - Real.exp (-ip3RDec A dDecay * (T - (tStar + dRise))))) ∧
    Filter.Tendsto
      (fun T => ∫ t in (tStar + dRise)..T, p t)
      Filter.atTop (nhds (ip3DecayAUC A dDecay))) ∧
  -- (d) Sharp universal bounds and strict rise-rate monotonicity of cumulative IP3 exposure
  (∀ A dRise r1 r2 : ℝ,
    0 < A → 0 < dRise → 0 < r1 → r1 < r2 →
    (1 / 2 : ℝ) * A * dRise < ip3RiseAUC A r1 dRise ∧
    ip3RiseAUC A r1 dRise < ip3RiseAUC A r2 dRise ∧
    ip3RiseAUC A r2 dRise < A * dRise)

theorem nonvacuous :
    table1Params.Valid ∧
    table1NoSOC.Valid ∧
    table1Params.d1 < table1Params.d3 ∧
    phiPM table1Params (1 / 10) < table1Params.vSOC / 2 ∧
    table1Params.vERLeak * table1Params.kSOC ≤ table1Params.vSERCA / 2 ∧
    socZeroCubic table1NoSOC (-8) < 0 ∧
    0 < socZeroCubic table1NoSOC (-7) ∧
    0 < socZeroCubic table1NoSOC (-1) ∧
    socZeroCubic table1NoSOC (-(1 / 2)) < 0 ∧
    socZeroCubic table1NoSOC ((223 / 500 : ℝ) ^ 4) < 0 ∧
    0 < socZeroCubic table1NoSOC ((4461 / 10000 : ℝ) ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold table1Params AstroParams.Valid; norm_num
  · unfold table1NoSOC table1Params AstroParams.Valid; norm_num
  · unfold table1Params; norm_num
  · unfold phiPM jPMCA table1Params; norm_num
  · unfold table1Params; norm_num
  · unfold socZeroCubic table1NoSOC table1Params; norm_num
  · unfold socZeroCubic table1NoSOC table1Params; norm_num
  · unfold socZeroCubic table1NoSOC table1Params; norm_num
  · unfold socZeroCubic table1NoSOC table1Params; norm_num
  · unfold socZeroCubic table1NoSOC table1Params; norm_num
  · unfold socZeroCubic table1NoSOC table1Params; norm_num

end BioProblems.AstrocyteIP3CalciumDynamics
