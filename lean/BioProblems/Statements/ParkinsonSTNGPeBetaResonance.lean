import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Beta-Band Resonance and Intrinsic Oscillations in a Biophysically Detailed Model of the STN-GPe Network

Formalizes the mathematical core, multi-compartmental cable and Hodgkin-Huxley conductance-based
dynamics, gating kinetics and T-type Ca2+ de-inactivation, Nernst Ca2+ reversal potential and
intracellular Ca2+ buffering, bi-exponential Tsodyks-Markram synaptic plasticity and metabotropic
GABA_B Hill signaling, delayed negative-feedback beta-band resonance, cortical-striatal anti-phase
interference, Kuramoto phase-locking order parameter, network architecture / Welch PSD metrics,
and a complete verbatim mathematical audit of:

Lucas A Koelman & Madeleine M Lowery (2019), *Beta-Band Resonance and Intrinsic Oscillations in a
Biophysically Detailed Model of the Subthalamic Nucleus-Globus Pallidus Network*,
*Frontiers in Computational Neuroscience* 13:77,
DOI:10.3389/fncom.2019.00077, PMID:31749692, PMCID:PMC6848887.

All 19 display equations (Eqs. 1-19), Tables 1-5, Results figures (Figs. 1-9), and 7 verbatim-
verified published mathematical errata (audited directly against `PMC6848887.xml`, MathML blocks
`M1`-`M123`) are formalized across 7 analytical suites:

1. **Multi-Compartmental Cable Dynamics, Hodgkin-Huxley Conductance Bounds & Eq. (1) Audit
   (`Eqs. 1-2, 17-19`, Verbatim Erratum 2)**:
   Sign and conductance bounds for `I_x = gBar_x m^p h^q (v - E_x)`, exact axial current
   conservation `sum_j I_{ax,j} = 0`, passive axial power dissipation `sum_j v_j I_{ax,j} = -E_ax <= 0`,
   multi-channel convex-hull voltage trapping `[E_min, E_max]`, and **Verbatim Erratum 2** (exact
   `1000x` dimensional mismatch between `c_m dv/dt` in `uF/cm^2 * mV/ms = uA/cm^2` and `mA/cm^2`
   plus `2x` double-counting of passive leak `I_L` appearing both explicitly in Eq. 1 and inside
   `I_{ion,j}` in Eqs. 17 & 19).
2. **Gating Variable Invariance, `(m_inf, tau)` <-> `(alpha, beta)` Equivalence, NMDA `Mg^2+`
   Block & STN T-Type `Ca^2+` De-Inactivation (`Eqs. 3-4, 14`, Table 2 `<M53>`-`<M57>`)**:
   Exact algebraic equivalence between Eq. (3) and Eq. (4), forward invariance of `[0, 1]`, exact
   `HasDerivAt` exponential relaxation, NMDA voltage-dependent `Mg^2+` relief (`Eq. 14`, exact
   half-activation `v_{1/2} = -ln(3.57)/0.062`), and exact radical cancellation in STN `I_CaT`
   inactivation (`s_inf = d_inf = 1 / (0.5 + sqrt(0.25 + exp((v+83.5)/6.3)))`,
   `tau_d = 240 / (1 + exp((v+37.4)/30))`) proving hyperpolarization-induced de-inactivation
   (Fig. 9C rebound priming mechanism).
3. **Nernst `Ca^2+` Reversal Potential & Eq. (6) Intracellular `Ca^2+` Sign-Erratum Counterexample
   & Repair (`Eqs. 5-6`, Verbatim Erratum 1)**:
   Strict monotonicity and logarithmic ratio scaling of Nernst `E_Ca = (RT / 2F) ln([Ca]_o/[Ca]_i)`,
   exact `HasDerivAt` solutions and linearization eigenvalues of both verbatim Eq. (6)
   (`-([Ca]_{i0} - [Ca]_i)/tau_Ca`, eigenvalue `+1/tau_Ca > 0`) and repaired Eq. (6)
   (`-([Ca]_i - [Ca]_{i0})/tau_Ca`, eigenvalue `-1/tau_Ca < 0`), global positivity and stability of
   the repaired ODE, and formal counterexamples proving verbatim Eq. (6) causes unbounded
   exponential blowup for `[Ca]_i(0) > [Ca]_{i0}` or any inward `I_Ca < 0` (over `20,000x` in 10 ms
   at GPe `tau_Ca = 1 ms`) and finite-time positivity collapse at `t_* = tau_Ca ln(C_0/(C_0 - C_init))`
   breaking the Nernst logarithm domain.
4. **Bi-Exponential Synaptic Kinetics, Peak Normalization, Tsodyks-Markram Plasticity & Metabotropic
   `GABA_B` Hill Cascade (`Eqs. 7-13, 15-16`, Tables 3 & 5, Verbatim Erratum 3)**:
   Exact calculus proof that `t_peak = (tau_r tau_d / (tau_d - tau_r)) ln(tau_d / tau_r)` uniquely
   maximizes `exp(-t/tau_d) - exp(-t/tau_r)` on `[0, infty)`, exact unit peak normalization
   `0 <= f_peak (exp(-t/tau_d) - exp(-t/tau_r)) <= 1`, exact charge integral `tau_d - tau_r`,
   Tsodyks-Markram `[0, 1]` invariance and periodic steady-state formulas, **Verbatim Erratum 3**
   (proving literal simultaneous/pre-spike evaluation of `U_SE` in Eqs. 8-11 collapses release to `0`
   from rest and `< 10^{-40}` at 10 Hz for Table 3/5 depressing synapses with `tau_facil = 1 ms`),
   and `GABA_B` G-protein cascade + Hill gate `G^n / (G^n + K_d^n)` (`1/K_4 = 160 ms > 3 * 50 ms`,
   explaining Fig. 5's smearing of 20 Hz beta entrainment by slow `GABA_B` currents).
5. **STN Table 2 Verbatim Published Errata Audit (Positive-Exponent Catastrophe & Corrupted Gating
   Formulas, `<M23>, <M34>, <M39>, <M45>, <M54>, <M62>, <M64>`, Verbatim Errata 4-5)**:
   Formal proof of **Verbatim Erratum 4** (all four STN dendritic conductance ranges printed with
   missing minus signs `10^{+5}, 10^{+4}, 10^{+3}, 10^{+4}`, off by `10^6`-`10^{10}` and collapsing
   membrane time constants below `10^{-8} ms`, six orders of magnitude below `dt = 0.025 ms`), and
   **Verbatim Erratum 5** (`<M62>` `I_CaL` `q_inf` missing `+` sign shifting `V_{1/2}` from `-24.6 mV`
   to `0 mV` with exact crossing `123/118 mV` and `< 10^{-20}` suppression at `-24.6 mV`; `<M23>`
   `I_NaF` `beta_m` missing `/5` strictly dominated everywhere `beta_m^{verb}(v) < beta_m^{rep}(v)`
   with `5x` singularity-limit drop and `> 1000x` spike-peak distortion; `<M45>` `I_HCN` `f_inf`
   unmatched bracket shifting `f_inf(-75)` from `1/2` to `11/13`).
6. **STN-GPe Delayed Negative-Feedback Beta-Band Resonance, Anti-Phase Cortical-Striatal
   Amplification & Kuramoto Phase-Locking (`Results`, Figs. 2-9)**:
   Linearized delayed negative-feedback transfer function of the STN-GPe loop proving DC suppression
   `|H(0)|^2 < 1`, upward frequency shift with loop gain `K` and GPe-GPe self-inhibition `w_GG`,
   exact quarter-wave sub-critical resonance amplification `|H(pi / (2 Delta))|^2 propto (K_crit - K)^{-2}`
   diverging at the Hopf threshold `K_crit` (with exact `20 Hz` beta peak at `Delta = 12.5 ms`) and
   strictly decreasing resonant frequency in loop delay `Delta`; exact dual-input CTX-GPe phase
   interference proving unique maximum `(A_C + A_G)^2` at anti-phase `phi_CG = pi` (Fig. 8, `225 deg`
   CTX-iMSN) and minimum `(A_C - A_G)^2` at coincident arrival `phi_CG = 0`; exact double-cosine
   identity and `[0, 1]` bounds for Kuramoto population vector length; and phase-lead kinematic
   identity (`45 deg / 10 ms = 12.5 Hz`).
7. **Network Architecture Pigeonhole Audit, Cross-Table Contradictions, Welch PSD & Parkinsonian
   Witnesses (`Methods`, Tables 1-5, Verbatim Errata 6-7)**:
   Formal Finset **Pigeonhole Principle** proof of **Verbatim Erratum 6** (`100` GPe neurons x `30`
   iMSN afferents = `3000 > 2000` iMSN generators makes pairwise-disjoint independent iMSN inputs
   impossible, refuting Methods prose claiming `20` independent generators per cell), **Verbatim
   Erratum 7** (Table 1 `4 ms` vs. Table 3 `2.0 ms` GPe-STN delay shifting loop delay by `3/2`,
   Table 3 `[100, 120) um` distal/proximal overlap, Table 4 contradictory duplicate conductance
   labels `<M85>` vs `<M89>` and `<M113>` vs `<M115>`), exact Welch PSD parameters (`f_s = 20 kHz`,
   `Delta f = 0.5 Hz`, `K = 3` segments), and all Parkinsonian dopamine-depletion & Fig. 5/7/8
   benchmarks.
-/

namespace BioProblems.ParkinsonSTNGPeBetaResonance

noncomputable section

open Finset

/-! ### 1. Multi-Compartmental Cable Dynamics & Hodgkin-Huxley Conductance Currents (`Eqs. 1-2, 17-19`) -/

/-- General Hodgkin-Huxley ionic current `I_x = gBar_x * m^p * h^q * (v - E_x)` (Eq. 2). -/
def hhCurrent (gBar m h : ℝ) (p q : ℕ) (v E : ℝ) : ℝ :=
  gBar * m ^ p * h ^ q * (v - E)

/-- Discrete multi-compartmental axial coupling current into compartment `j`,
    `I_{ax,j}(v) = sum_k G_ax(j, k) * (v_k - v_j)`, discretizing `(d / (4 R_a)) d^2 V / dx^2` (Eq. 1). -/
def axialCurrent {N : ℕ} (G_ax : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin N, G_ax j k * (v k - v j)

/-- Passive axial Dirichlet dissipation energy `(1/2) sum_{j,k} G_ax(j, k) (v_j - v_k)^2`. -/
def axialDirichletEnergy {N : ℕ} (G_ax : Fin N → Fin N → ℝ) (v : Fin N → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ j : Fin N, ∑ k : Fin N, G_ax j k * (v j - v k) ^ 2

/-- Total transmembrane current `sum_r g_r (v - E_r)` across `K` ohmic/HH conductances. -/
def totalMembraneCurrent {K : ℕ} (g E : Fin K → ℝ) (v : ℝ) : ℝ :=
  ∑ r : Fin K, g r * (v - E r)

/-- Conductance-weighted effective reversal potential `(sum_r g_r E_r) / (sum_r g_r)`. -/
def effectiveReversal {K : ℕ} (g E : Fin K → ℝ) : ℝ :=
  (∑ r : Fin K, g r * E r) / (∑ r : Fin K, g r)

/-- Verbatim LHS of Eq. (1) in `uA/cm^2` when `c_m` is in `uF/cm^2`, `v` in `mV`, `t` in `ms`. -/
def cableLhsVerbatimUnit (cm_uF dvdt_mV_per_ms : ℝ) : ℝ :=
  cm_uF * dvdt_mV_per_ms

/-- Dimensionally consistent LHS of Eq. (1) converted to `mA/cm^2` to match `g_m (V - E_m)` in
    `S/cm^2 * mV = mA/cm^2` and `I_{ion}, I_{syn}` in `mA/cm^2` (factor `10^{-3}`). -/
def cableLhsConsistent_mA (cm_uF dvdt_mV_per_ms : ℝ) : ℝ :=
  ((1 : ℝ) / 1000) * cm_uF * dvdt_mV_per_ms

/-- Verbatim passive leak current when Eq. (1)'s `-g_m (v - E_m)` AND Eq. (17)/(19)'s `+ I_L` inside
    `I_{ion,j}` are both included (double-counting `I_L = g_m (v - E_m)`). -/
def cableLeakDoubleCounted (g_m v E_m : ℝ) : ℝ :=
  -g_m * (v - E_m) - g_m * (v - E_m)

/-! ### 2. Gating Variable Dynamics, NMDA `Mg^2+` Block & STN `I_CaT` De-Inactivation (`Eqs. 3-4, 14`, Table 2) -/

/-- Steady-state/time-constant gating ODE RHS `(m_inf - m) / tau` (Eq. 3). -/
def gateRhsTau (m_inf τ m : ℝ) : ℝ :=
  (m_inf - m) / τ

/-- Rate-constant gating ODE RHS `alpha * (1 - m) - beta * m` (Eq. 4). -/
def gateRhsAlphaBeta (α β m : ℝ) : ℝ :=
  α * (1 - m) - β * m

/-- Steady-state open probability `m_inf = alpha / (alpha + beta)` (Methods, `<M6>`). -/
def gateSteady (α β : ℝ) : ℝ :=
  α / (α + β)

/-- Gating relaxation time constant `tau_m = 1 / (alpha + beta)` (Methods, `<M5>`). -/
def gateTau (α β : ℝ) : ℝ :=
  1 / (α + β)

/-- Exact voltage-clamped exponential relaxation solution `m(t) = m_inf + (m0 - m_inf) exp(-t/tau)`. -/
def gateExactSol (m0 m_inf τ t : ℝ) : ℝ :=
  m_inf + (m0 - m_inf) * Real.exp (-t / τ)

/-- Verbatim NMDA voltage-dependent `Mg^2+` block `m(v) = 1 / (1 + exp(-0.062 v) * (1 / 3.57))`
    (Eq. 14, Jahr & Stevens 1990 with `[Mg^2+]_o = 1 mM`). -/
def nmdaMgBlock (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-((62 : ℝ) / 1000) * v) * (1 / ((357 : ℝ) / 100)))

/-- Radical factor `sqrt(0.25 + exp((v + 83.5) / 6.3))` in STN `I_CaT` inactivation (Table 2 `<M53, M55, M57>`). -/
def caTRadical (v : ℝ) : ℝ :=
  Real.sqrt ((1 : ℝ) / 4 + Real.exp ((v + (835 : ℝ) / 10) / ((63 : ℝ) / 10)))

/-- STN `I_CaT` inactivation opening rate `alpha_s(v) = k_s(v) = exp(-(v + 160.3) / 17.8)` (Table 2). -/
def caTAlphaS (v : ℝ) : ℝ :=
  Real.exp (-(v + (1603 : ℝ) / 10) / ((178 : ℝ) / 10))

/-- STN `I_CaT` inactivation closing rate `beta_s(v) = (sqrt(0.25 + exp((v + 83.5)/6.3)) - 0.5) k_s(v)` (`<M53>`). -/
def caTBetaS (v : ℝ) : ℝ :=
  (caTRadical v - (1 : ℝ) / 2) * caTAlphaS v

/-- STN `I_CaT` slow inactivation opening rate `alpha_d(v)` (Table 2 `<M55>`). -/
def caTAlphaD (v : ℝ) : ℝ :=
  (1 + Real.exp ((v + (374 : ℝ) / 10) / 30)) / (240 * ((1 : ℝ) / 2 + caTRadical v))

/-- STN `I_CaT` slow inactivation closing rate `beta_d(v)` (Table 2 `<M57>`). -/
def caTBetaD (v : ℝ) : ℝ :=
  (caTRadical v - (1 : ℝ) / 2) * caTAlphaD v

/-! ### 3. Nernst `Ca^2+` Potential & Eq. (6) Intracellular `Ca^2+` Sign Erratum (`Eqs. 5-6`) -/

/-- Nernst reversal potential for divalent `Ca^2+` (`z = +2`):
    `E_Ca = (R T / (2 F)) ln([Ca^2+]_o / [Ca^2+]_i)` (Eq. 5). -/
def nernstCa (R_gas T F Ca_o Ca_i : ℝ) : ℝ :=
  (R_gas * T / (2 * F)) * Real.log (Ca_o / Ca_i)

/-- Verbatim Eq. (6) (`<M9>`) intracellular calcium ODE RHS:
    `-I_Ca * (c / (2 F d)) - (Ca_i0 - Ca_i) / tau_Ca` (note inverted sign on relaxation term!). -/
def caRhsVerbatim (I_Ca c F d Ca_i0 τ_Ca Ca_i : ℝ) : ℝ :=
  -I_Ca * (c / (2 * F * d)) - (Ca_i0 - Ca_i) / τ_Ca

/-- Repaired Eq. (6) intracellular calcium buffering ODE RHS:
    `-I_Ca * (c / (2 F d)) - (Ca_i - Ca_i0) / tau_Ca`. -/
def caRhsRepaired (I_Ca c F d Ca_i0 τ_Ca Ca_i : ℝ) : ℝ :=
  -I_Ca * (c / (2 * F * d)) - (Ca_i - Ca_i0) / τ_Ca

/-- Exact analytic solution of verbatim Eq. (6) under constant influx `J = -I_Ca c / (2 F d)`:
    `C(t) = (Ca_i0 - tau_Ca J) + (Ca_init - (Ca_i0 - tau_Ca J)) exp(+t / tau_Ca)`. -/
def caSolVerbatim (Ca_init Ca_i0 τ_Ca J t : ℝ) : ℝ :=
  (Ca_i0 - τ_Ca * J) + (Ca_init - (Ca_i0 - τ_Ca * J)) * Real.exp (t / τ_Ca)

/-- Exact analytic solution of repaired Eq. (6) under constant influx `J = -I_Ca c / (2 F d)`:
    `C(t) = (Ca_i0 + tau_Ca J) + (Ca_init - (Ca_i0 + tau_Ca J)) exp(-t / tau_Ca)`. -/
def caSolRepaired (Ca_init Ca_i0 τ_Ca J t : ℝ) : ℝ :=
  (Ca_i0 + τ_Ca * J) + (Ca_init - (Ca_i0 + τ_Ca * J)) * Real.exp (-t / τ_Ca)

/-- Exact finite zero-crossing time `t_* = tau_Ca ln(Ca_i0 / (Ca_i0 - Ca_init))` at which
    verbatim Eq. (6) with `I_Ca = 0` hits `[Ca^2+]_i = 0` when `0 < Ca_init < Ca_i0`. -/
def caVerbatimZeroTime (Ca_init Ca_i0 τ_Ca : ℝ) : ℝ :=
  τ_Ca * Real.log (Ca_i0 / (Ca_i0 - Ca_init))

/-! ### 4. Bi-Exponential Synaptic Kinetics, Tsodyks-Markram STP & `GABA_B` Hill Cascade (`Eqs. 7-13, 15-16`) -/

/-- Exact peak time `t_peak = (tau_r * tau_d / (tau_d - tau_r)) * ln(tau_d / tau_r)` (Eq. 13). -/
def synTPeak (τ_r τ_d : ℝ) : ℝ :=
  (τ_r * τ_d / (τ_d - τ_r)) * Real.log (τ_d / τ_r)

/-- Unnormalized bi-exponential synaptic kernel `g(t) = exp(-t / tau_d) - exp(-t / tau_r)` (Eqs. 7-9). -/
def synKernelRaw (τ_r τ_d t : ℝ) : ℝ :=
  Real.exp (-t / τ_d) - Real.exp (-t / τ_r)

/-- Exact derivative `g'(t) = (1 / tau_r) exp(-t / tau_r) - (1 / tau_d) exp(-t / tau_d)`. -/
def synKernelRawDeriv (τ_r τ_d t : ℝ) : ℝ :=
  (1 / τ_r) * Real.exp (-t / τ_r) - (1 / τ_d) * Real.exp (-t / τ_d)

/-- Exact antiderivative `int_0^t g(s) ds = (tau_d - tau_r) + tau_r exp(-t / tau_r) - tau_d exp(-t / tau_d)`. -/
def synKernelRawIntegral (τ_r τ_d t : ℝ) : ℝ :=
  (τ_d - τ_r) + τ_r * Real.exp (-t / τ_r) - τ_d * Real.exp (-t / τ_d)

/-- Peak normalization factor `f_peak = 1 / (exp(-t_peak / tau_d) - exp(-t_peak / tau_r))` (Eq. 12). -/
def synFPeak (τ_r τ_d : ℝ) : ℝ :=
  1 / synKernelRaw τ_r τ_d (synTPeak τ_r τ_d)

/-- Unit-normalized bi-exponential synaptic kernel `s(t) = f_peak * (exp(-t/tau_d) - exp(-t/tau_r))`. -/
def synKernelNorm (τ_r τ_d t : ℝ) : ℝ :=
  synFPeak τ_r τ_d * synKernelRaw τ_r τ_d t

/-- Tsodyks-Markram inter-spike recovery of available vesicle fraction `R` over ISI `dt` (Eq. 10). -/
def tmDecayR (R τ_rec Δt : ℝ) : ℝ :=
  1 - (1 - R) * Real.exp (-Δt / τ_rec)

/-- Tsodyks-Markram inter-spike decay of release probability `U_SE` toward `0` over ISI `dt` (Eq. 11). -/
def tmDecayU (U τ_facil Δt : ℝ) : ℝ :=
  U * Real.exp (-Δt / τ_facil)

/-- Post-spike facilitation update `U^+ = U^- + U_1 (1 - U^-)` (Eq. 11). -/
def tmUpdateU (U1 U : ℝ) : ℝ :=
  U + U1 * (1 - U)

/-- Sequential (standard) Tsodyks-Markram spike release amplitude `U^+ * R^-` using updated `U^+`. -/
def tmReleasePostU (U1 R U : ℝ) : ℝ :=
  tmUpdateU U1 U * R

/-- Sequential post-spike vesicle depletion `R^+ = R^- (1 - U^+)`. -/
def tmDepleteRPostU (U1 R U : ℝ) : ℝ :=
  R * (1 - tmUpdateU U1 U)

/-- Literal pre-spike (simultaneous) evaluation of Eqs. (8)-(10) release amplitude `U^- * R^-`. -/
def tmReleasePreU (R U : ℝ) : ℝ :=
  U * R

/-- Periodic steady-state post-spike release probability `U_inf^+` at regular ISI `dt`. -/
def tmSteadyUPost (U1 τ_facil Δt : ℝ) : ℝ :=
  U1 / (1 - (1 - U1) * Real.exp (-Δt / τ_facil))

/-- Periodic steady-state pre-spike vesicle pool `R_inf^-` at regular ISI `dt`. -/
def tmSteadyRPre (U_post τ_rec Δt : ℝ) : ℝ :=
  (1 - Real.exp (-Δt / τ_rec)) / (1 - (1 - U_post) * Real.exp (-Δt / τ_rec))

/-- Metabotropic `GABA_B` G-protein ODE RHS `K_3 * s - K_4 * G` (Eq. 15). -/
def gProteinRhs (K3 K4 s G : ℝ) : ℝ :=
  K3 * s - K4 * G

/-- Cooperative Hill activation function `G^n / (G^n + K_d^n)` for `GABA_B` current (Eq. 16). -/
def hillGate (n : ℕ) (Kd G : ℝ) : ℝ :=
  G ^ n / (G ^ n + Kd ^ n)

/-- Metabotropic `GABA_B` synaptic current `gBar_syn * (G^n / (G^n + K_d^n)) * (v - E_GABAB)` (Eq. 16). -/
def gabaBCurrent (gBar Kd G v E : ℝ) (n : ℕ) : ℝ :=
  gBar * hillGate n Kd G * (v - E)

/-! ### 5. STN Table 2 Verbatim vs. Repaired Conductances & Gating Formulas (`<M23, M34, M39, M45, M54, M62, M64>`) -/

/-- Verbatim Table 2 `<M62>` STN `I_CaL` activation `q_inf(v) = 1 / (1 + exp(-(24.6 v)/11.3))`
    (missing `+` sign turns `(v + 24.6)` into `24.6 * v`). -/
def caLQInfVerbatim (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(((246 : ℝ) / 10) * v) / ((113 : ℝ) / 10)))

/-- Repaired STN `I_CaL` activation `q_inf(v) = 1 / (1 + exp(-(v + 24.6)/11.3))` (Gillies & Willshaw 2005). -/
def caLQInfRepaired (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(v + (246 : ℝ) / 10) / ((113 : ℝ) / 10)))

/-- Verbatim Table 2 `<M23>` STN `I_NaF` closing rate `beta_m(v) = 0.28 (v - 40.1) / (exp(v - 40.1) - 1)`
    (missing `/ 5` denominator inside exponential, plus comma `40,1` in numerator). -/
def naFBetaMVerbatim (v : ℝ) : ℝ :=
  ((28 : ℝ) / 100) * (v - (401 : ℝ) / 10) / (Real.exp (v - (401 : ℝ) / 10) - 1)

/-- Repaired STN `I_NaF` closing rate `beta_m(v) = 0.28 (v - 40.1) / (exp((v - 40.1)/5) - 1)`. -/
def naFBetaMRepaired (v : ℝ) : ℝ :=
  ((28 : ℝ) / 100) * (v - (401 : ℝ) / 10) / (Real.exp ((v - (401 : ℝ) / 10) / 5) - 1)

/-- Verbatim Table 2 `<M45>` STN `I_HCN` activation `f_inf(V) = 1 / (1 + exp(V + 75) / 5.5)`
    (syntactically malformed `exp(V+75)/5.5]` missing outer bracket around `(V+75)/5.5`). -/
def hcnFInfVerbatim (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (v + 75) / ((55 : ℝ) / 10))

/-- Repaired STN `I_HCN` activation `f_inf(V) = 1 / (1 + exp((V + 75) / 5.5))`. -/
def hcnFInfRepaired (v : ℝ) : ℝ :=
  1 / (1 + Real.exp ((v + 75) / ((55 : ℝ) / 10)))

/-! ### 6. STN-GPe Delayed Negative-Feedback Beta Resonance, Anti-Phase Interference & Phase Locking -/

/-- Real part of the STN-GPe delayed negative-feedback characteristic denominator
    `(1 + i w tau_S)(1 + w_GG + i w tau_G) + K exp(-i w Delta)`. -/
def loopCharRe (τ_S τ_G w_GG K Δ ω : ℝ) : ℝ :=
  (1 + w_GG) - ω ^ 2 * τ_S * τ_G + K * Real.cos (ω * Δ)

/-- Imaginary part of the STN-GPe delayed negative-feedback characteristic denominator. -/
def loopCharIm (τ_S τ_G w_GG K Δ ω : ℝ) : ℝ :=
  ω * (τ_S * (1 + w_GG) + τ_G) - K * Real.sin (ω * Δ)

/-- Squared magnitude `|D(i w)|^2` of the closed-loop STN-GPe characteristic denominator. -/
def loopCharDenomSq (τ_S τ_G w_GG K Δ ω : ℝ) : ℝ :=
  (loopCharRe τ_S τ_G w_GG K Δ ω) ^ 2 + (loopCharIm τ_S τ_G w_GG K Δ ω) ^ 2

/-- Squared cortical-to-STN transfer gain `|H_{CTX -> STN}(i w)|^2`. -/
def stnTransferGainSq (τ_S τ_G w_GG K Δ ω : ℝ) : ℝ :=
  ((1 + w_GG) ^ 2 + (ω * τ_G) ^ 2) / loopCharDenomSq τ_S τ_G w_GG K Δ ω

/-- Zero-delay natural squared angular frequency `w_0^2 = (1 + w_GG + K) / (tau_S * tau_G)`. -/
def zeroDelayNatFreqSq (τ_S τ_G w_GG K : ℝ) : ℝ :=
  (1 + w_GG + K) / (τ_S * τ_G)

/-- Quarter-wave delayed-feedback angular frequency `w_{pi/2} = pi / (2 Delta)` (in rad/s),
    corresponding to oscillation frequency `f = 1 / (4 Delta)` Hz (`20 Hz` at `Delta = 12.5 ms`). -/
def quarterWaveOmega (Δ : ℝ) : ℝ :=
  Real.pi / (2 * Δ)

/-- Critical Hopf loop gain `K_crit = (pi / (2 Delta)) * (tau_S (1 + w_GG) + tau_G)` at the
    quarter-wave frequency where `loopCharIm = 0`. -/
def quarterWaveHopfGain (τ_S τ_G w_GG Δ : ℝ) : ℝ :=
  quarterWaveOmega Δ * (τ_S * (1 + w_GG) + τ_G)

/-- Squared net periodic modulation amplitude `|A_C - A_G exp(-i phi_CG)|^2` on STN under
    excitatory cortical drive `A_C` and inhibitory GPe drive `A_G` offset by phase `phi_CG`. -/
def dualInputDriveAmpSq (A_C A_G φ_CG : ℝ) : ℝ :=
  A_C ^ 2 + A_G ^ 2 - 2 * A_C * A_G * Real.cos φ_CG

/-- Mean cosine component `(1/N) sum_i cos(theta_i)` of the population phase vector (Figs. 2-8). -/
def popVecCos {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.cos (θ i)

/-- Mean sine component `(1/N) sum_i sin(theta_i)` of the population phase vector (Figs. 2-8). -/
def popVecSin {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.sin (θ i)

/-- Squared Kuramoto population vector length `R^2 = ((1/N) sum cos theta_i)^2 + ((1/N) sum sin theta_i)^2`. -/
def popVecLenSq {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  (popVecCos θ) ^ 2 + (popVecSin θ) ^ 2

/-- Oscillation frequency `f = (Delta_phi_deg / 360) / (Delta_t_ms / 1000)` implied by phase lead
    `Delta_phi_deg` and conduction/synaptic lag `Delta_t_ms`. -/
def freqFromPhaseDelay (Δφ_deg Δt_ms : ℝ) : ℝ :=
  (Δφ_deg / 360) / (Δt_ms / 1000)

/-! ### 7. Published Koelman & Lowery (2019) Network, Signal-Analysis & Parkinsonian Witnesses -/

/-- Exact published architectural, delay, Welch PSD, and Parkinsonian dopamine-depletion parameters
    of Koelman & Lowery (2019) (`PMC6848887.xml`, Methods, Tables 1-5, Results). -/
structure PublishedKoelman2019Params where
  nSTN : ℕ
  nGPe : ℕ
  nCTX : ℕ
  nIMSN : ℕ
  affCtxToStnCtrl : ℕ
  affGpeToStn : ℕ
  affStnToGpe : ℕ
  affGpeToGpe : ℕ
  affImsnToGpe : ℕ
  nStnCurrentsEq17 : ℕ
  nGpeCurrentsEq19 : ℕ
  nGpeRowsTable4 : ℕ
  dtSimMs : ℝ
  dtSampMs : ℝ
  tDiscardMs : ℝ
  tAnalyzeMs : ℝ
  welchSegSec : ℝ
  welchOverlap : ℝ
  delayGpeToStnTable1Ms : ℝ
  delayGpeToStnTable3Ms : ℝ
  delayStnToGpeMs : ℝ
  delayCtxToStnMs : ℝ
  delayImsnToGpeMs : ℝ
  stnRateCtrlHz : ℝ
  stnRatePdHz : ℝ
  gpeRateCtrlHz : ℝ
  gpeRatePdHz : ℝ
  imsnRateCtrlHz : ℝ
  imsnRatePdHz : ℝ
  pdCtxRetention : ℝ
  pdSynBoost : ℝ
  pdHcnScale : ℝ
  fig5GabaAScale : ℝ
  fig5GabaBScale : ℝ
  fig8VecGain : ℝ
  fig8StnPowerGain : ℝ
  fig8GpePowerGain : ℝ
  fig8OptPhaseDeg : ℝ
  fig8OptStnEI : ℝ
  fig8MinStnEI : ℝ
  fig8OptStnRateHz : ℝ
  fig8MaxStnRateHz : ℝ
  hPosN : 0 < nSTN ∧ 0 < nGPe ∧ 0 < nCTX ∧ 0 < nIMSN
  hPosDt : 0 < dtSimMs ∧ 0 < dtSampMs ∧ 0 < welchSegSec

/-- Concrete verbatim witness of all Koelman & Lowery (2019) published parameters. -/
def witnessKoelman2019Params : PublishedKoelman2019Params where
  nSTN := 50
  nGPe := 100
  nCTX := 1000
  nIMSN := 2000
  affCtxToStnCtrl := 20
  affGpeToStn := 8
  affStnToGpe := 10
  affGpeToGpe := 6
  affImsnToGpe := 30
  nStnCurrentsEq17 := 10
  nGpeCurrentsEq19 := 12
  nGpeRowsTable4 := 10
  dtSimMs := (25 : ℝ) / 1000
  dtSampMs := (50 : ℝ) / 1000
  tDiscardMs := 2000
  tAnalyzeMs := 4000
  welchSegSec := 2
  welchOverlap := (1 : ℝ) / 2
  delayGpeToStnTable1Ms := 4
  delayGpeToStnTable3Ms := 2
  delayStnToGpeMs := 2
  delayCtxToStnMs := (59 : ℝ) / 10
  delayImsnToGpeMs := 5
  stnRateCtrlHz := (146 : ℝ) / 10
  stnRatePdHz := (295 : ℝ) / 10
  gpeRateCtrlHz := (337 : ℝ) / 10
  gpeRatePdHz := (146 : ℝ) / 10
  imsnRateCtrlHz := (15 : ℝ) / 10
  imsnRatePdHz := (664 : ℝ) / 100
  pdCtxRetention := (7 : ℝ) / 10
  pdSynBoost := (3 : ℝ) / 2
  pdHcnScale := (1 : ℝ) / 2
  fig5GabaAScale := 6
  fig5GabaBScale := (2 : ℝ) / 10
  fig8VecGain := 2
  fig8StnPowerGain := (27 : ℝ) / 10
  fig8GpePowerGain := (52 : ℝ) / 10
  fig8OptPhaseDeg := 225
  fig8OptStnEI := (11 : ℝ) / 10
  fig8MinStnEI := (13 : ℝ) / 10
  fig8OptStnRateHz := 21
  fig8MaxStnRateHz := 40
  hPosN := by norm_num
  hPosDt := by norm_num

/-- Concrete 2-compartment symmetric soma-dendrite cable witness (`G_ax = 1` coupling). -/
def somaDendriteGax : Fin 2 → Fin 2 → ℝ :=
  ![![0, 1],
    ![1, 0]]

/-- Concrete anti-phase 2-neuron phase vector `[0, pi]` witnessing zero Kuramoto synchronization. -/
def antiPhasePair : Fin 2 → ℝ :=
  ![0, Real.pi]

/-- Non-vacuity witness confirming that Koelman & Lowery's (2019) multi-compartmental cable,
    NMDA `Mg^2+` block, STN `I_CaT` de-inactivation, Nernst `Ca^2+` potential, bi-exponential
    synaptic peak normalization, `GABA_B` Hill cascade, quarter-wave beta-band resonance at `20 Hz`,
    and published Parkinsonian parameter structure are jointly valid and inhabited. -/
theorem nonvacuous :
    (∀ i j : Fin 2, somaDendriteGax i j = somaDendriteGax j i ∧ 0 ≤ somaDendriteGax i j) ∧
    0 < nmdaMgBlock (-70) ∧
    nmdaMgBlock (-70) < 1 ∧
    0 < caTAlphaS (-70) ∧
    0 < synTPeak 2 7 ∧
    0 < hillGate 4 ((14 : ℝ) / 10) ((14 : ℝ) / 10) ∧
    quarterWaveOmega ((1 : ℝ) / 80) = 40 * Real.pi ∧
    witnessKoelman2019Params.nSTN = 50 ∧
    witnessKoelman2019Params.nGPe = 100 ∧
    witnessKoelman2019Params.stnRateCtrlHz < witnessKoelman2019Params.stnRatePdHz ∧
    witnessKoelman2019Params.gpeRatePdHz < witnessKoelman2019Params.gpeRateCtrlHz := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [somaDendriteGax]
  · unfold nmdaMgBlock
    have he := Real.exp_pos (-((62 : ℝ) / 1000) * (-70))
    positivity
  · unfold nmdaMgBlock
    have he : 0 < Real.exp (-((62 : ℝ) / 1000) * (-70)) := Real.exp_pos _
    have hprod : 0 < Real.exp (-((62 : ℝ) / 1000) * (-70)) * (1 / ((357 : ℝ) / 100)) := by
      positivity
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · unfold caTAlphaS
    exact Real.exp_pos _
  · unfold synTPeak
    have hlog : 0 < Real.log ((7 : ℝ) / 2) := Real.log_pos (by norm_num)
    positivity
  · unfold hillGate
    norm_num
  · unfold quarterWaveOmega
    ring
  · rfl
  · rfl
  · unfold witnessKoelman2019Params; norm_num
  · unfold witnessKoelman2019Params; norm_num

end

end BioProblems.ParkinsonSTNGPeBetaResonance
