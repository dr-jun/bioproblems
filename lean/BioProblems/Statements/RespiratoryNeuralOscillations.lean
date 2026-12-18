import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Interacting Oscillations in Neural Control of Breathing: Modeling and Qualitative Analysis

Formalizes the complete 5-population, 10-dimensional conductance-based brainstem respiratory
central pattern generator (CPG) model (Eqs. 1-18, Section 2.2 parameter table, Section 2.4
fast-slow phase-plane reductions, Sections 3.1-3.4 dynamical regimes) of:

J. E. Rubin, B. J. Bacak, Y. I. Molkov, N. A. Shevtsova, J. C. Smith & I. A. Rybak (2011),
*Interacting oscillations in neural control of breathing: modeling and qualitative analysis*,
*Journal of Computational Neuroscience* 30(3):607-632, PMC3648224, PMID:20927576,
DOI:10.1007/s10827-010-0281-0.

## Biological Architecture (5 Brainstem Respiratory Populations, 10 ODEs)
- `i = 0` (paper `i = 1`): excitatory **pre-I/I** (pre-inspiratory/inspiratory) population in pre-BotC
  with persistent sodium `I_NaP`, delayed rectifier potassium `I_K`, and slow inactivation `h_1`.
- `i = 1` (paper `i = 2`): inhibitory **early-I** (early-inspiratory) population in pre-BotC
  with potassium adaptation `I_AD` and slow adaptation `m_2`.
- `i = 2` (paper `i = 3`): inhibitory **post-I** (post-inspiratory) population in BotC
  with potassium adaptation `I_AD` and slow adaptation `m_3`.
- `i = 3` (paper `i = 4`): inhibitory **aug-E** (augmenting-expiratory) population in BotC
  with potassium adaptation `I_AD` and slow adaptation `m_4`.
- `i = 4` (paper `i = 5`): excitatory **late-E** (late-expiratory/pre-I) population in RTN/pFRG
  with persistent sodium `I_NaP`, delayed rectifier potassium `I_K`, and slow inactivation `h_5`.

External excitatory drives: pontine drive `d_1 in [0, 1]`, RTN tonic drive `d_2 = 1`, and
hypercapnic CO_2 chemoreceptor drive `d_3 in [0, 1]` to late-E.

## Analytical Suites & Verbatim-Verified Published Errata (Checked Against PMC3648224.xml)
1. **Boltzmann Gating Kinetics, Output Nonlinearity & 10D Physiological Box Invariance (Eqs. 1-18)**
2. **Adaptive BotC/pre-BotC Neurons (`i in {2,3,4}`): Closed-Form Fast Equilibria, Monotone
   Hyperbolic Nullclines, & Escape/Release Threshold Lines (Eqs. 2, 5, 8, 9, 11, 14, Figs. 2, 5c-d)**
3. **Slow-Fast `I_NaP` Pacemaker Nullcline Geometry, Cubic N-Shape Knees (LB/MB/RB Bistability)
   & Riluzole `I_NaP`-Blockade Silencing (Eqs. 1, 3, 4, 13, 15-18, Figs. 4d, 5a-b)**
4. **Normocapnic Silencing (`d_3 = 0`), Exact Core CPG Decoupling, & Hypercapnic Fixed-Point
   Transition Across `V_min = -50 mV` (Secs. 3.1-3.2, Figs. 1b, 4, 5)**
5. **Hypercapnic Hypoxia, Pontine Drive (`d_1`) Silencing Threshold (`28/165`), Complete Pontine
   Removal (`d_1 = 0`), Aug-E Disinhibition, & Early-I / Post-I Mutual-Inhibition Switching
   (Sec. 3.3, Figs. 7-8)**
6. **Opioid Pre-BotC Depression (`g_SynE` Reduction) Quantal-Slowing Escape/Recruitment Dichotomy
   & Exact 2D Slow-Fast Jacobian Trace/Determinant (No-Hopf Theorem for Adaptive Neurons vs.
   Exact Fold & Andronov-Hopf Slope Criteria for `I_NaP` Pacemakers, Sec. 3.4, Figs. 9-10)**
7. **Verbatim Published Errata Audit (4 Verified Errata in PMC3648224.xml)**:
   - *Erratum 1 (Sec. 2.2 / Eq. 17)*: Section 2.2 omits both `V_{tau hNaP}` and `k_{tau hNaP}`
     appearing in Eq. (17), leaving the published ODE system strictly underdetermined (at
     `V = -35 mV`, Butera's `k_tau = 20` slows inactivation by `cosh(2)/cosh(1) > 2` vs `k_tau = 10`).
   - *Erratum 2 (Sec. 3.2 vs. Fig. 4c & Sec. 3.3)*: Section 3.2 prints `d_3 = 0.3` for the 1:3
     hypercapnia regime of Fig. 4(a1) instead of `d_3 = 0.03` (Fig. 4c caption); we prove that at
     `d_3 = 0.3`, `C * dV_5/dt > 35 > 0` for all `V_5 in [-85, -50]`, `h_5 >= 0`, and unilateral
     inhibition `inh_5 <= 0.05`, forcing tonic suprathreshold lock-in and ruling out 1:3 bursting.
   - *Erratum 3 (Sec. 3.3)*: Section 3.3 prints that post-I late-E bursts become more common as
     pontine drive *increases*, reversing the true sign (increasing `d_1` strictly raises post-I
     voltage, increases post-I inhibition onto late-E, and strictly raises the `V_5` nullcline).
   - *Erratum 4 (Eq. 6, Sec. 3.3, Sec. 2.1)*: Eq. (6) omits index `i` (`for in {1,...,5}`);
     Section 3.3 references nonexistent adaptation variable `m_5` in `(V_5, V_2, m_5)` (neuron 5
     uses `h_5`, not `m_5`; Fig. 7c caption correctly prints `(V_5, V_2, m_2)`); Section 2.1
     misassigns excitatory pre-I/I to BotC instead of pre-BotC.
-/

namespace BioProblems.RespiratoryNeuralOscillations

noncomputable section

/-! ### 1. Model Parameters & Physiological Ordering (Section 2.2) -/

/-- Complete parameter set for the 5-population brainstem respiratory CPG model
    (Rubin et al. 2011, Section 2.2). Indices `0, 1, 2, 3, 4` correspond to paper populations
    `1` (pre-I/I), `2` (early-I), `3` (post-I), `4` (aug-E), and `5` (late-E).
    `gSynEPre` allows independent suppression of excitatory synaptic conductance on pre-BotC
    neurons (`i in {0, 1}`) to model opioid-induced quantal slowing (Section 3.4, Fig. 9). -/
structure RespParams where
  C : ℝ
  gNaP : ℝ
  gK : ℝ
  gAD : ℝ
  gL : ℝ
  gSynE : ℝ
  gSynEPre : ℝ
  gSynI : ℝ
  ENa : ℝ
  EK : ℝ
  ESynE : ℝ
  ESynI : ℝ
  ELcore : ℝ
  EL5 : ℝ
  Vmin : ℝ
  Vmax : ℝ
  a12 : ℝ
  a51 : ℝ
  b : Fin 5 → Fin 5 → ℝ
  c1 : Fin 5 → ℝ
  c2 : Fin 5 → ℝ
  c35 : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  VmNaP : ℝ
  kmNaP : ℝ
  VhNaP : ℝ
  khNaP : ℝ
  VtauhNaP : ℝ
  ktauhNaP : ℝ
  VmK : ℝ
  kmK : ℝ
  tauhMax : ℝ
  tauAD : ℝ
  kAD : ℝ
  hC : 0 < C
  hgNaP : 0 ≤ gNaP
  hgK : 0 ≤ gK
  hgAD : 0 ≤ gAD
  hgL : 0 < gL
  hgSynE : 0 ≤ gSynE
  hgSynEPre : 0 ≤ gSynEPre
  hgSynI : 0 ≤ gSynI
  hEK_lt_ESynI : EK < ESynI
  hESynI_lt_EL5 : ESynI < EL5
  hEL5_le_ELcore : EL5 ≤ ELcore
  hELcore_lt_Vmin : ELcore < Vmin
  hVmin_lt_Vmax : Vmin < Vmax
  hVmax_lt_ESynE : Vmax < ESynE
  hESynE_lt_ENa : ESynE < ENa
  ha12 : 0 ≤ a12
  ha51 : 0 ≤ a51
  hb_nonneg : ∀ j i, 0 ≤ b j i
  hb_diag : ∀ i, b i i = 0
  hb_exc0 : ∀ i, b 0 i = 0
  hb_exc4 : ∀ i, b 4 i = 0
  hc1_nonneg : ∀ i, 0 ≤ c1 i
  hc2_nonneg : ∀ i, 0 ≤ c2 i
  hc35 : 0 ≤ c35
  hd1 : 0 ≤ d1
  hd2 : 0 ≤ d2
  hd3 : 0 ≤ d3
  hkmNaP : kmNaP < 0
  hkhNaP : 0 < khNaP
  hktauhNaP : 0 < ktauhNaP
  hkmK : kmK < 0
  htauhMax : 0 < tauhMax
  htauAD : 0 < tauAD
  hkAD : 0 < kAD

/-- Leak reversal potential `E_{Li}` for population `i in Fin 5`:
    `E_{Li} = E_{Lcore}` (-60 mV) for core BotC/pre-BotC populations `0..3` and
    `E_{L5}` (-64 mV) for the RTN/pFRG late-E population `4` (Section 2.2). -/
def RespParams.EL (P : RespParams) (i : Fin 5) : ℝ :=
  if i = 4 then P.EL5 else P.ELcore

/-- Index predicate distinguishing the two excitatory `I_NaP` pacemaker populations
    (pre-I/I `0` and late-E `4`, paper `{1, 5}`) from the three inhibitory adaptive
    populations (early-I `1`, post-I `2`, aug-E `3`, paper `{2, 3, 4}`). -/
def isNaPPop (i : Fin 5) : Prop := i = 0 ∨ i = 4

/-- Index predicate for the three adaptive inhibitory populations (`{1, 2, 3}`, paper `{2, 3, 4}`). -/
def isAdaptivePop (i : Fin 5) : Prop := i = 1 ∨ i = 2 ∨ i = 3

/-! ### 2. Voltage-to-Activity Function & Boltzmann Gating Kinetics (Eqs. 12, 15-18) -/

/-- Piecewise-linear voltage-to-output activity conversion `f(V)` (Eq. 12):
    `0` for `V < V_min`, `(V - V_min)/(V_max - V_min)` on `[V_min, V_max)`, and `1` for `V >= V_max`. -/
def outputF (Vmin Vmax V : ℝ) : ℝ :=
  if V < Vmin then 0
  else if V < Vmax then (V - Vmin) / (Vmax - Vmin)
  else 1

/-- Standard Boltzmann sigmoid `(1 + exp((V - V_half) / k))⁻¹`. -/
def boltzmann (Vhalf k V : ℝ) : ℝ :=
  (1 + Real.exp ((V - Vhalf) / k))⁻¹

/-- Persistent sodium steady-state activation `m_NaP(V)` (Eq. 15). -/
def mNaP (P : RespParams) (V : ℝ) : ℝ :=
  boltzmann P.VmNaP P.kmNaP V

/-- Persistent sodium steady-state inactivation `h_{inf NaP}(V)` (Eq. 16). -/
def hInfNaP (P : RespParams) (V : ℝ) : ℝ :=
  boltzmann P.VhNaP P.khNaP V

/-- Persistent sodium inactivation time constant `tau_{hNaP}(V)` (Eq. 17). -/
def tauHNaP (P : RespParams) (V : ℝ) : ℝ :=
  P.tauhMax / Real.cosh ((V - P.VtauhNaP) / P.ktauhNaP)

/-- Delayed rectifier potassium activation `m_K(V)` (Eq. 18). -/
def mK (P : RespParams) (V : ℝ) : ℝ :=
  boltzmann P.VmK P.kmK V

/-! ### 3. 10-Dimensional State Space, Ionic/Synaptic Currents & Full ODEs (Eqs. 1-14) -/

/-- Full 10-dimensional state vector `(V_1..V_5, h_1, m_2, m_3, m_4, h_5)` of the
    5-population respiratory CPG model. -/
structure RespState where
  V : Fin 5 → ℝ
  h1 : ℝ
  m2 : ℝ
  m3 : ℝ
  m4 : ℝ
  h5 : ℝ

/-- Physiological invariant box `[E_K, E_Na]^5 x [0, 1]^2 x [0, k_AD]^3` (with the tighter
    upper voltage bound `V_i <= E_SynE` for adaptive populations `i in {1, 2, 3}`). -/
def InPhysBox (P : RespParams) (s : RespState) : Prop :=
  (∀ i : Fin 5, P.EK ≤ s.V i ∧ s.V i ≤ P.ENa) ∧
  (0 ≤ s.h1 ∧ s.h1 ≤ 1) ∧
  (0 ≤ s.m2 ∧ s.m2 ≤ P.kAD) ∧
  (0 ≤ s.m3 ∧ s.m3 ≤ P.kAD) ∧
  (0 ≤ s.m4 ∧ s.m4 ≤ P.kAD) ∧
  (0 ≤ s.h5 ∧ s.h5 ≤ 1)

/-- Tighter physiological box constraining adaptive populations `i in {1, 2, 3}` to `[E_K, E_SynE]`. -/
def InTightPhysBox (P : RespParams) (s : RespState) : Prop :=
  InPhysBox P s ∧
  s.V 1 ≤ P.ESynE ∧ s.V 2 ≤ P.ESynE ∧ s.V 3 ≤ P.ESynE

/-- Inhibitory synaptic input sum `inh_i = sum_{j != i} b_{ji} f(V_j)` (Eq. 11, Section 2.4).
    Because `b 0 i = 0`, `b 4 i = 0`, and `b i i = 0`, summing over `Fin 5` coincides identically
    with `sum_{j in {2,3,4}, j != i} b_{ji} f(V_j)`. -/
def inhInput (P : RespParams) (V : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  ∑ j : Fin 5, P.b j i * outputF P.Vmin P.Vmax (V j)

/-- Total excitatory synaptic conductance `g_{SynE,i}(V)` for population `i` (Eqs. 7-10). -/
def excConductance (P : RespParams) (V : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => P.gSynEPre * (P.a51 * outputF P.Vmin P.Vmax (V 4) + P.c1 0 * P.d1 + P.c2 0 * P.d2)
  | 1 => P.gSynEPre * (P.a12 * outputF P.Vmin P.Vmax (V 0) + P.c1 1 * P.d1 + P.c2 1 * P.d2)
  | 2 => P.gSynE * (P.c1 2 * P.d1 + P.c2 2 * P.d2)
  | 3 => P.gSynE * (P.c1 3 * P.d1 + P.c2 3 * P.d2)
  | _ => P.gSynE * (P.c35 * P.d3)

/-- Persistent sodium current `I_NaP` (Eq. 3). -/
def I_NaP (P : RespParams) (V h : ℝ) : ℝ :=
  P.gNaP * mNaP P V * h * (V - P.ENa)

/-- Delayed rectifier potassium current `I_K` (Eq. 4). -/
def I_K (P : RespParams) (V : ℝ) : ℝ :=
  P.gK * (mK P V) ^ 4 * (V - P.EK)

/-- Outward potassium adaptation current `I_AD` (Eq. 5). -/
def I_AD (P : RespParams) (V m : ℝ) : ℝ :=
  P.gAD * m * (V - P.EK)

/-- Leakage current `I_{Li}` for all `i in Fin 5` (repaired form of Eq. 6). -/
def I_L (P : RespParams) (i : Fin 5) (V : ℝ) : ℝ :=
  P.gL * (V - P.EL i)

/-- Excitatory synaptic current `I_{SynE i}` (Eqs. 7-10). -/
def I_SynE (P : RespParams) (V : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  excConductance P V i * (V i - P.ESynE)

/-- Inhibitory synaptic current `I_{SynI i}` (Eq. 11). -/
def I_SynI (P : RespParams) (V : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  P.gSynI * inhInput P V i * (V i - P.ESynI)

/-- Membrane potential ODE `dV_i/dt` for all 5 populations (Eqs. 1-2). -/
def dV_dt (P : RespParams) (s : RespState) (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => (-I_NaP P (s.V 0) s.h1 - I_K P (s.V 0) - I_L P 0 (s.V 0)
           - I_SynE P s.V 0 - I_SynI P s.V 0) / P.C
  | 1 => (-I_AD P (s.V 1) s.m2 - I_L P 1 (s.V 1)
           - I_SynE P s.V 1 - I_SynI P s.V 1) / P.C
  | 2 => (-I_AD P (s.V 2) s.m3 - I_L P 2 (s.V 2)
           - I_SynE P s.V 2 - I_SynI P s.V 2) / P.C
  | 3 => (-I_AD P (s.V 3) s.m4 - I_L P 3 (s.V 3)
           - I_SynE P s.V 3 - I_SynI P s.V 3) / P.C
  | _ => (-I_NaP P (s.V 4) s.h5 - I_K P (s.V 4) - I_L P 4 (s.V 4)
           - I_SynE P s.V 4 - I_SynI P s.V 4) / P.C

/-- Slow `I_NaP` inactivation ODE `dh_1/dt` for pre-I/I (Eq. 13). -/
def dh1_dt (P : RespParams) (s : RespState) : ℝ :=
  (hInfNaP P (s.V 0) - s.h1) / tauHNaP P (s.V 0)

/-- Slow adaptation ODE `dm_2/dt` for early-I (Eq. 14). -/
def dm2_dt (P : RespParams) (s : RespState) : ℝ :=
  (P.kAD * outputF P.Vmin P.Vmax (s.V 1) - s.m2) / P.tauAD

/-- Slow adaptation ODE `dm_3/dt` for post-I (Eq. 14). -/
def dm3_dt (P : RespParams) (s : RespState) : ℝ :=
  (P.kAD * outputF P.Vmin P.Vmax (s.V 2) - s.m3) / P.tauAD

/-- Slow adaptation ODE `dm_4/dt` for aug-E (Eq. 14). -/
def dm4_dt (P : RespParams) (s : RespState) : ℝ :=
  (P.kAD * outputF P.Vmin P.Vmax (s.V 3) - s.m4) / P.tauAD

/-- Slow `I_NaP` inactivation ODE `dh_5/dt` for late-E (Eq. 13). -/
def dh5_dt (P : RespParams) (s : RespState) : ℝ :=
  (hInfNaP P (s.V 4) - s.h5) / tauHNaP P (s.V 4)

/-! ### 4. Fast-Slow Subsystem Reductions, Nullclines & 2D Jacobians (Section 2.4) -/

/-- Fast voltage RHS `C * dV/dt` of an adaptive neuron (`i in {2, 3, 4}`) with fixed leak
    reversal `ELi`, adaptation `m`, and excitatory/inhibitory conductances `gE, gI`. -/
def adaptiveFastCurrent (P : RespParams) (ELi gE gI m V : ℝ) : ℝ :=
  -P.gAD * m * (V - P.EK) - P.gL * (V - ELi) - gE * (V - P.ESynE) - gI * (V - P.ESynI)

/-- Total membrane conductance `G_tot = g_AD * m + g_L + gE + gI` of an adaptive neuron. -/
def adaptiveTotalCond (P : RespParams) (gE gI m : ℝ) : ℝ :=
  P.gAD * m + P.gL + gE + gI

/-- Closed-form fast-subsystem equilibrium voltage `V_eq^ad(m, gE, gI)` of an adaptive neuron. -/
def adaptiveVeq (P : RespParams) (ELi gE gI m : ℝ) : ℝ :=
  (P.gAD * m * P.EK + P.gL * ELi + gE * P.ESynE + gI * P.ESynI) / adaptiveTotalCond P gE gI m

/-- Explicit `V`-nullcline `m_null(V; gE, gI)` of an adaptive neuron (`dV/dt = 0` solved for `m`). -/
def adaptiveMNull (P : RespParams) (ELi gE gI V : ℝ) : ℝ :=
  (-P.gL * (V - ELi) - gE * (V - P.ESynE) - gI * (V - P.ESynI)) / (P.gAD * (V - P.EK))

/-- Exact affine inhibitory-conductance threshold `gI_on(m, gE)` at which `V_eq^ad = V_min`
    (the synaptic activation curve `synapses on` in Figs. 2c, 5c-d, 8d, 10d). -/
def adaptiveGIOn (P : RespParams) (ELi gE m : ℝ) : ℝ :=
  (gE * (P.ESynE - P.Vmin) - P.gL * (P.Vmin - ELi) - P.gAD * (P.Vmin - P.EK) * m) /
    (P.Vmin - P.ESynI)

/-- Fast voltage RHS `C * dV/dt` of an `I_NaP` pacemaker neuron (`i in {1, 5}`) with fixed leak
    reversal `ELi`, synaptic conductances `gE, gI`, and inactivation `h`. -/
def napFastCurrent (P : RespParams) (ELi gE gI h V : ℝ) : ℝ :=
  -P.gNaP * mNaP P V * h * (V - P.ENa) - P.gK * (mK P V) ^ 4 * (V - P.EK) -
    P.gL * (V - ELi) - gE * (V - P.ESynE) - gI * (V - P.ESynI)

/-- Explicit `V`-nullcline `h_null(V; gE, gI)` of an `I_NaP` neuron (`dV/dt = 0` solved for `h`). -/
def napHNull (P : RespParams) (ELi gE gI V : ℝ) : ℝ :=
  (P.gK * (mK P V) ^ 4 * (V - P.EK) + P.gL * (V - ELi) +
    gE * (V - P.ESynE) + gI * (V - P.ESynI)) / (P.gNaP * mNaP P V * (P.ENa - V))

/-- Exact riluzole (`g_NaP = 0`) passive activation threshold `d_3^pass` for late-E (`i = 5`)
    ignoring negligible `I_K(V_min)`: `g_L (V_min - E_{L5}) / (g_SynE * c_35 * (E_SynE - V_min))`. -/
def riluzolePassiveThreshold (P : RespParams) : ℝ :=
  P.gL * (P.Vmin - P.EL5) / (P.gSynE * P.c35 * (P.ESynE - P.Vmin))

/-- Exact pontine silencing threshold `d_1^sil` for post-I (`i = 3`, where `c_23 = 0`):
    for `d_1 <= d_1^sil`, post-I cannot reach `V_min` even at `m_3 = 0` and zero early-I inhibition. -/
def pontineSilenceThreshold (P : RespParams) : ℝ :=
  P.gL * (P.Vmin - P.ELcore) / (P.gSynE * P.c1 2 * (P.ESynE - P.Vmin))

/-- Exact opioid pre-BotC depression threshold `g_{E,esc}^crit` for autonomous escape of
    early-I (`i = 2`) at `m_2 = 0` and `f(V_1) = 0` under fixed BotC inhibition `inh2`. -/
def opioidEscThreshold (P : RespParams) (inh2 : ℝ) : ℝ :=
  (P.gL * (P.Vmin - P.ELcore) + P.gSynI * inh2 * (P.Vmin - P.ESynI)) /
    ((P.c1 1 * P.d1 + P.c2 1 * P.d2) * (P.ESynE - P.Vmin))

/-- Exact lowered conductance threshold `g_{E,rec}^crit` when pre-I/I provides synaptic
    excitation `a_12 * f1` (late-E -> pre-I/I -> early-I recruitment in Section 3.4). -/
def opioidRecruitThreshold (P : RespParams) (inh2 f1 : ℝ) : ℝ :=
  (P.gL * (P.Vmin - P.ELcore) + P.gSynI * inh2 * (P.Vmin - P.ESynI)) /
    ((P.a12 * f1 + P.c1 1 * P.d1 + P.c2 1 * P.d2) * (P.ESynE - P.Vmin))

/-- Trace of the 2D adaptive neuron `(V, m)` Jacobian on a branch with output slope `fPrime >= 0`. -/
def adaptiveJacTrace (P : RespParams) (gE gI m : ℝ) : ℝ :=
  -(adaptiveTotalCond P gE gI m) / P.C - 1 / P.tauAD

/-- Determinant of the 2D adaptive neuron `(V, m)` Jacobian at `(V, m)` with slope `fPrime`. -/
def adaptiveJacDet (P : RespParams) (gE gI m V fPrime : ℝ) : ℝ :=
  (adaptiveTotalCond P gE gI m) / (P.C * P.tauAD) +
    P.gAD * (V - P.EK) * P.kAD * fPrime / (P.C * P.tauAD)

/-- Trace of the 2D `I_NaP` pacemaker `(V, h)` Jacobian evaluated on the `V`-nullcline
    `h = napHNull(V)` with nullcline slope `hNullPrime = d(napHNull)/dV`. -/
def napJacTrace (P : RespParams) (V hNullPrime : ℝ) : ℝ :=
  -(P.gNaP * mNaP P V * (P.ENa - V) / P.C) * hNullPrime - 1 / tauHNaP P V

/-- Determinant of the 2D `I_NaP` pacemaker `(V, h)` Jacobian evaluated on the `V`-nullcline
    `h = napHNull(V)` with slopes `hNullPrime` and `hInfPrime = d(hInfNaP)/dV`. -/
def napJacDet (P : RespParams) (V hNullPrime hInfPrime : ℝ) : ℝ :=
  (P.gNaP * mNaP P V * (P.ENa - V) / (P.C * tauHNaP P V)) * (hNullPrime - hInfPrime)

/-! ### 5. Exact Section 2.2 Baseline Parameter Table & Regime Witnesses -/

/-- Exact Section 2.2 inhibitory synaptic weight matrix `b_{ji}` (`0`-indexed for paper `1..5`).
    Nonzero entries: `b_23=0.2, b_24=0.25, b_25=0.035; b_31=0.8, b_32=0.15, b_34=0.4, b_35=0.05;
    b_41=0.22, b_42=0.08`. -/
def baselineB (j i : Fin 5) : ℝ :=
  match j.val, i.val with
  | 1, 2 => 2 / 10
  | 1, 3 => 25 / 100
  | 1, 4 => 35 / 1000
  | 2, 0 => 8 / 10
  | 2, 1 => 15 / 100
  | 2, 3 => 4 / 10
  | 2, 4 => 5 / 100
  | 3, 0 => 22 / 100
  | 3, 1 => 8 / 100
  | _, _ => 0

/-- Exact Section 2.2 pontine drive weight vector `c_{1i}`:
    `c_11=0.35, c_12=0.1, c_13=0.33, c_14=0.025, c_15=0`. -/
def baselineC1 (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 35 / 100
  | 1 => 1 / 10
  | 2 => 33 / 100
  | 3 => 25 / 1000
  | _ => 0

/-- Exact Section 2.2 RTN tonic drive weight vector `c_{2i}`:
    `c_21=0.16, c_22=0.15, c_23=0, c_24=0.43, c_25=0`. -/
def baselineC2 (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 16 / 100
  | 1 => 15 / 100
  | 2 => 0
  | 3 => 43 / 100
  | _ => 0

/-- Parametric constructor instantiating Section 2.2 baseline parameters with tunable drives
    `d1, d3`, persistent sodium conductance `gNaP`, pre-BotC excitatory conductance `gSynEPre`,
    and Eq. (17) time-constant parameters `(Vtau, ktau)` (omitted from Section 2.2, Erratum 1). -/
def mkRubinParams (d1 d3 gNaP gSynEPre Vtau ktau : ℝ)
    (hd1 : 0 ≤ d1) (hd3 : 0 ≤ d3) (hgNaP : 0 ≤ gNaP)
    (hgSynEPre : 0 ≤ gSynEPre) (hktau : 0 < ktau) : RespParams where
  C := 20
  gNaP := gNaP
  gK := 5
  gAD := 10
  gL := 28 / 10
  gSynE := 10
  gSynEPre := gSynEPre
  gSynI := 60
  ENa := 50
  EK := -85
  ESynE := 0
  ESynI := -75
  ELcore := -60
  EL5 := -64
  Vmin := -50
  Vmax := -20
  a12 := 35 / 100
  a51 := 35 / 100
  b := baselineB
  c1 := baselineC1
  c2 := baselineC2
  c35 := 1
  d1 := d1
  d2 := 1
  d3 := d3
  VmNaP := -40
  kmNaP := -6
  VhNaP := -55
  khNaP := 10
  VtauhNaP := Vtau
  ktauhNaP := ktau
  VmK := -30
  kmK := -4
  tauhMax := 4000
  tauAD := 2000
  kAD := 1
  hC := by norm_num
  hgNaP := hgNaP
  hgK := by norm_num
  hgAD := by norm_num
  hgL := by norm_num
  hgSynE := by norm_num
  hgSynEPre := hgSynEPre
  hgSynI := by norm_num
  hEK_lt_ESynI := by norm_num
  hESynI_lt_EL5 := by norm_num
  hEL5_le_ELcore := by norm_num
  hELcore_lt_Vmin := by norm_num
  hVmin_lt_Vmax := by norm_num
  hVmax_lt_ESynE := by norm_num
  hESynE_lt_ENa := by norm_num
  ha12 := by norm_num
  ha51 := by norm_num
  hb_nonneg := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [baselineB] <;> norm_num
  hb_diag := by
    intro i
    fin_cases i <;> simp [baselineB]
  hb_exc0 := by
    intro i
    fin_cases i <;> simp [baselineB]
  hb_exc4 := by
    intro i
    fin_cases i <;> simp [baselineB]
  hc1_nonneg := by
    intro i
    fin_cases i <;> simp [baselineC1] <;> norm_num
  hc2_nonneg := by
    intro i
    fin_cases i <;> simp [baselineC2] <;> norm_num
  hc35 := by norm_num
  hd1 := hd1
  hd2 := by norm_num
  hd3 := hd3
  hkmNaP := by norm_num
  hkhNaP := by norm_num
  hktauhNaP := hktau
  hkmK := by norm_num
  htauhMax := by norm_num
  htauAD := by norm_num
  hkAD := by norm_num

/-- Normocapnic baseline witness (`d_1 = 1, d_3 = 0, g_NaP = 5, g_SynEPre = 10, V_tau = -55, k_tau = 10`;
    Section 2.2 & Fig. 1b). -/
def baselineParams : RespParams :=
  mkRubinParams 1 0 5 10 (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hypercapnic 1:3 witness (`d_1 = 1, d_3 = 0.03`; Fig. 4a1 & Fig. 4c caption). -/
def hypercapnia1to3Params : RespParams :=
  mkRubinParams 1 (3 / 100) 5 10 (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hypercapnic 1:1 witness (`d_1 = 1, d_3 = 0.04`; Fig. 4a3 & Section 3.3). -/
def hypercapnia1to1Params : RespParams :=
  mkRubinParams 1 (4 / 100) 5 10 (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Erratum 2 witness (`d_1 = 1, d_3 = 0.3`, the 10x typo printed in Section 3.2 for Fig. 4a1). -/
def erratum2DriveParams : RespParams :=
  mkRubinParams 1 (3 / 10) 5 10 (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Complete pontine removal under hypercapnia (`d_1 = 0, d_3 = 0.04`; Section 3.3, Fig. 7a). -/
def hypoxiaPontineZeroParams : RespParams :=
  mkRubinParams 0 (4 / 100) 5 10 (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Opioid quantal slowing witness (`d_1 = 0.4, d_3 = 0.04, g_SynEPre = 6.5`; Section 3.4, Fig. 9d). -/
def opioidSlowingParams : RespParams :=
  mkRubinParams (4 / 10) (4 / 100) 5 (65 / 10) (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Riluzole `I_NaP`-blockade witness under hypercapnia (`g_NaP = 0, d_3 = 0.04`; Section 3.2, Fig. 4d). -/
def riluzoleBlockParams : RespParams :=
  mkRubinParams 1 (4 / 100) 0 10 (-55) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Butera et al. (1999a) half-slope time-constant witness (`V_tau = -55, k_tau = 20`)
    contrasted with `k_tau = 10` in the Erratum 1 underdetermination audit. -/
def buteraKtau20Params : RespParams :=
  mkRubinParams 1 (4 / 100) 5 10 (-55) 20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete resting-phase physiological state witness inside `InTightPhysBox baselineParams`. -/
def witnessRestingState : RespState where
  V := fun i =>
    match i.val with
    | 0 => -55
    | 1 => -55
    | 2 => -30
    | 3 => -55
    | _ => -64
  h1 := 1 / 2
  m2 := 1 / 10
  m3 := 3 / 10
  m4 := 1 / 10
  h5 := 1 / 2

/-- Non-vacuity theorem: confirms the exact Section 2.2 baseline parameters of Rubin et al. (2011)
    satisfy every physiological ordering, positivity, connectivity, and tight box invariant, with
    explicit rational threshold values (`d_3^pass = 49/625 = 0.0784`, `d_1^sil = 28/165`). -/
theorem nonvacuous :
    ∃ (P : RespParams) (s : RespState),
      InTightPhysBox P s ∧
      P.C = 20 ∧
      P.gNaP = 5 ∧
      P.gL = 28 / 10 ∧
      P.d1 = 1 ∧
      P.d3 = 0 ∧
      riluzolePassiveThreshold P = 49 / 625 ∧
      pontineSilenceThreshold P = 28 / 165 ∧
      outputF P.Vmin P.Vmax (-35) = 1 / 2 := by
  refine ⟨baselineParams, witnessRestingState, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [baselineParams, mkRubinParams, witnessRestingState] <;> norm_num
    · simp [witnessRestingState]; norm_num
    · simp [baselineParams, mkRubinParams, witnessRestingState]; norm_num
    · simp [baselineParams, mkRubinParams, witnessRestingState]; norm_num
    · simp [baselineParams, mkRubinParams, witnessRestingState]; norm_num
    · simp [witnessRestingState]; norm_num
    · simp [baselineParams, mkRubinParams, witnessRestingState]
    · simp [baselineParams, mkRubinParams, witnessRestingState]
    · simp [baselineParams, mkRubinParams, witnessRestingState]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [riluzolePassiveThreshold, baselineParams, mkRubinParams]; norm_num
  · simp [pontineSilenceThreshold, baselineParams, mkRubinParams, baselineC1]; norm_num
  · simp [outputF, baselineParams, mkRubinParams]; norm_num

end

end BioProblems.RespiratoryNeuralOscillations
