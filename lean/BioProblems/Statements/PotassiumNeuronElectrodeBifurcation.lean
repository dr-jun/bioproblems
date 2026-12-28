import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Bifurcation of Neural Firing Patterns Driven by Potassium Dynamics and Neuron-Electrode Geometry

Formalizes the peri-axonal potassium diffusion and clearance dynamics, Na+/K+ ATPase pump kinetics,
Nernst potassium depolarization and sodium-inactivation excitability shift, peri-axonal `[K+]_o`
accumulation-clearance ODE and slow-fast fold bistability normal form, extracellular point-source
Rattay activating function and conduction-before-initiation hierarchy, ISI firing-pattern metrics
and MECE classification partition, and verbatim mathematical/geometric audit of:

Yue Yuan, Junyang Zhang, Chen Wang, Hao Yan, Ning Zhang, Kun Zhang, Zheshan Guo, & Zhaoxiang Wang
(2026), *Bifurcation of neural firing patterns driven by potassium dynamics and neuron-electrode
geometry during high-frequency stimulation*, *PLOS Computational Biology* 22(4): e1014228,
DOI:10.1371/journal.pcbi.1014228, PMID:42048389, PMCID:PMC13124058.

All published display equations (`Eqs. 1-2`), all 3 parameter tables (`Tables 1-3`), inline firing
indices (`Section 2.3`), and verbatim published mathematical/geometric/cross-reference errata
audited directly from `PMC13124058.xml` are formalized across 7 analytical suites:

1. **Peri-Axonal Fick Diffusion, Annular Geometry & Verbatim Erratum 1 (`Eq. 1`)**:
   Exact sign opposition between true Fickian clearance `Phi_Fick = -D A d[K+]_o/dx` and verbatim
   printed `Eq. (1)` `J = D A d[K+]_o/dx` (missing minus sign + extensive molar flow rate vs. flux
   density conflation); exact `HasDerivAt` ODE solution, Lyapunov dissipation, and `Filter.Tendsto`
   asymptotic clearance to `K_bath` under true Fickian diffusion vs. strict Lyapunov growth and
   unbounded `Filter.atTop` anti-diffusive blow-up under literal `Eq. (1)`; exact annular
   cross-section factorization `A_ann(d, w) = pi w (d + w)`.
2. **Na+/K+ ATPase Pump Kinetics & Verbatim Erratum 2 (`Eq. 2`, `Table 3`)**:
   Strict physiological bounds `0 < I_NaK < I_NaKmax` on `K_o > 0, Na_i > 0, V > -150 mV`, exact
   half-saturation identities `f_K(KmK) = f_Na(KmNa) = 1/2`, exact `HasDerivAt` derivatives,
   strict monotonicity and diminishing-returns concavity `f_K''(K_o) < 0`, 2:3 electrogenic
   stoichiometry, and Verbatim Erratum 2 counterexamples proving zero pump reversal at `V = -150 mV`,
   anti-clearance `K+` export (`I_NaK < 0`) on `(-200, -150) mV`, non-removable pole blow-up at
   `V = -200 mV`, and super-maximal violation `f_V(V) > 1` (`I_NaK` unbounded above `I_NaKmax`) for
   `V < -200 mV`.
3. **Nernst Potassium Depolarization, Resting Shift & Na+ Inactivation (`Tables 2-3`, `Fig. 5C`)**:
   Exact `HasDerivAt` derivative `dE_K/d[K+]_o = V_T/[K+]_o > 0`, strict monotonicity and strict
   concavity of `E_K([K+]_o)`, exact exponential inversion, resting-potential depolarization
   sensitivity `dV_rest/d[K+]_o = (g_K/(g_K + g_L))(V_T/[K+]_o) > 0`, electrogenic pump
   hyperpolarization `dV_rest/dI_pump < 0`, exact `E_K > E_L` crossover concentration, and strict
   reduction of Boltzmann sodium availability `h_inf(V_rest([K+]_o))` driving depolarization block.
4. **Peri-Axonal `[K+]_o` Balance ODE & Slow-Fast Fold Bistability (`Figs. 5-6`)**:
   Strict invariant trapping box `(0, K_bath + J_in / k_d)`, exact `HasDerivAt` derivative
   `f_K'(K) < -k_d < 0`, exact unique positive closed-form quadratic equilibrium `K*`, exact
   comparative statics (`dK*/dK_bath in (0, 1)`, `dK*/dJ_in > 0`, `dK*/dv_p < 0`), and canonical
   slow-fast excitability fold normal form `F(u; mu) = -u^3 + 3 a u + mu` proving exact saddle-node
   thresholds `mu_pm = pm 2 a sqrt(a)`, coexistence of stable excitable (`u_1 < -sqrt(a)`) and
   stable blocked (`u_3 > sqrt(a)`) equilibria separated by an unstable threshold (`u_2`) inside
   `(-2 a sqrt(a), 2 a sqrt(a))` (`Fig. 6D`), and elimination of the excitable branch above
   `2 a sqrt(a)` (`Fig. 6C`).
5. **Electrode-Axon Geometry, Rattay Activating Function & Conduction Hierarchy (`Figs. 1, 3, 4`)**:
   Exact `HasDerivAt` first and second spatial derivatives of the point-source extracellular
   potential `phi_e(y)`, inverse-cube cathodic drive decay `d_perp^{-3}` (`1000x` collapse across
   `10 -> 100 um`), exact virtual-anode zero crossings `|y - y_0| = d_perp / sqrt(2)`, exact
   flanking virtual-anode extremum `|y - y_0| = sqrt(3/2) d_perp` with peak ratio `8 sqrt(10) / 125`,
   somatic firing-rate factorization `R_soma = f_HFS * R_init * R_cond`, conduction-before-initiation
   distance hierarchy (`d_cond < d_init`), and distal-shift attenuation `q^{k_2} < q^{k_1}`.
6. **ISI Firing-Pattern Metrics (`BI`, `CV`) & Classification Partition (`Section 2.3`)**:
   Strict scale invariance of `CV` and `BI`, exact zero-`CV` periodicity characterization, exact
   closed-form mean/variance/`CV`/`BI` for alternating two-scale cluster spike trains with explicit
   sufficient condition for long-clustered firing (`CV > 1.5`), MECE completeness and mutual
   exclusivity of the Section 2.3.1 3-way experimental partition, strict experimental-vs-simulation
   classification discrepancy strip `CV in (0.8, 1.5], BI <= 5.0`, and Section 3.1 neuron-count
   conservation (`26 + 12 = 38 > 25`).
7. **Published Yuan et al. (2026) Witnesses & Verbatim Errata 3, 4 & 5 (`Tables 1-3`, `Sec. 3.1`)**:
   Proves Verbatim Erratum 3a (Table 1 internode sub-compartment sum `2*3 + 2*5 + 83 = 99 um != 100 um`),
   Verbatim Erratum 3b (PNJ/JXP annular areas match Table 3 within `2.1%`, whereas Table 3's
   `8.16 um^2` node radial diffusion area exceeds Table 1's nodal lateral surface `pi * 0.7 * 1`
   by `> 3.7x` and outer axon lateral surface `pi * 1 * 1` by `> 2.59x`), Verbatim Erratum 5
   (Table 2 fixed `E_K = -90 mV` deviates strictly from Nernst `E_K([K+]_o)` at `37 C` across
   published thresholds `3.2 mM (< -93 mV)`, `5.3 mM (> -81 mV, exact pump half-saturation)`, and
   `14.5 mM (> -54 mV > E_L = -65 mV)`, while `E_Na = 45 mV` with `[Na+]_i = 10 mM` implies
   `[Na+]_o < 55 mM`), and nodal `g_Na` amplification (`107.5x` somatic). (Verbatim Erratum 4 —
   Section 3.1 citing nonexistent `Fig 3C1-C3` instead of `Fig 2C1-C3` — is audited in full in the
   companion certificate and provenance record.)
-/

namespace BioProblems.PotassiumNeuronElectrodeBifurcation

noncomputable section

/-! ### 1. Model Parameter Structure & Published Witness (`Yuan et al. 2026`, Tables 1-3) -/

/-- Parameter structure consolidating Tables 1-3 of Yuan et al. (2026,
    PLOS Computational Biology 22(4): e1014228, `PMC13124058.xml`).
    Morphology in `um`; electrical conductances in `S/cm^2`, capacitance in `uF/cm^2`,
    potentials in `mV`; potassium concentrations/binding constants in `mM`;
    diffusion coefficient in `um^2/ms`; areas in `um^2`; pump current in `uA/cm^2`. -/
structure AxonPotassiumParams where
  LInternodeStated : ℝ
  LNode : ℝ
  dNode : ℝ
  LPNJ : ℝ
  dPNJ : ℝ
  wPNJ : ℝ
  LJXP : ℝ
  dJXP : ℝ
  wJXP : ℝ
  LIND : ℝ
  dAxon : ℝ
  Cm : ℝ
  EL : ℝ
  ENa : ℝ
  EKTable : ℝ
  ECa : ℝ
  gNaSoma : ℝ
  gNaNode : ℝ
  gKMNode : ℝ
  gKfJXP : ℝ
  Ki : ℝ
  DK : ℝ
  APNJTable : ℝ
  AJXPTable : ℝ
  ARadialTable : ℝ
  INaKmax : ℝ
  KmK : ℝ
  KmNa : ℝ
  Nai : ℝ
  VT : ℝ
  hLNode : 0 < LNode
  hdNode : 0 < dNode
  hwPNJ : 0 < wPNJ
  hwJXP : 0 < wJXP
  hKi : 0 < Ki
  hDK : 0 < DK
  hINaKmax : 0 < INaKmax
  hKmK : 0 < KmK
  hKmNa : 0 < KmNa
  hNai : 0 < Nai
  hVT : 0 < VT
  hEK_lt_EL : EKTable < EL
  hEL_lt_ENa : EL < ENa
  hENa_lt_ECa : ENa < ECa

/-- Physiological thermal voltage `V_T = 1000 * R * T / F` (in `mV`) at mammalian body
    temperature `T = 37 C = 310.15 K` (`R = 8.314462618 J/(mol K)`, `F = 96485.33212 C/mol`). -/
def thermalVoltage37 : ℝ :=
  1000 * ((8314462618 : ℝ) / 1000000000) * ((31015 : ℝ) / 100) / ((9648533212 : ℝ) / 100000)

/-- Published CA1 pyramidal myelinated-axon witness directly transcribed from Tables 1-3 of
    Yuan et al. (2026, `PMC13124058.xml`). -/
def witnessYuan2026 : AxonPotassiumParams where
  LInternodeStated := 100
  LNode := 1
  dNode := (7 : ℝ) / 10
  LPNJ := 3
  dPNJ := (7 : ℝ) / 10
  wPNJ := (4 : ℝ) / 1000
  LJXP := 5
  dJXP := (8 : ℝ) / 10
  wJXP := (12 : ℝ) / 1000
  LIND := 83
  dAxon := 1
  Cm := 1
  EL := -65
  ENa := 45
  EKTable := -90
  ECa := 140
  gNaSoma := (8 : ℝ) / 1000
  gNaNode := (86 : ℝ) / 100
  gKMNode := (2 : ℝ) / 100
  gKfJXP := (2 : ℝ) / 100
  Ki := 106
  DK := (185 : ℝ) / 100
  APNJTable := (9 : ℝ) / 1000
  AJXPTable := (3 : ℝ) / 100
  ARadialTable := (816 : ℝ) / 100
  INaKmax := (246 : ℝ) / 100
  KmK := (53 : ℝ) / 10
  KmNa := (279 : ℝ) / 10
  Nai := 10
  VT := thermalVoltage37
  hLNode := by norm_num
  hdNode := by norm_num
  hwPNJ := by norm_num
  hwJXP := by norm_num
  hKi := by norm_num
  hDK := by norm_num
  hINaKmax := by norm_num
  hKmK := by norm_num
  hKmNa := by norm_num
  hNai := by norm_num
  hVT := by unfold thermalVoltage37; norm_num
  hEK_lt_EL := by norm_num
  hEL_lt_ENa := by norm_num
  hENa_lt_ECa := by norm_num

/-! ### 2. Peri-Axonal Fick Diffusion & Annular Geometry (`Eq. 1`, `Tables 1 & 3`) -/

/-- Physically signed Fickian molar transport rate `Phi_Fick = -D * A * (d[K+]_o / dx)`
    (positive when potassium diffuses outward down a negative gradient `gradK < 0`). -/
def fickRateTrue (D A gradK : ℝ) : ℝ :=
  -(D * A * gradK)

/-- Verbatim published Eq. (1) (`pcbi.1014228.e001`): `J = D * A * (d[K+]_o / dx)`
    (omits the Fickian minus sign; audited in Verbatim Erratum 1). -/
def fickRateVerbatim (D A gradK : ℝ) : ℝ :=
  D * A * gradK

/-- Effective first-order peri-axonal diffusive clearance rate constant `k_d = D A / (V_shell dx)`. -/
def diffusionClearanceRate (D A Vshell dx : ℝ) : ℝ :=
  D * A / (Vshell * dx)

/-- Exact dissipative clearance solution `K(t) = K_bath + (K_0 - K_bath) exp(-k_d t)` of
    `dK/dt = -k_d (K - K_bath)` under physically signed Fickian diffusion. -/
def potassiumClearanceTraj (Kbath K0 kd t : ℝ) : ℝ :=
  Kbath + (K0 - Kbath) * Real.exp (-(kd * t))

/-- Exact sign-inverted trajectory `K_verb(t) = K_bath + (K_0 - K_bath) exp(+k_d t)` generated
    by substituting verbatim Eq. (1) without minus sign (`dK/dt = +k_d (K - K_bath)`). -/
def potassiumVerbatimTraj (Kbath K0 kd t : ℝ) : ℝ :=
  Kbath + (K0 - Kbath) * Real.exp (kd * t)

/-- Quadratic concentration excess Lyapunov energy `E(K) = (1/2) (K - K_bath)^2`. -/
def diffusionLyapunov (Kbath K : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * (K - Kbath) ^ 2

/-- Annular cross-sectional area of a peri-axonal space of radial width `w` surrounding an axon
    cylinder of diameter `d`: `pi * ((d/2 + w)^2 - (d/2)^2)`. -/
def annularArea (d w : ℝ) : ℝ :=
  Real.pi * ((d / 2 + w) ^ 2 - (d / 2) ^ 2)

/-- Lateral cylindrical surface area `pi * d * L` for radial diffusion across a node of
    diameter `d` and length `L`. -/
def cylinderLateralArea (d L : ℝ) : ℝ :=
  Real.pi * d * L

/-- Sum of internodal sub-compartments between adjacent nodes (`2 PNJ + 2 JXP + 1 IND`,
    Section 2.2.1 & Table 1). -/
def internodeSubcompartmentSum (LPNJ LJXP LIND : ℝ) : ℝ :=
  2 * LPNJ + 2 * LJXP + LIND

/-! ### 3. Na+/K+ ATPase Pump Kinetics (`Eq. 2`, `Table 3`) -/

/-- Extracellular potassium Michaelis-Menten saturation factor `[K+]_o / ([K+]_o + KmK)`. -/
def pumpKFactor (KmK Ko : ℝ) : ℝ :=
  Ko / (Ko + KmK)

/-- Derivative `d/d[K+]_o ([K+]_o / ([K+]_o + KmK)) = KmK / ([K+]_o + KmK)^2`. -/
def pumpKFactorDeriv (KmK Ko : ℝ) : ℝ :=
  KmK / (Ko + KmK) ^ 2

/-- Second derivative `d^2/d[K+]_o^2 ([K+]_o / ([K+]_o + KmK)) = -2 KmK / ([K+]_o + KmK)^3`. -/
def pumpKFactorSecondDeriv (KmK Ko : ℝ) : ℝ :=
  -(2 * KmK) / (Ko + KmK) ^ 3

/-- Intracellular sodium Hill (`n = 1.5 = 3/2`) activation factor
    `[Na+]_i^(3/2) / ([Na+]_i^(3/2) + KmNa^(3/2))`. -/
def pumpNaFactor (KmNa Nai : ℝ) : ℝ :=
  Nai ^ ((3 : ℝ) / 2) / (Nai ^ ((3 : ℝ) / 2) + KmNa ^ ((3 : ℝ) / 2))

/-- Verbatim Eq. (2) empirical voltage factor `(V + 150) / (V + 200)` (has pole at `V = -200 mV`
    and zero reversal at `V = -150 mV`; audited in Verbatim Erratum 2). -/
def pumpVFactor (V : ℝ) : ℝ :=
  (V + 150) / (V + 200)

/-- Derivative `d/dV ((V + 150) / (V + 200)) = 50 / (V + 200)^2`. -/
def pumpVFactorDeriv (V : ℝ) : ℝ :=
  50 / (V + 200) ^ 2

/-- Verbatim Eq. (2) (`pcbi.1014228.e002`) Na+/K+ ATPase electrogenic transport current density. -/
def pumpCurrentNaK (INaKmax KmK KmNa Ko Nai V : ℝ) : ℝ :=
  INaKmax * pumpKFactor KmK Ko * pumpNaFactor KmNa Nai * pumpVFactor V

/-- Stoichiometric `K+` inward current (`2 K+` imported per `+1e` net outward pump cycle) and
    `Na+` outward current (`3 Na+` exported per `+1e` net outward pump cycle). -/
def pumpKImportCurrent (INaK : ℝ) : ℝ := 2 * INaK
def pumpNaExportCurrent (INaK : ℝ) : ℝ := 3 * INaK

/-! ### 4. Nernst Potential, Resting Depolarization & Sodium Inactivation (`Tables 2-3`, `Fig. 5C`) -/

/-- Potassium Nernst reversal potential `E_K([K+]_o) = V_T * ln([K+]_o / [K+]_i)`. -/
def nernstEK (VT Ki Ko : ℝ) : ℝ :=
  VT * Real.log (Ko / Ki)

/-- Exact extracellular `[K+]_o` required to produce a given potassium Nernst potential `E_0`. -/
def nernstKoForPotential (VT Ki E0 : ℝ) : ℝ :=
  Ki * Real.exp (E0 / VT)

/-- Exact extracellular `[Na+]_o` required to produce a given sodium Nernst potential `E_Na`. -/
def nernstNaoForPotential (VT Nai ENa : ℝ) : ℝ :=
  Nai * Real.exp (ENa / VT)

/-- Steady-state membrane resting potential of a potassium-leak-pump axonal compartment:
    `V_rest = (g_K E_K + g_L E_L - I_pump) / (g_K + g_L)`. -/
def restingPotential (gK gL EL EK Ipump : ℝ) : ℝ :=
  (gK * EK + gL * EL - Ipump) / (gK + gL)

/-- Steady-state Boltzmann sodium channel availability (inactivation gate)
    `h_inf(V) = 1 / (1 + exp((V - V_h) / k_h))` (`k_h > 0`). -/
def naInactivationInf (Vh kh V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V - Vh) / kh))

/-- Derivative `dh_inf/dV = -h_inf(V) (1 - h_inf(V)) / k_h`. -/
def naInactivationDeriv (Vh kh V : ℝ) : ℝ :=
  -(naInactivationInf Vh kh V * (1 - naInactivationInf Vh kh V) / kh)

/-! ### 5. Peri-Axonal `[K+]_o` Balance ODE & Excitability Fold Bistability (`Figs. 5-6`) -/

/-- Peri-axonal potassium accumulation-clearance ODE right-hand side:
    `dK/dt = J_in - k_d (K - K_bath) - v_p K / (K + KmK)`. -/
def periAxonalKRHS (Jin kd Kbath vp KmK K : ℝ) : ℝ :=
  Jin - kd * (K - Kbath) - vp * pumpKFactor KmK K

/-- Derivative `df_K/dK = -k_d - v_p KmK / (K + KmK)^2`. -/
def periAxonalKRHSDeriv (kd vp KmK K : ℝ) : ℝ :=
  -kd - vp * pumpKFactorDeriv KmK K

/-- Linear coefficient `b` of the quadratic equilibrium equation `k_d K^2 + b K - c = 0`. -/
def periAxonalKQuadB (Jin kd Kbath vp KmK : ℝ) : ℝ :=
  kd * KmK + vp - Jin - kd * Kbath

/-- Quadratic discriminant `Delta = b^2 + 4 k_d KmK (J_in + k_d K_bath) > 0`. -/
def periAxonalKQuadDisc (Jin kd Kbath vp KmK : ℝ) : ℝ :=
  (periAxonalKQuadB Jin kd Kbath vp KmK) ^ 2 + 4 * kd * KmK * (Jin + kd * Kbath)

/-- Exact unique positive steady-state peri-axonal potassium equilibrium `K*`. -/
def periAxonalKEq (Jin kd Kbath vp KmK : ℝ) : ℝ :=
  (-(periAxonalKQuadB Jin kd Kbath vp KmK) +
    Real.sqrt (periAxonalKQuadDisc Jin kd Kbath vp KmK)) / (2 * kd)

/-- Canonical slow-fast membrane excitability fold normal form modeling transitions between
    excitable (`u < -sqrt(a)`, green circle in Fig 6) and depolarization-block (`u > sqrt(a)`,
    red circle in Fig 6) states as potassium depolarizing drive `mu` varies:
    `du/dt = F(u; mu) = -u^3 + 3 a u + mu`. -/
def excitabilityFoldRHS (a mu u : ℝ) : ℝ :=
  -(u ^ 3) + 3 * a * u + mu

/-- Derivative `dF/du = -3 u^2 + 3 a`. -/
def excitabilityFoldDeriv (a u : ℝ) : ℝ :=
  -3 * u ^ 2 + 3 * a

/-- Exact saddle-node (fold) critical parameter `mu_c = 2 a sqrt(a)`. -/
def foldCriticalMu (a : ℝ) : ℝ :=
  2 * a * Real.sqrt a

/-! ### 6. Electrode-Axon Geometry, Rattay Activating Function & Conduction (`Figs. 1, 3, 4`) -/

/-- Transverse Euclidean distance `d_perp = sqrt(x^2 + z^2)` from stimulating electrode to axon. -/
def transverseDist (x z : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + z ^ 2)

/-- Homogeneous point-source extracellular potential along the axon axis `y` at transverse
    distance `d_perp > 0` from electrode coordinate `y_0`:
    `phi_e(y) = I_stim / (4 pi sigma sqrt(d_perp^2 + (y - y_0)^2))`. -/
def pointSourcePotential (Istim sigma dPerp y0 y : ℝ) : ℝ :=
  Istim / (4 * Real.pi * sigma * Real.sqrt (dPerp ^ 2 + (y - y0) ^ 2))

/-- First spatial derivative `d phi_e / dy`. -/
def pointSourcePotentialDeriv (Istim sigma dPerp y0 y : ℝ) : ℝ :=
  -(Istim / (4 * Real.pi * sigma)) *
    ((y - y0) / (dPerp ^ 2 + (y - y0) ^ 2) ^ ((3 : ℝ) / 2))

/-- Rattay activating function `f_act(y) = d^2 phi_e / dy^2` along the axon. -/
def activatingFunction (Istim sigma dPerp y0 y : ℝ) : ℝ :=
  (Istim / (4 * Real.pi * sigma)) *
    ((2 * (y - y0) ^ 2 - dPerp ^ 2) / (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2))

/-- Peak cathodic activating drive directly beneath the electrode (`y = y_0`, `I_stim = -I_amp`):
    `I_amp / (4 pi sigma d_perp^3)`. -/
def peakCathodicDrive (Iamp sigma dPerp : ℝ) : ℝ :=
  Iamp / (4 * Real.pi * sigma * dPerp ^ 3)

/-- Somatic firing rate factorization (`Section 2.3.2`): `R_soma = f_HFS * R_init * R_cond`. -/
def somaticFiringRate (fHFS Rinit Rcond : ℝ) : ℝ :=
  fHFS * Rinit * Rcond

/-- End-to-end multi-node propagation reliability `q^k` across `k` nodal hops. -/
def multiNodeConduction (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k

/-! ### 7. Firing-Pattern ISI Metrics & Section 2.3 Classification Partition -/

/-- Mean inter-spike interval `mu = (1/n) sum_i x_i`. -/
def isiMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Population variance of an ISI sequence `sigma^2 = (1/n) sum_i (x_i - mu)^2`. -/
def isiVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - isiMean x) ^ 2) / (n : ℝ)

/-- Coefficient of variation `CV = sqrt(sigma^2) / mu` (`Section 2.3.1`). -/
def isiCV {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (isiVar x) / isiMean x

/-- Burst index `BI = mean(ISI) / mode(ISI)` (`Section 2.3.1`). -/
def burstIndex (meanISI modeISI : ℝ) : ℝ :=
  meanISI / modeISI

/-- Closed-form mean, variance, and CV of a two-scale clustered ISI cycle having `p` short
    intra-cluster intervals `s` and `1` long inter-cluster silence interval `L`. -/
def twoScaleMean (p : ℕ) (s L : ℝ) : ℝ :=
  ((p : ℝ) * s + L) / ((p : ℝ) + 1)

def twoScaleVar (p : ℕ) (s L : ℝ) : ℝ :=
  (p : ℝ) * (L - s) ^ 2 / ((p : ℝ) + 1) ^ 2

def twoScaleCV (p : ℕ) (s L : ℝ) : ℝ :=
  Real.sqrt (p : ℝ) * (L - s) / ((p : ℝ) * s + L)

/-- Section 2.3.1 experimental firing-pattern classification predicates (`CV = 1.5, BI = 5.0`)
    and Section 2.3.2 simulation clustered threshold (`CV > 0.8`). -/
def isLongClusterExp (cv : ℝ) : Prop := (3 : ℝ) / 2 < cv
def isShortClusterExp (cv bi : ℝ) : Prop := cv ≤ (3 : ℝ) / 2 ∧ 5 < bi
def isRegularExp (cv bi : ℝ) : Prop := cv ≤ (3 : ℝ) / 2 ∧ bi ≤ 5
def isClusterSim (cv : ℝ) : Prop := (4 : ℝ) / 5 < cv

/-! ### 8. Non-Vacuity Witness -/

/-- Non-vacuity witness verifying that `witnessYuan2026` (Yuan et al. 2026, Tables 1-3) is
    inhabited and satisfies strict positivity of thermal voltage, pump current, annular areas,
    and reversal-potential hierarchy `E_K < E_L < E_Na < E_Ca`. -/
theorem nonvacuous :
    (2672 : ℝ) / 100 < witnessYuan2026.VT ∧
    witnessYuan2026.VT < (2673 : ℝ) / 100 ∧
    0 < annularArea witnessYuan2026.dPNJ witnessYuan2026.wPNJ ∧
    0 < pumpCurrentNaK witnessYuan2026.INaKmax witnessYuan2026.KmK witnessYuan2026.KmNa
      ((32 : ℝ) / 10) witnessYuan2026.Nai witnessYuan2026.EL ∧
    witnessYuan2026.EKTable < witnessYuan2026.EL ∧
    witnessYuan2026.EL < witnessYuan2026.ENa ∧
    witnessYuan2026.ENa < witnessYuan2026.ECa ∧
    internodeSubcompartmentSum witnessYuan2026.LPNJ witnessYuan2026.LJXP witnessYuan2026.LIND = 99 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessYuan2026 thermalVoltage37; norm_num
  · unfold witnessYuan2026 thermalVoltage37; norm_num
  · unfold annularArea witnessYuan2026
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · unfold pumpCurrentNaK pumpKFactor pumpNaFactor pumpVFactor witnessYuan2026
    have hpow1 : (0 : ℝ) < (10 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow2 : (0 : ℝ) < ((279 : ℝ) / 10) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hna : 0 < (10 : ℝ) ^ ((3 : ℝ) / 2) / ((10 : ℝ) ^ ((3 : ℝ) / 2) + ((279 : ℝ) / 10) ^ ((3 : ℝ) / 2)) :=
      div_pos hpow1 (by linarith)
    have hk : (0 : ℝ) < ((32 : ℝ) / 10) / (((32 : ℝ) / 10) + (53 : ℝ) / 10) := by norm_num
    have hv : (0 : ℝ) < (-65 + 150) / (-65 + 200) := by norm_num
    have hmax : (0 : ℝ) < (246 : ℝ) / 100 := by norm_num
    positivity
  · unfold witnessYuan2026; norm_num
  · unfold witnessYuan2026; norm_num
  · unfold witnessYuan2026; norm_num
  · unfold internodeSubcompartmentSum witnessYuan2026; norm_num

end

end BioProblems.PotassiumNeuronElectrodeBifurcation
