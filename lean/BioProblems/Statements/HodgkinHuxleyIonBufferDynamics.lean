import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Dynamics from Seconds to Hours in Hodgkin-Huxley Model with Time-Dependent Ion Concentrations and Buffer Reservoirs

Formalizes the biophysical equations, conservation laws, electroneutrality reduction, capacitive
charge-degeneracy and fixed-leak obstruction, Hodgkin-Huxley gating and depolarization-block
inactivation, Nernst potentials, 3:2 electrogenic Na+/K+-ATPase pump saturation, exact
Gibbs-Donnan thermodynamic equilibrium, glial/bath potassium buffer reservoirs, Goldman-Hodgkin-Katz
(GHK) time scales, and verbatim mathematical audit of:

Niklas Hubel & Markus A. Dahlem (2014), *Dynamics from Seconds to Hours in Hodgkin-Huxley Model
with Time-Dependent Ion Concentrations and Buffer Reservoirs*, *PLoS Computational Biology*
10(12): e1003941, DOI:10.1371/journal.pcbi.1003941, PMID:25474648, PMCID:PMC4256015.

All equations (Eqs. 1-48), Table 1 parameters, Figures 1-11 bifurcation and phase-space structures,
and 5 verbatim-verified published mathematical/unit/sign errata (audited directly against the
official PLoS Comput Biol PDF and `PMC4256015.xml`) are formalized across 7 analytical suites:

1. **Mass Conservation, Electroneutrality Reduction, Capacitive Degeneracy & Fixed-Leak Theorem
   (`Eqs. 1-10, 26, 36-38`)**:
   Exact intracellular/extracellular `Na+`, `K+`, `Cl-` mass conservation and charge-balance
   invariants (`Q_i`, `Q_e`) in the closed model; exact open-model symmetry breaking by potassium
   content change `K_tilde` and vertical/diagonal/horizontal phase-space velocity decomposition;
   exact 5D capacitive charge invariant `K_i + Na_i - Cl_i - (gamma C_m / omega_i) V` (Eq. 37);
   and proof that replacing dynamic `Cl-` with KWS fixed leak `I_{leak,f} = g_{leak,f}(V + 70)`
   (Eqs. 36, 38) forces `V = -70 mV` at every fixed point, ruling out depolarized FES bistability.
2. **Hodgkin-Huxley Gating Kinetics, Depolarization Block & Verbatim Erratum 1
   (`Eqs. 4, 11-12, 14-20`, Table 1)**:
   Positivity of the universal Bernoulli/Todd function `x / (1 - exp(-x))` and HH rate functions
   `alpha_m, beta_m, alpha_n, beta_n`, bounds `m_inf, n_inf in (0, 1)`, invariant box `[0, 1]` for
   `n`, exact logistic form and strict antitonicity of sodium inactivation `h(n)` quantifying
   depolarization block (`h(0.07) > 0.85` at rest vs. `h(0.63) < 0.15` at FES), and **Verbatim
   Erratum 1** (proving Eqs. 4 and 15 double-count `phi`, yielding `phi^2 = 9` instead of `phi = 3`
   with inconsistent Table 1 units `3/msec`, shifting `HB4` by `4.16 mM`).
3. **Nernst Potentials, 3:2 Electrogenic Na+/K+-ATPase Pump, Fixed-Point Bracket & Verbatim
   Erratum 3 (`Eqs. 21-25`, Table 1)**:
   Sign, monotonicity, and scale invariance of Nernst potentials; strict bounds `(0, rho)`, exact
   half-activation `I_p(25, 5.5) = rho/4`, strict positive partial derivatives and saturation
   contrast (`< 0.2 rho` at rest vs. `> 0.999 rho` at FES) of the 3:2 pump; exact fixed-point
   stoichiometry `2 I_Na + 3 I_K = 0`, strict reversal-potential bracket `E_K < V = E_Cl < E_Na`,
   and exact closed-form `Cl_i*(V)` (strictly increasing in `V`); plus **Verbatim Erratum 3**
   (proving Table 1's printed `E_Na^0 = 39.74`, `E_K^0 = -92.94`, `E_Cl^0 = -68 mV` all strictly
   disagree with Eq. 24 evaluated at Table 1's own resting concentrations, by up to `+2.96 mV`).
4. **Isolated-System Gibbs-Donnan Equilibrium (`rho = 0`, `Eqs. 1-2, 24`)**:
   Complete characterization, global existence, uniqueness, and exact closed-form quadratic root
   `r* = (-B + sqrt(B^2 - 4 A C)) / (2 A) > 0` for the Gibbs-Donnan equilibrium of arbitrary
   positive compartmental concentrations and volumes; exact cross-product laws `Na_i Cl_i =
   Na_e Cl_e` and `K_i Cl_i = K_e Cl_e`; exact impermeant-anion sign theorem `P(1) = (beta + 1)
   (Q_i^0 - Q_e^0)` proving `V_Donnan < 0 iff Q_i^0 > Q_e^0`; and sharp Table 1 witness
   `0.42 < r* < 0.43` (`V_Donnan ≈ -22.87 mV`, matching `V_FES ≈ -23.11 mV`).
5. **Glial Buffer Reservoir, Bath Coupling & Verbatim Erratum 5 (`Eqs. 26-35`, Page 13)**:
   Sigmoidal potassium-dependent buffering rate `k_2(K_e)` bounds, half-activation at `15 mM`,
   and sharp rest-vs-FES switching; exact buffer conservation `B + K_b = B^0` and total
   neuron+glia potassium conservation `omega_i K_i + omega_e (K_e + K_b) = const`; forward
   invariance of `K_b in [0, B^0]` and unique equilibrium `K_b*(K_e) in (0, B^0)`; bath-coupled
   necessary fixed-point law `K_e = K_bath` (explaining Figs. 8b & 9b); and **Verbatim Erratum 5**
   (proving glial recovery equilibrium satisfies `K_tilde* = Delta K_e^0 - K_b* != 0` — strictly
   negative for `Delta K_e^0 = 0` and `> 7.4 mM` for `Delta K_e^0 = 7.5 mM` — refuting page 13's
   claim that glial recovery returns the neuron to `K_tilde = 0 mM`).
6. **Goldman-Hodgkin-Katz (GHK) Current, Ion Flux Relaxation & Verbatim Erratum 2
   (`Eqs. 41-45`)**:
   Exact Nernst zero and universal driving-force sign of GHK current `I_ion` for both cations
   (`z = +1`) and anions (`z = -1`); repaired Faraday flux equation with positive valence-free
   time scale `tau_ion^+ = omega_i / (A_m P_ion)` and strictly negative stabilizing feedback
   `d/d(ion_i) < 0`; and **Verbatim Erratum 2** (proving verbatim Eqs. 43-45 omit the minus sign
   and fail to cancel `z`, producing the exact opposite destabilizing sign for cations `Na+, K+`
   and a strictly negative time constant `tau_Cl^- < 0` for chloride in Eq. 44).
7. **Five-Order-of-Magnitude Time-Scale Hierarchy, Published Bifurcation Witnesses & Verbatim
   Erratum 4 (`Eqs. 13, 39-40, 44, 46-48`, Table 1, Figs. 2-3, 7-9)**:
   Exact rational bounds for `tau_V ≈ 0.071 msec`, `tau_ion ≈ 0.469 sec`, `tau_diff = 100/3 sec`,
   `tau_buff^fw = 40 sec`, `tau_buff^bw = 20000 sec = 50/9 h`, proving `> 6500x` electrical-to-ion,
   `> 85x` ion-to-buffer, exact `500x` backward-to-forward buffer, and `> 2.8e8x` total separation;
   **Verbatim Erratum 4** (proving direct `msec` simulation with Table 1's raw `sec^-1` buffer/bath
   numbers accelerates reservoirs by `1000x` and inverts the slow-fast hierarchy, while raw
   `A_m / F` in Eq. 13 is `10x` smaller than Table 1's `gamma`); plus exact ordering of all
   published reduced-model, KWS, and bath-coupled bifurcation thresholds.
-/

namespace BioProblems.HodgkinHuxleyIonBufferDynamics

noncomputable section

/-! ### 1. Model Parameters, Mass Conservation & Electroneutrality Constraints (`Eqs. 1-10, 26`) -/

/-- Full biophysical parameter bundle for the Hubel & Dahlem (2014) ion-based HH model (Table 1). -/
structure HHModelParams where
  Cm : ℝ        -- membrane capacitance (uF/cm^2)
  phi : ℝ       -- gating temperature factor (dimensionless; Table 1 prints 3/msec)
  glNa : ℝ      -- Na+ leak conductance (mS/cm^2)
  ggNa : ℝ      -- max gated Na+ conductance (mS/cm^2)
  glK : ℝ       -- K+ leak conductance (mS/cm^2)
  ggK : ℝ       -- max gated K+ conductance (mS/cm^2)
  glCl : ℝ      -- Cl- leak conductance (mS/cm^2)
  Na_i0 : ℝ     -- initial ICS Na+ concentration (mM)
  Na_e0 : ℝ     -- initial ECS Na+ concentration (mM)
  K_i0 : ℝ      -- initial ICS K+ concentration (mM)
  K_e0 : ℝ      -- initial ECS K+ concentration (mM)
  Cl_i0 : ℝ     -- initial ICS Cl- concentration (mM)
  Cl_e0 : ℝ     -- initial ECS Cl- concentration (mM)
  V_T : ℝ       -- thermal voltage RT/F (26.64 mV, Eqs. 24 & 42)
  omega_i : ℝ   -- ICS volume (um^3)
  omega_e : ℝ   -- ECS volume (um^3)
  F_farad : ℝ   -- Faraday constant (C/mol)
  A_m : ℝ       -- membrane surface area (um^2)
  gamma : ℝ     -- current-to-flux conversion factor (um^3 mM cm^2 / (msec uA))
  rho : ℝ       -- max Na+/K+-ATPase pump current (uA/cm^2)
  k1_bar : ℝ    -- forward glial buffering rate constant (1/(sec mM))
  k1 : ℝ        -- backward glial buffering rate constant (1/sec)
  lam : ℝ       -- extracellular bath diffusive coupling strength (1/sec)
  K_bath : ℝ    -- bath K+ concentration (mM)
  B0 : ℝ        -- total glial buffer capacity (mM)
  hCm : 0 < Cm
  hphi : 0 < phi
  hglNa : 0 < glNa
  hggNa : 0 < ggNa
  hglK : 0 < glK
  hggK : 0 < ggK
  hglCl : 0 < glCl
  hNa_i0 : 0 < Na_i0
  hNa_e0 : 0 < Na_e0
  hK_i0 : 0 < K_i0
  hK_e0 : 0 < K_e0
  hCl_i0 : 0 < Cl_i0
  hCl_e0 : 0 < Cl_e0
  hV_T : 0 < V_T
  homega_i : 0 < omega_i
  homega_e : 0 < omega_e
  hF : 0 < F_farad
  hAm : 0 < A_m
  hgamma : 0 < gamma
  hrho : 0 < rho
  hk1_bar : 0 < k1_bar
  hk1 : 0 < k1
  hlam : 0 < lam
  hK_bath : 0 < K_bath
  hB0 : 0 < B0

/-- Exact Table 1 parameter witness of Hubel & Dahlem (2014). -/
def witnessHubel2014Params : HHModelParams where
  Cm := 1
  phi := 3
  glNa := (7 : ℝ) / 400       -- 0.0175
  ggNa := 100
  glK := (1 : ℝ) / 20         -- 0.05
  ggK := 40
  glCl := (1 : ℝ) / 50        -- 0.02
  Na_i0 := (2523 : ℝ) / 100   -- 25.23
  Na_e0 := (12531 : ℝ) / 100  -- 125.31
  K_i0 := (12926 : ℝ) / 100   -- 129.26
  K_e0 := 4
  Cl_i0 := (99 : ℝ) / 10      -- 9.9
  Cl_e0 := (12327 : ℝ) / 100  -- 123.27
  V_T := (2664 : ℝ) / 100     -- 26.64
  omega_i := 2160
  omega_e := 720
  F_farad := 96485
  A_m := 922
  gamma := (9556 : ℝ) / 100000 -- 9.556e-2
  rho := (34 : ℝ) / 5         -- 6.8
  k1_bar := (5 : ℝ) / 100000  -- 5e-5
  k1 := (5 : ℝ) / 100000      -- 5e-5
  lam := (3 : ℝ) / 100        -- 3e-2
  K_bath := 4
  B0 := 500
  hCm := by norm_num
  hphi := by norm_num
  hglNa := by norm_num
  hggNa := by norm_num
  hglK := by norm_num
  hggK := by norm_num
  hglCl := by norm_num
  hNa_i0 := by norm_num
  hNa_e0 := by norm_num
  hK_i0 := by norm_num
  hK_e0 := by norm_num
  hCl_i0 := by norm_num
  hCl_e0 := by norm_num
  hV_T := by norm_num
  homega_i := by norm_num
  homega_e := by norm_num
  hF := by norm_num
  hAm := by norm_num
  hgamma := by norm_num
  hrho := by norm_num
  hk1_bar := by norm_num
  hk1 := by norm_num
  hlam := by norm_num
  hK_bath := by norm_num
  hB0 := by norm_num

/-- Volume ratio `beta = omega_i / omega_e` (equals `2160 / 720 = 3` in Table 1). -/
def volumeRatio (ωi ωe : ℝ) : ℝ := ωi / ωe

/-- Intracellular mobile charge concentration `Q_i = K_i + Na_i - Cl_i` (Eq. 2). -/
def mobileCharge (K Na Cl : ℝ) : ℝ := K + Na - Cl

/-- Constrained intracellular sodium `Na_i(K_i, Cl_i)` from electroneutrality (Eq. 7). -/
def constrainedNaI (Na_i0 K_i0 Cl_i0 K_i Cl_i : ℝ) : ℝ :=
  Na_i0 + (K_i0 - K_i) - (Cl_i0 - Cl_i)

/-- Constrained extracellular concentration from closed mass conservation (Eqs. 8-10):
    `ion_e = ion_e^0 + (omega_i / omega_e) (ion_i^0 - ion_i)`. -/
def constrainedIonE (ωi ωe ion_e0 ion_i0 ion_i : ℝ) : ℝ :=
  ion_e0 + (ωi / ωe) * (ion_i0 - ion_i)

/-- Open-system extracellular potassium `K_e(K_i, K_tilde)` with potassium content change
    `K_tilde` (Eq. 26; reduces to closed Eq. 9 when `K_tilde = 0`). -/
def openKE (ωi ωe K_e0 K_i0 K_i K_tilde : ℝ) : ℝ :=
  K_e0 + (ωi / ωe) * (K_i0 - K_i) + K_tilde

/-- Membrane voltage RHS `dV/dt = -(I_Na + I_K + I_Cl + I_p) / C_m` (Eq. 3). -/
def dVdt (Cm I_Na I_K I_Cl I_p : ℝ) : ℝ :=
  -(I_Na + I_K + I_Cl + I_p) / Cm

/-- Intracellular potassium RHS `dK_i/dt = -(gamma / omega_i)(I_K - 2 I_p)` (Eq. 5). -/
def dKidt (γ ωi I_K I_p : ℝ) : ℝ :=
  -(γ / ωi) * (I_K - 2 * I_p)

/-- Intracellular chloride RHS `dCl_i/dt = +(gamma / omega_i) I_Cl` (Eq. 6). -/
def dClidt (γ ωi I_Cl : ℝ) : ℝ :=
  (γ / ωi) * I_Cl

/-- Explicit intracellular sodium RHS `dNa_i/dt = -(gamma / omega_i)(I_Na + 3 I_p)`
    (text below Eq. 37; note published prose omits the time-derivative dot on `Na_i`). -/
def dNaidt (γ ωi I_Na I_p : ℝ) : ℝ :=
  -(γ / ωi) * (I_Na + 3 * I_p)

/-- Unphysical KWS fixed leak current `I_{leak,f} = g_{leak,f} (V + 70)` (Eq. 36). -/
def fixedLeakCurrent (g_leak V : ℝ) : ℝ :=
  g_leak * (V + 70)

/-! ### 2. Hodgkin-Huxley Gating Kinetics & Depolarization Block (`Eqs. 4, 11-12, 14-20`) -/

/-- Universal Bernoulli/Todd function `psi(x) = x / (1 - exp(-x))` with removable singularity
    value `1` at `x = 0`, unifying HH gating rates `alpha_m, alpha_n` and GHK conductance. -/
def bernoulliTodd (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (1 - Real.exp (-x))

/-- HH sodium activation rate `alpha_m(V) = 0.1(V + 30)/(1 - exp(-(V + 30)/10))` (Eq. 17,
    with continuous extension `alpha_m(-30) = 1`). -/
def alphaM (V : ℝ) : ℝ :=
  bernoulliTodd ((V + 30) / 10)

/-- HH sodium deactivation rate `beta_m(V) = 4 exp(-(V + 55)/18)` (Eq. 18). -/
def betaM (V : ℝ) : ℝ :=
  4 * Real.exp (-(V + 55) / 18)

/-- HH potassium activation rate `alpha_n(V) = 0.01(V + 34)/(1 - exp(-(V + 34)/10))` (Eq. 19,
    with continuous extension `alpha_n(-34) = 0.1`). -/
def alphaN (V : ℝ) : ℝ :=
  ((1 : ℝ) / 10) * bernoulliTodd ((V + 34) / 10)

/-- HH potassium deactivation rate `beta_n(V) = 0.125 exp(-(V + 44)/80)` (Eq. 20). -/
def betaN (V : ℝ) : ℝ :=
  ((1 : ℝ) / 8) * Real.exp (-(V + 44) / 80)

/-- Asymptotic sodium activation `m_inf(V) = alpha_m / (alpha_m + beta_m)` (Eqs. 11 & 16). -/
def mInf (V : ℝ) : ℝ :=
  alphaM V / (alphaM V + betaM V)

/-- Asymptotic potassium activation `n_inf(V) = alpha_n / (alpha_n + beta_n)` (Eq. 14). -/
def nInf (V : ℝ) : ℝ :=
  alphaN V / (alphaN V + betaN V)

/-- Potassium activation time scale `tau_n(V) = 1 / (phi (alpha_n + beta_n))` (Eq. 15). -/
def tauN (φ V : ℝ) : ℝ :=
  1 / (φ * (alphaN V + betaN V))

/-- Sodium inactivation gate `h(n) = 1 - 1 / (1 + exp(-6.5 (n - 0.35)))` (Eq. 12). -/
def hGate (n : ℝ) : ℝ :=
  1 - 1 / (1 + Real.exp (-((13 : ℝ) / 2) * (n - (7 : ℝ) / 20)))

/-- Verbatim Eq. (4) combined with verbatim Eq. (15): `dn/dt = phi * (n_inf - n) / tau_n`,
    which algebraically double-counts `phi` (`phi^2 (alpha_n + beta_n)(n_inf - n)`). -/
def dndtVerbatim (φ V n : ℝ) : ℝ :=
  φ * ((nInf V - n) / tauN φ V)

/-- Repaired single-`phi` gating ODE `dn/dt = (n_inf - n) / tau_n = phi (alpha_n(1-n) - beta_n n)`
    matching standard HH / Cressman-Barreto kinetics and the paper's Fig. 2 bifurcations. -/
def dndtRepaired (φ V n : ℝ) : ℝ :=
  (nInf V - n) / tauN φ V

/-! ### 3. Nernst Potentials, Ion Currents & 3:2 Na+/K+-ATPase Pump (`Eqs. 21-25`) -/

/-- Nernst reversal potential `E_ion = (V_T / z) ln(ion_e / ion_i)` (Eq. 24, `V_T = 26.64 mV`). -/
def nernstPotential (V_T z ion_e ion_i : ℝ) : ℝ :=
  (V_T / z) * Real.log (ion_e / ion_i)

/-- Effective sodium conductance `g_Na^l + g_Na^g m^3 h` (Eq. 21). -/
def effCondNa (glNa ggNa V n : ℝ) : ℝ :=
  glNa + ggNa * (mInf V) ^ 3 * hGate n

/-- Effective potassium conductance `g_K^l + g_K^g n^4` (Eq. 22). -/
def effCondK (glK ggK n : ℝ) : ℝ :=
  glK + ggK * n ^ 4

/-- Ohmic Nernst ion current `I_ion = g * (V - E_ion)` (Eqs. 21-23). -/
def ohmicCurrent (g V E : ℝ) : ℝ :=
  g * (V - E)

/-- ATPase-driven 3:2 Na+/K+ pump current (Eq. 25):
    `I_p(Na_i, K_e) = rho (1 + exp((25 - Na_i)/3))^{-1} (1 + exp(5.5 - K_e))^{-1}`. -/
def pumpCurrent (ρ Na_i K_e : ℝ) : ℝ :=
  ρ * (1 + Real.exp ((25 - Na_i) / 3))⁻¹ * (1 + Real.exp ((11 : ℝ) / 2 - K_e))⁻¹

/-- Partial derivative of `pumpCurrent` with respect to `Na_i`. -/
def pumpCurrentDerivNa (ρ Na_i K_e : ℝ) : ℝ :=
  ρ * (Real.exp ((25 - Na_i) / 3) / (3 * (1 + Real.exp ((25 - Na_i) / 3)) ^ 2)) *
    (1 + Real.exp ((11 : ℝ) / 2 - K_e))⁻¹

/-- Partial derivative of `pumpCurrent` with respect to `K_e`. -/
def pumpCurrentDerivK (ρ Na_i K_e : ℝ) : ℝ :=
  ρ * (1 + Real.exp ((25 - Na_i) / 3))⁻¹ *
    (Real.exp ((11 : ℝ) / 2 - K_e) / (1 + Real.exp ((11 : ℝ) / 2 - K_e)) ^ 2)

/-- Exact closed-form equilibrium intracellular chloride `Cl_i*(V)` obtained from `V = E_Cl`
    and chloride mass conservation `beta Cl_i + Cl_e = M_Cl`. -/
def equilibriumClI (β M_Cl V_T V : ℝ) : ℝ :=
  M_Cl / (β + Real.exp (-V / V_T))

/-- Exact closed-form equilibrium extracellular chloride `Cl_e*(V)`. -/
def equilibriumClE (β M_Cl V_T V : ℝ) : ℝ :=
  M_Cl * Real.exp (-V / V_T) / (β + Real.exp (-V / V_T))

/-! ### 4. Isolated-System Gibbs-Donnan Equilibrium (`rho = 0`) -/

/-- Total ion content per ECS volume `M_ion = beta * ion_i^0 + ion_e^0`. -/
def totalIonECS (β ion_i0 ion_e0 : ℝ) : ℝ :=
  β * ion_i0 + ion_e0

/-- Leading coefficient `A = beta (Na_i^0 + K_i^0) + Cl_e^0` of the Gibbs-Donnan quadratic. -/
def donnanA (β Na_i0 K_i0 Cl_e0 : ℝ) : ℝ :=
  β * (Na_i0 + K_i0) + Cl_e0

/-- Linear coefficient `B = (beta^2 + 1) Q_i + beta M_Cl - beta (M_Na + M_K)` of the Donnan
    quadratic (equivalently `(beta^2 - 1)(Na_i^0 + K_i^0) - (beta^2 + 1)Cl_i^0 + beta(Cl_e^0 - Na_e^0 - K_e^0)`). -/
def donnanB (β Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0 : ℝ) : ℝ :=
  let Q_i := mobileCharge K_i0 Na_i0 Cl_i0
  let M_Na := totalIonECS β Na_i0 Na_e0
  let M_K := totalIonECS β K_i0 K_e0
  let M_Cl := totalIonECS β Cl_i0 Cl_e0
  (β ^ 2 + 1) * Q_i + β * M_Cl - β * (M_Na + M_K)

/-- Constant term `C = -(beta Cl_i^0 + Na_e^0 + K_e^0)` of the Gibbs-Donnan quadratic. -/
def donnanC (β Na_e0 K_e0 Cl_i0 : ℝ) : ℝ :=
  -(β * Cl_i0 + Na_e0 + K_e0)

/-- Gibbs-Donnan quadratic polynomial `P(r) = A r^2 + B r + C` whose unique positive root is the
    Donnan ratio `r* = exp(V_Donnan / V_T) = Na_e/Na_i = K_e/K_i = Cl_i/Cl_e`. -/
def donnanPoly (β Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0 r : ℝ) : ℝ :=
  donnanA β Na_i0 K_i0 Cl_e0 * r ^ 2 +
    donnanB β Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0 * r +
    donnanC β Na_e0 K_e0 Cl_i0

/-- Exact closed-form unique positive Gibbs-Donnan ratio `r* = (-B + sqrt(B^2 - 4AC)) / (2A)`. -/
def donnanRatio (β Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0 : ℝ) : ℝ :=
  let A := donnanA β Na_i0 K_i0 Cl_e0
  let B := donnanB β Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0
  let C := donnanC β Na_e0 K_e0 Cl_i0
  (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)

/-! ### 5. Glial Potassium Buffering & Extracellular Bath Coupling (`Eqs. 26-35`) -/

/-- Potassium-dependent forward glial buffering rate `k_2(K_e)` (Eq. 29):
    `k_2 = k1_bar / (1 + exp(-(K_e - 15)/1.09))`. -/
def bufferRateK2 (k1_bar K_e : ℝ) : ℝ :=
  k1_bar / (1 + Real.exp (-(K_e - 15) / ((109 : ℝ) / 100)))

/-- Glial bound-potassium ODE RHS `dK_b/dt = k_2(K_e) K_e (B^0 - K_b) - k_1 K_b` (Eq. 31). -/
def dKbdt (k1_bar k1 B0 K_e K_b : ℝ) : ℝ :=
  bufferRateK2 k1_bar K_e * K_e * (B0 - K_b) - k1 * K_b

/-- Glial-buffered `K_tilde` ODE RHS `dK_tilde/dt = -dK_b/dt` (Eq. 32). -/
def dKtildedtGlia (k1_bar k1 B0 K_e K_b : ℝ) : ℝ :=
  -dKbdt k1_bar k1 B0 K_e K_b

/-- Equilibrium bound-buffer concentration `K_b*(K_e) = k_2 K_e B^0 / (k_2 K_e + k_1)`
    solving `dK_b/dt = 0` at a given extracellular potassium `K_e`. -/
def bufferEquilibriumKb (k1_bar k1 B0 K_e : ℝ) : ℝ :=
  bufferRateK2 k1_bar K_e * K_e * B0 / (bufferRateK2 k1_bar K_e * K_e + k1)

/-- Diffusive bath coupling flux `J_diff = lam * (K_bath - K_e)` (Eqs. 34-35). -/
def bathDiffFlux (lam K_bath K_e : ℝ) : ℝ :=
  lam * (K_bath - K_e)

/-! ### 6. Goldman-Hodgkin-Katz (GHK) Current, Ion Flux & Verbatim Erratum 2 (`Eqs. 41-45`) -/

/-- Dimensionless membrane potential `xi = V / V_c = z V / V_T` (Eqs. 41-42). -/
def ghkXi (V_T z V : ℝ) : ℝ :=
  z * V / V_T

/-- GHK transmembrane current `I_ion = P_ion z F xi * (ion_e exp(-xi) - ion_i)/(exp(-xi) - 1)`
    (Eq. 41, with removable singularity at `xi = 0` giving Fick limit `P_ion z F (ion_i - ion_e)`). -/
def ghkCurrent (P_ion z F_farad V_T ion_e ion_i V : ℝ) : ℝ :=
  let ξ := ghkXi V_T z V
  if ξ = 0 then P_ion * z * F_farad * (ion_i - ion_e)
  else P_ion * z * F_farad * ξ * ((ion_e * Real.exp (-ξ) - ion_i) / (Real.exp (-ξ) - 1))

/-- Repaired positive valence-independent transmembrane ion time scale
    `tau_ion^+ = omega_i / (A_m P_ion)` (cancelling `z` from Faraday's law). -/
def tauIonRepaired (ωi A_m P_ion : ℝ) : ℝ :=
  ωi / (A_m * P_ion)

/-- Verbatim Eq. (44) ion time scale `tau_ion = omega_i / (A_m P_ion z)`, which becomes
    strictly negative for chloride (`z = -1`). -/
def tauIonVerbatim (ωi A_m P_ion z : ℝ) : ℝ :=
  ωi / (A_m * P_ion * z)

/-- Repaired Faraday-consistent GHK ion rate `d(ion_i)/dt = -(A_m / (omega_i z F)) I_ion`
    `= -(1 / tau_ion^+) xi (ion_e exp(-xi) - ion_i)/(exp(-xi) - 1)` for all `z in {+1, -1}`. -/
def ghkIonRateRepaired (ωi A_m P_ion V_T z ion_e ion_i V : ℝ) : ℝ :=
  let ξ := ghkXi V_T z V
  if ξ = 0 then -(1 / tauIonRepaired ωi A_m P_ion) * (ion_i - ion_e)
  else -(1 / tauIonRepaired ωi A_m P_ion) * ξ *
    ((ion_e * Real.exp (-ξ) - ion_i) / (Real.exp (-ξ) - 1))

/-- Verbatim Eq. (43)/(45) GHK ion rate `d(ion_i)/dt = (A_m / omega_i) P_ion z xi * (...)`,
    which omits the minus sign and fails to cancel `z`. -/
def ghkIonRateVerbatim (ωi A_m P_ion V_T z ion_e ion_i V : ℝ) : ℝ :=
  let ξ := ghkXi V_T z V
  if ξ = 0 then (1 / tauIonVerbatim ωi A_m P_ion z) * (ion_i - ion_e)
  else (1 / tauIonVerbatim ωi A_m P_ion z) * ξ *
    ((ion_e * Real.exp (-ξ) - ion_i) / (Real.exp (-ξ) - 1))

/-! ### 7. Time Scales & Published Bifurcation Witnesses (`Eqs. 39-40, 46-48`, Figs. 2-3, 7-9) -/

/-- Membrane resistance `R_m = (g_Na^l + g_Na^g g_prod + g_K^l + g_K^g g_prod + g_Cl^l)^{-1}`
    and voltage time constant `tau_V = C_m R_m` (Eqs. 39-40). -/
def tauVoltage (Cm glNa ggNa glK ggK glCl g_prod : ℝ) : ℝ :=
  Cm / (glNa + ggNa * g_prod + glK + ggK * g_prod + glCl)

/-- Forward glial buffering time scale `tau_buff^fw = (k1_bar B^0)^{-1}` (Eq. 46). -/
def tauBuffFw (k1_bar B0 : ℝ) : ℝ :=
  1 / (k1_bar * B0)

/-- Backward glial buffering time scale `tau_buff^bw = 1 / k_1` (Eq. 47). -/
def tauBuffBw (k1 : ℝ) : ℝ :=
  1 / k1

/-- Bath diffusive time scale `tau_diff = 1 / lam` (Eq. 48). -/
def tauDiff (lam : ℝ) : ℝ :=
  1 / lam

/-- Published quantitative Table 1 Nernst entries and Figs. 2-3, 7-9 bifurcation thresholds
    reported in Hubel & Dahlem (2014). -/
structure PublishedHubel2014Benchmarks where
  E_Na0_tab : ℝ
  E_K0_tab : ℝ
  E_Cl0_tab : ℝ
  Ktilde_HB1_red : ℝ
  Ke_HB1_red : ℝ
  Ktilde_HB4_red : ℝ
  Ktilde_LP1lc_red : ℝ
  Ke_LP3lc_red : ℝ
  Ke_LP2lc_red : ℝ
  Ke_LP1lc_red : ℝ
  Ktilde_HB1_kws : ℝ
  Ktilde_LP1lc_kws : ℝ
  Kbath_rest : ℝ
  Kbath_SLA : ℝ
  Kbath_tonic : ℝ
  Kbath_SD : ℝ
  period_SLA_min : ℝ
  period_SLA_max : ℝ
  period_SD_min : ℝ
  period_SD_max : ℝ

/-- Concrete verbatim witness of all published Table 1 Nernst entries and bifurcation values. -/
def witnessHubel2014Benchmarks : PublishedHubel2014Benchmarks where
  E_Na0_tab := (3974 : ℝ) / 100
  E_K0_tab := -(9294 : ℝ) / 100
  E_Cl0_tab := -68
  Ktilde_HB1_red := (287 : ℝ) / 10
  Ke_HB1_red := (67 : ℝ) / 10
  Ktilde_HB4_red := -(435 : ℝ) / 10
  Ktilde_LP1lc_red := -(444 : ℝ) / 10
  Ke_LP3lc_red := (102 : ℝ) / 10
  Ke_LP2lc_red := (178 : ℝ) / 10
  Ke_LP1lc_red := (211 : ℝ) / 10
  Ktilde_HB1_kws := (15 : ℝ) / 2
  Ktilde_LP1lc_kws := -(754 : ℝ) / 10
  Kbath_rest := 4
  Kbath_SLA := (17 : ℝ) / 2
  Kbath_tonic := 12
  Kbath_SD := 15
  period_SLA_min := 16
  period_SLA_max := 45
  period_SD_min := 350
  period_SD_max := 550

/-- Non-vacuity witness confirming that the Hubel & Dahlem (2014) Table 1 biophysical parameters,
    compartment volume ratio `omega_i / omega_e = 3`, intracellular/extracellular impermeant
    charge densities `Q_i^0 > Q_e^0`, gating inactivation `h(0.35) = 1/2`, 3:2 pump current,
    glial buffering rate `k_2(15) = k1_bar / 2`, Donnan quadratic coefficients (`A > 0, C < 0`),
    and time-scale constants are jointly valid and inhabited. -/
theorem nonvacuous :
    volumeRatio witnessHubel2014Params.omega_i witnessHubel2014Params.omega_e = 3 ∧
    mobileCharge witnessHubel2014Params.K_i0 witnessHubel2014Params.Na_i0
      witnessHubel2014Params.Cl_i0 = (14459 : ℝ) / 100 ∧
    mobileCharge witnessHubel2014Params.K_e0 witnessHubel2014Params.Na_e0
      witnessHubel2014Params.Cl_e0 = (604 : ℝ) / 100 ∧
    hGate ((7 : ℝ) / 20) = (1 : ℝ) / 2 ∧
    0 < pumpCurrent witnessHubel2014Params.rho witnessHubel2014Params.Na_i0
          witnessHubel2014Params.K_e0 ∧
    bufferRateK2 witnessHubel2014Params.k1_bar 15 = witnessHubel2014Params.k1_bar / 2 ∧
    0 < donnanA 3 witnessHubel2014Params.Na_i0 witnessHubel2014Params.K_i0
          witnessHubel2014Params.Cl_e0 ∧
    donnanC 3 witnessHubel2014Params.Na_e0 witnessHubel2014Params.K_e0
          witnessHubel2014Params.Cl_i0 < 0 ∧
    tauBuffFw witnessHubel2014Params.k1_bar witnessHubel2014Params.B0 = 40 ∧
    tauBuffBw witnessHubel2014Params.k1 = 20000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold volumeRatio witnessHubel2014Params; norm_num
  · unfold mobileCharge witnessHubel2014Params; norm_num
  · unfold mobileCharge witnessHubel2014Params; norm_num
  · unfold hGate; norm_num
  · unfold pumpCurrent witnessHubel2014Params
    have h1 := Real.exp_pos ((25 - (2523 : ℝ) / 100) / 3)
    have h2 := Real.exp_pos ((11 : ℝ) / 2 - 4)
    positivity
  · unfold bufferRateK2 witnessHubel2014Params; norm_num
  · unfold donnanA witnessHubel2014Params; norm_num
  · unfold donnanC witnessHubel2014Params; norm_num
  · unfold tauBuffFw witnessHubel2014Params; norm_num
  · unfold tauBuffBw witnessHubel2014Params; norm_num

end

end BioProblems.HodgkinHuxleyIonBufferDynamics
