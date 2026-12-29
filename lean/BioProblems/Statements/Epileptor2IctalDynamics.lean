import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Minimal Model of Interictal and Ictal Discharges (Epileptor-2)

Formalizes the four-dimensional slow-fast biophysical population ODE system (Eqs. 1-8),
quadratic integrate-and-fire observer neuron (Eqs. 9-10), planar fast excitable subsystem
(Eqs. 3'-5'), averaged slow ionic subsystem (Eqs. 1', 2', 5'', 8'), exact parameter sets,
and 5 verbatim published errata audited directly against `PMC6005638.xml` for:

Anton V. Chizhov, Artyom V. Zefirov, Dmitry V. Amakhin, Elena Yu. Smirnova,
and Aleksey V. Zaitsev (2018),
*Minimal model of interictal and ictal discharges Epileptor-2*,
*PLoS Computational Biology* 14(5):e1006186,
DOI:10.1371/journal.pcbi.1006186, PMID:29851959, PMCID:PMC6005638.
-/

namespace BioProblems.Epileptor2IctalDynamics

noncomputable section

/-! ### 1. Model Parameters (`PMC6005638.xml`, Results: Governing equations) -/

/-- Complete parameter set of Epileptor-2 (Eqs. 1-10) in normalized conductance form (`u / g_L`). -/
structure Epileptor2Params where
  tauK : ℝ          -- [K]_o relaxation time constant [s]
  tauNa : ℝ         -- [Na]_i relaxation time constant [s]
  tauM : ℝ          -- membrane time constant C / g_L [s]
  tauD : ℝ          -- synaptic depression recovery time constant [s]
  dKo : ℝ           -- extracellular potassium increment per spike [mM]
  dNai : ℝ          -- intracellular sodium increment per spike [mM]
  dxD : ℝ           -- synaptic resource depletion fraction per spike [dimensionless]
  sigmaRatio : ℝ    -- normalized noise amplitude sigma / g_L [mV]
  rho : ℝ           -- maximal Na+/K+-ATPase pump flux [mM/s]
  gamma : ℝ         -- intracellular-to-extracellular volume ratio [dimensionless]
  gsynRatio : ℝ     -- normalized postsynaptic charge G_syn / g_L [mV * s]
  gKleakRatio : ℝ   -- normalized potassium leak conductance g_{K,leak} / g_L [dimensionless]
  Ko0 : ℝ           -- initial/baseline extracellular potassium concentration [mM]
  Kbath : ℝ         -- bath extracellular potassium concentration [mM]
  Nai0 : ℝ          -- initial/resting intracellular sodium concentration [mM]
  nuMax : ℝ         -- maximal population firing rate [Hz]
  Vth : ℝ           -- firing threshold depolarization [mV]
  kNu : ℝ           -- sigmoid firing-rate gain [mV]
  nernstSlope : ℝ   -- Nernst thermal prefactor [mV] (Eq. 7: 26.6 mV)
  Ki : ℝ            -- intracellular potassium reference [mM] (Eq. 7: 130 mM)
  qifCU : ℝ         -- QIF observer membrane capacitance C_U [pF] (Eq. 9: 200 pF)
  qifGU : ℝ         -- QIF observer quadratic conductance g_U [nS/mV] (Eq. 9: 0.4 nS/mV)
  qifVT : ℝ         -- QIF observer spike threshold V^T [mV] (Eq. 10: 25 mV)
  qifVreset : ℝ     -- QIF observer reset potential V_reset [mV] (Eq. 10: -50 mV)
  qifU1 : ℝ         -- QIF observer lower resting root U_1 [mV] (Eq. 9: -60 mV)
  qifU2 : ℝ         -- QIF observer upper threshold root U_2 [mV] (Eq. 9: -40 mV)
  qifU0 : ℝ         -- QIF observer initial condition U(0) [mV] (-70 mV)

/-- Basic ictal-regime parameter set verbatim from `PMC6005638.xml` (Figs. 4-5, 10). -/
def basicParams : Epileptor2Params where
  tauK := 100
  tauNa := 20
  tauM := 1 / 100
  tauD := 2
  dKo := 2 / 100
  dNai := 3 / 100
  dxD := 1 / 100
  sigmaRatio := 25
  rho := 2 / 10
  gamma := 10
  gsynRatio := 5
  gKleakRatio := 1 / 2
  Ko0 := 3
  Kbath := 85 / 10
  Nai0 := 10
  nuMax := 100
  Vth := 25
  kNu := 20
  nernstSlope := 266 / 10
  Ki := 130
  qifCU := 200
  qifGU := 4 / 10
  qifVT := 25
  qifVreset := -50
  qifU1 := -60
  qifU2 := -40
  qifU0 := -70

/-- Interictal-only regime parameter set (`Fig. 3`, `tau_K = 10 s`). -/
def interictalParams : Epileptor2Params :=
  { basicParams with tauK := 10 }

/-- Normal physiological bath potassium parameter set (`Fig. 10C`, `[K]_bath = 3 mM`). -/
def normalBathParams : Epileptor2Params :=
  { basicParams with Kbath := 3 }

/-! ### 2. Core Biophysical Kinetics & 17 Displayed Equations (`Eqs. 1-10, 1'-5', 5'', 8'`) -/

/-- Cressman et al. (2009) Na+/K+-ATPase pump flux `I_pump` (`Eqs. 8, 8'`). -/
def ipump (rho Ko Nai : ℝ) : ℝ :=
  rho / ((1 + Real.exp (35 / 10 - Ko)) * (1 + Real.exp ((25 - Nai) / 3)))

/-- Nernst potassium reversal potential `V_K = 26.6 * ln([K]_o / 130)` (`Eq. 7`). -/
def nernstVK (slope Ki Ko : ℝ) : ℝ :=
  slope * Real.log (Ko / Ki)

/-- Potassium reversal potential deflection `V_K([K]_o) - V_K([K]_o^0)` (`Eqs. 6, 7`). -/
def deltaVK (slope Ko0 Ko : ℝ) : ℝ :=
  slope * Real.log (Ko / Ko0)

/-- Rectified sigmoidal population firing-rate function `nu(V)` (`Eqs. 5, 5'`). -/
def firingRate (nuMax Vth kNu V : ℝ) : ℝ :=
  nuMax * max 0 (2 / (1 + Real.exp (-2 * (V - Vth) / kNu)) - 1)

/-- Normalized deterministic neuronal input current `u(t) / g_L` (`Eq. 6`, `sigma = 0`). -/
def uNorm (p : Epileptor2Params) (Ko V xD : ℝ) : ℝ :=
  p.gKleakRatio * (nernstVK p.nernstSlope p.Ki Ko - nernstVK p.nernstSlope p.Ki p.Ko0) +
    p.gsynRatio * firingRate p.nuMax p.Vth p.kNu V * (xD - 1 / 2)

/-- Extracellular potassium concentration ODE right-hand side `d[K]_o / dt` (`Eq. 1`). -/
def dKoDt (p : Epileptor2Params) (Ko Nai nu : ℝ) : ℝ :=
  (p.Kbath - Ko) / p.tauK - 2 * p.gamma * ipump p.rho Ko Nai + p.dKo * nu

/-- Intracellular sodium concentration ODE right-hand side `d[Na]_i / dt` (`Eq. 2`). -/
def dNaiDt (p : Epileptor2Params) (Ko Nai nu : ℝ) : ℝ :=
  (p.Nai0 - Nai) / p.tauNa - 3 * ipump p.rho Ko Nai + p.dNai * nu

/-- Normalized deterministic membrane depolarization ODE `dV / dt` (`Eqs. 3, 3'`). -/
def dVDt (p : Epileptor2Params) (Ko V xD : ℝ) : ℝ :=
  (-V + uNorm p Ko V xD) / p.tauM

/-- Short-term synaptic depression ODE `dx^D / dt` (`Eqs. 4, 4'`). -/
def dxDDt (p : Epileptor2Params) (xD nu : ℝ) : ℝ :=
  (1 - xD) / p.tauD - p.dxD * xD * nu

/-- Quasi-steady-state synaptic resource `x^D_*(nu) = 1 / (1 + tau_D * dx^D * nu)`. -/
def xDSteady (tauD dxD nu : ℝ) : ℝ :=
  1 / (1 + tauD * dxD * nu)

/-- Active-branch `V`-nullcline `x^D_V(V)` of the deterministic fast subsystem (`Eqs. 3', 6, 7`). -/
def fastVNullcline (p : Epileptor2Params) (Ko V : ℝ) : ℝ :=
  1 / 2 + (V - p.gKleakRatio * deltaVK p.nernstSlope p.Ko0 Ko) /
    (p.gsynRatio * firingRate p.nuMax p.Vth p.kNu V)

/-- Reduced 1D deterministic fast-subsystem equilibrium residual along the `x^D`-nullcline. -/
def fastEqResidual (p : Epileptor2Params) (Ko V : ℝ) : ℝ :=
  -V + p.gKleakRatio * deltaVK p.nernstSlope p.Ko0 Ko +
    p.gsynRatio * firingRate p.nuMax p.Vth p.kNu V *
      (xDSteady p.tauD p.dxD (firingRate p.nuMax p.Vth p.kNu V) - 1 / 2)

/-- Quadratic integrate-and-fire observer drift `C_U dU/dt = g_U (U - U_1)(U - U_2) + u` (`Eq. 9`). -/
def qifDrift (gU U1 U2 U u : ℝ) : ℝ :=
  gU * (U - U1) * (U - U2) + u

/-- Exact QIF observer saddle-node rheobase current `u_rheo = g_U (U_2 - U_1)^2 / 4`. -/
def qifRheobase (gU U1 U2 : ℝ) : ℝ :=
  gU * (U2 - U1) ^ 2 / 4

/-- Polynomial branch of the averaged firing rate `nu_bar([K]_o)` (`Eq. 5''`, `[K]_o >= 4.5 mM`). -/
def nuBarPoly (Ko : ℝ) : ℝ :=
  -639093 / 10000 + 200921 / 10000 * Ko - 153505 / 100000 * Ko ^ 2 +
    533615 / 10000000 * Ko ^ 3 - 690027 / 1000000000 * Ko ^ 4

/-- Piecewise-smooth averaged firing rate `nu_bar([K]_o)` (`Eq. 5''`). -/
def nuBar (Ko : ℝ) : ℝ :=
  if Ko < 9 / 2 then 0 else nuBarPoly Ko

/-- Reduced slow-subsystem potassium ODE (`Eq. 1'`). -/
def slowDKoDt (p : Epileptor2Params) (Ko Nai : ℝ) : ℝ :=
  dKoDt p Ko Nai (nuBar Ko)

/-- Reduced slow-subsystem sodium ODE (`Eq. 2'`). -/
def slowDNaiDt (p : Epileptor2Params) (Ko Nai : ℝ) : ℝ :=
  dNaiDt p Ko Nai (nuBar Ko)

/-! ### 3. Published Benchmark Values for Audit (`PMC6005638.xml`) -/

/-- Critical bath potassium printed in Results & Fig. 10D (`6.42017 mM`). -/
def publishedKbathCrit : ℝ := 642017 / 100000

/-- GABA reversal / voltage-clamp holding potential printed in Results text (`-50 mV`). -/
def publishedVGabaText : ℝ := -50

/-- GABA reversal / voltage-clamp holding potential printed in Fig. 8A caption (`-51 mV`). -/
def publishedVGabaFig8 : ℝ := -51

/-! ### 4. Non-Vacuity Witness -/

theorem nonvacuous :
    0 < basicParams.tauK ∧ 0 < basicParams.tauNa ∧ 0 < basicParams.tauM ∧ 0 < basicParams.tauD ∧
      0 < basicParams.rho ∧ 0 < basicParams.gamma ∧
      ipump basicParams.rho (35 / 10) 25 = 1 / 20 ∧
      firingRate basicParams.nuMax basicParams.Vth basicParams.kNu 0 = 0 ∧
      dVDt basicParams 3 0 1 = 0 ∧
      dxDDt basicParams 1 0 = 0 ∧
      qifRheobase basicParams.qifGU basicParams.qifU1 basicParams.qifU2 = 40 := by
  refine ⟨by norm_num [basicParams], by norm_num [basicParams], by norm_num [basicParams],
    by norm_num [basicParams], by norm_num [basicParams], by norm_num [basicParams], ?_, ?_, ?_, ?_, ?_⟩
  · unfold ipump basicParams
    norm_num
  · unfold firingRate basicParams
    have hlt : 2 / (1 + Real.exp (-2 * ((0 : ℝ) - 25) / 20)) - 1 ≤ 0 := by
      have hexp : (1 : ℝ) ≤ Real.exp (-2 * ((0 : ℝ) - 25) / 20) := by
        rw [Real.one_le_exp_iff]
        norm_num
      have hpos : (0 : ℝ) < 1 + Real.exp (-2 * ((0 : ℝ) - 25) / 20) := by linarith
      rw [sub_nonpos, div_le_one hpos]
      linarith
    rw [max_eq_left hlt, mul_zero]
  · unfold dVDt uNorm nernstVK firingRate basicParams
    have hlt : 2 / (1 + Real.exp (-2 * ((0 : ℝ) - 25) / 20)) - 1 ≤ 0 := by
      have hexp : (1 : ℝ) ≤ Real.exp (-2 * ((0 : ℝ) - 25) / 20) := by
        rw [Real.one_le_exp_iff]
        norm_num
      have hpos : (0 : ℝ) < 1 + Real.exp (-2 * ((0 : ℝ) - 25) / 20) := by linarith
      rw [sub_nonpos, div_le_one hpos]
      linarith
    rw [max_eq_left hlt]
    norm_num
  · unfold dxDDt basicParams
    norm_num
  · unfold qifRheobase basicParams
    norm_num

end

end BioProblems.Epileptor2IctalDynamics
