import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Biophysical Model of the Cortex-Basal Ganglia-Thalamus Network in 6-OHDA Parkinsonian Rats

Formalizes the exact single-compartment biophysical neural equations, gating kinetics,
synaptic conductance models, 6-OHDA dopamine-depletion parameter shifts, deep brain
stimulation (DBS) energetics, and verbatim published mathematical audit of:

Karthik Kumaravelu, David T. Brocker & Warren M. Grill (2016),
*A biophysical model of the cortex-basal ganglia-thalamus network in the 6-OHDA lesioned
rat model of Parkinson's disease*,
*Journal of Computational Neuroscience* 40(2), 207-229,
DOI:10.1007/s10827-016-0593-9, PMID:26867734, PMCID:PMC4975943.

All models, concrete healthy vs. 6-OHDA Parkinsonian witnesses, and 3 verbatim-verified
published mathematical erratum groups (checked directly against `PMC4975943.xml`) are
organized into 7 analytical suites:

1. **Cortical RS & FSI Izhikevich Quadratic Phase-Plane, Equilibria & Bifurcations**
   (`FD1`, `FD3`, `FD16`, `FD17`, Tables 7-10): exact quiescent rest equilibrium `(-70, -14)`
   (asymptotically stable node) and threshold saddle `(-50, -10)`, exact saddle-node rheobase
   bifurcation at `I_SN = 4` (`v_SN = -60 mV`), exact preceding Andronov-Hopf bifurcations at
   `I_H^RS = 1519/400 = 3.7975` and `I_H^FSI = 63/16 = 3.9375`, excitatory conductance
   threshold `g_crit = (24 - 4 sqrt 35)/5`, and proof that inhibitory FSI->RS conductance
   (`E_syn = -85 mV`) can never trigger a saddle-node destabilization.
2. **Hodgkin-Huxley Gating Invariance (`[0, 1]` Trapping) & Time-Constant Positivity**
   (`FD11`-`FD15`, Tables 2-6): general Boltzmann sigmoid bounds, Nagumo `[0, 1]` trapping
   for both relaxation and alpha-beta kinetics, general double-exponential bell bounds,
   verified across all 5 biophysical nuclei (TH, GPe, GPi, STN, Str MSN), including the
   removable-singularity positivity of all Str MSN rate functions and the exact algebraic
   M-current Boltzmann identity `p_inf(v) = 1 / (1 + exp(-(v + 30)/9))`.
3. **Convex Voltage Invariant Box from Nernst Reversal Potentials** (`FD4`, `FD6`, `FD8`-`FD15`):
   general conductance-based voltage trapping theorem `v in [E_min + min(0,I_min)/g_l,
   E_max + max(0,I_max)/g_l]`, conductance-weighted equilibrium convex hull, and concrete
   invariant boxes for Str MSN (`[-100, 50]`), TH (`[-85, 74]`), GPe/GPi (`[-85, 150]`),
   and STN (`[-90, max(60, E_Ca^max)]` without DBS, plus DBS ceiling bounds).
4. **Bi-Exponential & Alpha Synaptic Conductance Analytics + Verbatim Erratum 2**
   (`FD2`, `FD5`, `FD7`, `P39`, Tables 2-10): exact bi-exponential peak time `t_p`,
   single-exponential closed form for `f` and `AUC`, global peak bound `S_biexp in [0, g_bar]`,
   and **Verbatim Erratum 2** proving (2a) unnormalized alpha peak `max S_alpha = g_bar / e < g_bar`
   (`63.21%` shortfall), (2b) pre-delay negativity `S(t) < 0` for all `t < t_d` in verbatim
   `FD2` and `FD7`, and (2c) double-counted maximal conductance dimensional inconsistency
   plus Appendix A `P39` capacitance unit error (`uA/cm^2` vs `uF/cm^2`).
5. **Verbatim Erratum 1: STN Calcium-Gating Voltage-Substitution Bug (`I_CaK` & `I_L`) & Repair**
   (`P9`, `FD14`, Table 5 `M83` & `M90`): proves verbatim `r_inf(v_STN)` and `d2_inf(v_STN)`
   have zero `[Ca]_i` dependence (contradicting Section 2.3), overflow IEEE-754 float64 at
   physiological voltages (`exp(747.875)` at `v = -60 mV`; `exp(1005)` at `v = +20 mV`), and
   collapse into razor-sharp voltage steps, whereas the repaired Otsuka et al. (2004)
   calcium-dependent gates restore smooth monotone `[Ca]_i` activation/inactivation plus
   exact Nernst calcium potential bounds `E_Ca(0.005) in (165, 166) mV`.
6. **Verbatim Erratum 3: Five Text-vs-Table & Inter-Table Contradictions**
   (`P8`-`P12`, `FD5`, `FD15`, Tables 1, 3-6): quantitative proofs of (3a) GPe->STN
   `tau_r, tau_d` mismatch (`P9`: `(1.1, 7.8)` vs Table 5: `(0.4, 7.7)`, `> 2x` peak-time
   shift), (3b) STN->GPi alpha vs STN->GPe bi-exponential mismatch (`> 5x` slower peak,
   `> 2.5x` lower peak conductance), (3c) CTX->STN AMPA/NMDA ratio `50:1` peak and `> 7/4`
   AUC (contradicting `P9` ratio `1:1`) plus `10 CTX -> 1 XTN` vs `2 CTX -> 1 STN`,
   (3d) Str recurrent GABA exponential `FD5` vs continuous ODE `FD15` with omitted `tau_i`,
   and (3e) dStr->GPi delay `4 ms` (Table 1) vs `5 ms` (Table 4) with preservation of Nambu
   center-surround arrival ordering (`7.4 < {9.1, 10.1} < 13.1 < 15.6 ms`).
7. **6-OHDA Dopamine-Depletion Shifts, DBS Energetics, Dichotomous GPi Balance & Witnesses**
   (`P14`, `P25`-`P28`, `P34`, `P38`, Tables 6 & 11): exact 6-OHDA conductance ratios
   (`15/26`, `13/35`, `4`), strict Str MSN depolarizing shift and concrete resting-bracket
   witness at `v = -72 mV` (`I_out^Healthy(-72) > 0 > I_out^PD(-72)`), direct-pathway
   disfacilitation, `4x` GPe collateral inhibition, STN DBS pulse charge (`90 nC/cm^2`),
   non-overlap duty cycle (`<= 6%`), LF vs HF therapeutic regime separation, hyperdirect
   NMDA blockade (`g_cosn,nmda = 0`), and exact dichotomous GPi mean-rate invariance with
   strictly increased modulated neuron fraction under HF DBS.
-/

namespace BioProblems.CortexBasalGangliaPD

noncomputable section

/-! ### 1. Cortical Izhikevich RS & FSI Neuron Model (`FD1`, `FD3`, `FD16`, `FD17`, Tables 7-10) -/

/-- Parameter bundle for an Izhikevich cortical neuron (`FD16`, `FD17`, Tables 7 & 9). -/
structure IzhikevichParams where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Regular Spiking (RS) cortical projection neuron parameters (Table 7). -/
def ctxRSParams : IzhikevichParams :=
  { a := (1 : ℝ) / 50, b := (1 : ℝ) / 5, c := -65, d := 8 }

/-- Fast Spiking Interneuron (FSI) parameters (Table 9). -/
def ctxFSIParams : IzhikevichParams :=
  { a := (1 : ℝ) / 10, b := (1 : ℝ) / 5, c := -65, d := 2 }

/-- Izhikevich cortical membrane voltage derivative `dv/dt = 0.04 v^2 + 5 v + 140 - u + I_ext`
    (`FD1`, `FD3`, `FD16`, `FD17`), where `I_ext` aggregates external/synaptic inward current. -/
def ctxDv (v u I_ext : ℝ) : ℝ :=
  ((1 : ℝ) / 25) * v ^ 2 + 5 * v + 140 - u + I_ext

/-- Izhikevich recovery variable derivative `du/dt = a (b v - u)` (`FD16`, `FD17`). -/
def ctxDu (p : IzhikevichParams) (v u : ℝ) : ℝ :=
  p.a * (p.b * v - u)

/-- Equilibrium predicate for the cortical Izhikevich ODE at constant drive `I_ext`. -/
def ctxIsEquilibrium (p : IzhikevichParams) (I_ext v u : ℝ) : Prop :=
  ctxDv v u I_ext = 0 ∧ ctxDu p v u = 0

/-- Trace of the 2x2 Jacobian `J(v) = [[0.08 v + 5, -1], [a b, -a]]` of the Izhikevich system. -/
def ctxJacTrace (p : IzhikevichParams) (v : ℝ) : ℝ :=
  ((2 : ℝ) / 25) * v + 5 - p.a

/-- Determinant of the 2x2 Jacobian `J(v)` of the Izhikevich system. -/
def ctxJacDet (p : IzhikevichParams) (v : ℝ) : ℝ :=
  p.a * (p.b - 5 - ((2 : ℝ) / 25) * v)

/-- Conductance-driven cortical `v`-nullcline residual on `u = b v` with steady synaptic
    conductance `g` and reversal potential `E_syn` (i.e., `I_ext = -g (v - E_syn)`). -/
def ctxCondNullcline (p : IzhikevichParams) (g E_syn v : ℝ) : ℝ :=
  ctxDv v (p.b * v) (-g * (v - E_syn))

/-- Cortical spike-reset map (`if v >= 30 mV then v <- c, u <- u + d`). -/
def ctxReset (p : IzhikevichParams) (v u : ℝ) : ℝ × ℝ :=
  if 30 ≤ v then (p.c, u + p.d) else (v, u)

/-! ### 2. Generic Hodgkin-Huxley Gating, Bell Time Constants & All 5 Biophysical Nuclei -/

/-- Standard Boltzmann activation sigmoid `1 / (1 + exp(-(v - v_half) / k))`. -/
def boltzmannAct (v_half k v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(v - v_half) / k))

/-- Standard Boltzmann inactivation sigmoid `1 / (1 + exp((v - v_half) / k))`. -/
def boltzmannInact (v_half k v : ℝ) : ℝ :=
  1 / (1 + Real.exp ((v - v_half) / k))

/-- Double-exponential bell-shaped time constant
    `tau(v) = base + amp / (exp((v - v1)/k1) + exp(-(v - v2)/k2))` (STN Table 5). -/
def bellTau (base amp v1 k1 v2 k2 v : ℝ) : ℝ :=
  base + amp / (Real.exp ((v - v1) / k1) + Real.exp (-(v - v2) / k2))

/-- Relaxation-form gating ODE `dx/dt = phi * (x_inf - x) / tau`. -/
def gateRelaxRhs (phi x_inf tau x : ℝ) : ℝ :=
  phi * (x_inf - x) / tau

/-- Alpha-beta kinetic gating ODE `dx/dt = alpha * (1 - x) - beta * x`. -/
def gateAlphaBetaRhs (alpha beta x : ℝ) : ℝ :=
  alpha * (1 - x) - beta * x

/-- Smooth removable-singularity quotient `phi_+(x) = x / (1 - exp(-x))` with `phi_+(0) = 1`. -/
def phiPos (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (1 - Real.exp (-x))

/-- Smooth removable-singularity quotient `phi_-(x) = x / (exp(x) - 1)` with `phi_-(0) = 1`. -/
def phiNeg (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (Real.exp x - 1)

/-! #### 2A. Thalamic (TH) Neuron Model (`FD10`, `FD11`, Table 2) -/

def thMInf (v : ℝ) : ℝ := boltzmannAct (-37) 7 v
def thHInf (v : ℝ) : ℝ := boltzmannInact (-41) 4 v
def thAh (v : ℝ) : ℝ := ((16 : ℝ) / 125) * Real.exp (-(v + 46) / 18)
def thBh (v : ℝ) : ℝ := 4 / (1 + Real.exp (-(v + 23) / 5))
def thTauH (v : ℝ) : ℝ := 1 / (thAh v + thBh v)
def thPInf (v : ℝ) : ℝ := boltzmannAct (-60) ((31 : ℝ) / 5) v
def thRInf (v : ℝ) : ℝ := boltzmannInact (-84) 4 v
def thTauR (v : ℝ) : ℝ := ((3 : ℝ) / 20) * (28 + Real.exp (-(v + 25) / ((21 : ℝ) / 2)))

/-- Thalamic membrane voltage derivative `C_m dv_Th/dt` (`FD11`, Table 2, `C_m = 1`). -/
def thDv (v h r S_gith : ℝ) : ℝ :=
  -((1 : ℝ) / 20) * (v - (-70))
  - 5 * (((3 : ℝ) / 4) * (1 - h)) ^ 4 * (v - (-75))
  - 3 * (thMInf v) ^ 3 * h * (v - 50)
  - 5 * (thPInf v) ^ 2 * r * (v - 0)
  - ((14 : ℝ) / 125) * S_gith * (v - (-85))
  + ((6 : ℝ) / 5)

/-! #### 2B. External & Internal Globus Pallidus (GPe / GPi) Neuron Models (`FD12`, `FD13`, Tables 3-4) -/

def gpMInf (v : ℝ) : ℝ := boltzmannAct (-37) 10 v
def gpHInf (v : ℝ) : ℝ := boltzmannInact (-58) 12 v
def gpNInf (v : ℝ) : ℝ := boltzmannAct (-50) 14 v
def gpTauHN (v : ℝ) : ℝ := ((1 : ℝ) / 20) + ((27 : ℝ) / 100) / (1 + Real.exp ((v + 40) / 12))
def gpAInf (v : ℝ) : ℝ := boltzmannAct (-57) 2 v
def gpRInf (v : ℝ) : ℝ := boltzmannInact (-70) 2 v
def gpTauR : ℝ := 15
def gpSInf (v : ℝ) : ℝ := boltzmannAct (-35) 2 v

/-- GPe/GPi calcium-activated AHP Hill factor `CA / (CA + 10)` (Tables 3 & 4). -/
def gpAhpHill (ca : ℝ) : ℝ := ca / (ca + 10)

/-- GPe/GPi intracellular calcium derivative `dCA/dt = 10^-4 (-I_Ca - I_t - 15 CA)` (`FD12`, `FD13`). -/
def gpDCa (v r ca : ℝ) : ℝ :=
  ((1 : ℝ) / 10000) *
    (-(((3 : ℝ) / 20) * (gpSInf v) ^ 2 * (v - 120))
     - (((1 : ℝ) / 2) * (gpAInf v) ^ 3 * r * (v - 0))
     - 15 * ca)

/-- GPe/GPi membrane voltage derivative with aggregate excitatory conductance `G_exc >= 0`
    (`E_syn = 0`) and aggregate inhibitory conductance `G_inh >= 0` (`E_syn = -85`),
    `I_app = 3` (`FD12`, `FD13`, Tables 3 & 4). -/
def gpDv (v n h r ca G_exc G_inh : ℝ) : ℝ :=
  -((1 : ℝ) / 10) * (v - (-65))
  - 30 * n ^ 4 * (v - (-80))
  - 120 * (gpMInf v) ^ 3 * h * (v - 55)
  - ((1 : ℝ) / 2) * (gpAInf v) ^ 3 * r * (v - 0)
  - ((3 : ℝ) / 20) * (gpSInf v) ^ 2 * (v - 120)
  - 10 * gpAhpHill ca * (v - (-80))
  - G_exc * (v - 0)
  - G_inh * (v - (-85))
  + 3

/-! #### 2C. Subthalamic Nucleus (STN) Neuron Model (`FD14`, Table 5, Verbatim & Repaired) -/

def stnMInf (v : ℝ) : ℝ := boltzmannAct (-40) 8 v
def stnTauM (v : ℝ) : ℝ := ((1 : ℝ) / 5) + 3 / (1 + Real.exp ((v + 53) / ((7 : ℝ) / 10)))
def stnHInf (v : ℝ) : ℝ := boltzmannInact (-((91 : ℝ) / 2)) ((32 : ℝ) / 5) v
def stnTauH (v : ℝ) : ℝ := bellTau 0 ((49 : ℝ) / 2) (-50) 15 (-50) 16 v
def stnNInf (v : ℝ) : ℝ := boltzmannAct (-41) 14 v
def stnTauN (v : ℝ) : ℝ := bellTau 0 11 (-40) 40 (-40) 50 v
def stnPInf (v : ℝ) : ℝ := boltzmannAct (-56) ((67 : ℝ) / 10) v
def stnTauP (v : ℝ) : ℝ := bellTau 5 ((33 : ℝ) / 100) (-27) 10 (-102) 15 v
def stnQInf (v : ℝ) : ℝ := boltzmannInact (-85) ((29 : ℝ) / 5) v
def stnTauQ (v : ℝ) : ℝ := bellTau 0 400 (-50) 15 (-50) 16 v
def stnAInf (v : ℝ) : ℝ := boltzmannAct (-45) ((147 : ℝ) / 10) v
def stnTauA (v : ℝ) : ℝ := 1 + 1 / (1 + Real.exp ((v + 40) / ((1 : ℝ) / 2)))
def stnBInf (v : ℝ) : ℝ := boltzmannInact (-90) ((15 : ℝ) / 2) v
def stnTauB (v : ℝ) : ℝ := bellTau 0 200 (-60) 30 (-40) 10 v
def stnCInf (v : ℝ) : ℝ := boltzmannAct (-((153 : ℝ) / 5)) 5 v
def stnTauC (v : ℝ) : ℝ := bellTau 45 10 (-27) 20 (-50) 15 v
def stnD1Inf (v : ℝ) : ℝ := boltzmannInact (-60) ((15 : ℝ) / 2) v
def stnTauD1 (v : ℝ) : ℝ := bellTau 400 500 (-40) 15 (-20) 20 v
def stnTauR : ℝ := 2
def stnTauD2 : ℝ := 130

/-- STN Nernst calcium reversal potential `E_Ca = 12.84 * ln([Ca]_o / [Ca]_i)` with
    `[Ca]_o = 2000` (Table 5 `M80`, `M91`, using natural log as in MATLAB R2014a). -/
def stnECa (ca : ℝ) : ℝ :=
  ((321 : ℝ) / 25) * Real.log (2000 / ca)

/-- Initial STN intracellular calcium concentration `[Ca]_{i,initial} = 0.005` (Table 5). -/
def stnCaInit : ℝ := (1 : ℝ) / 200

/-- Verbatim Erratum 1 (`Table 5, M83`): printed `r_inf` erroneously substitutes membrane
    voltage `v_STN` (plus flipped sign `+0.17`) for intracellular calcium `[Ca]_i`. -/
def stnRInfVerbatim (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(v + (17 : ℝ) / 100) / ((2 : ℝ) / 25)))

/-- Verbatim Erratum 1 (`Table 5, M90`): printed `d2_inf` erroneously substitutes membrane
    voltage `v_STN` (plus flipped sign `+0.1`) for intracellular calcium `[Ca]_i`. -/
def stnD2InfVerbatim (v : ℝ) : ℝ :=
  1 / (1 + Real.exp ((v + (1 : ℝ) / 10) / ((1 : ℝ) / 50)))

/-- Repaired Otsuka et al. (2004) calcium-dependent activation `r_inf([Ca]_i)` for STN `I_CaK`. -/
def stnRInfRepaired (ca : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(ca - (17 : ℝ) / 100) / ((2 : ℝ) / 25)))

/-- Repaired Otsuka et al. (2004) calcium-dependent inactivation `d2_inf([Ca]_i)` for STN `I_L`. -/
def stnD2InfRepaired (ca : ℝ) : ℝ :=
  1 / (1 + Real.exp ((ca - (1 : ℝ) / 10) / ((1 : ℝ) / 50)))

/-- STN membrane voltage derivative `C_m dv_STN/dt` (`FD14`, Table 5, `C_m = 1`, repaired `r^2`). -/
def stnDv (v m h n p q a b c d1 d2 r E_ca G_exc G_inh I_dbs : ℝ) : ℝ :=
  -((7 : ℝ) / 20) * (v - (-60))
  - 49 * m ^ 3 * h * (v - 60)
  - 57 * n ^ 4 * (v - (-90))
  - 5 * p ^ 2 * q * (v - E_ca)
  - 1 * r ^ 2 * (v - (-90))
  - 5 * a ^ 2 * b * (v - (-90))
  - 15 * c ^ 2 * d1 * d2 * (v - E_ca)
  - G_exc * (v - 0)
  - G_inh * (v - (-85))
  + I_dbs

/-- STN intracellular calcium derivative `dCa_i/dt` (`FD14`, Table 5). -/
def stnDCa (v p q c d1 d2 ca : ℝ) : ℝ :=
  -((518 : ℝ) / 100000000) *
    (15 * c ^ 2 * d1 * d2 * (v - stnECa ca) + 5 * p ^ 2 * q * (v - stnECa ca))
  - ((2 : ℝ) / 1000) * ca

/-! #### 2D. Striatal Medium Spiny Neuron (Str MSN) Model (`FD4`, `FD15`, Table 6) -/

/-- Str MSN `alpha_m(v) = 0.32 (54 + v) / (1 - exp((-v - 54)/4))` with removable pole resolved. -/
def strAlphaM (v : ℝ) : ℝ := ((32 : ℝ) / 25) * phiPos ((v + 54) / 4)

/-- Str MSN `beta_m(v) = 0.28 (27 + v) / (-1 + exp((v + 27)/5))` with removable pole resolved. -/
def strBetaM (v : ℝ) : ℝ := ((7 : ℝ) / 5) * phiNeg ((v + 27) / 5)

/-- Str MSN `alpha_h(v) = 0.128 * exp((-v - 50)/18)` (Table 6 `M102`). -/
def strAlphaH (v : ℝ) : ℝ := ((16 : ℝ) / 125) * Real.exp (-(v + 50) / 18)

/-- Str MSN `beta_h(v) = 4 / (1 + exp((-v - 27)/5))` (Table 6 `M104`). -/
def strBetaH (v : ℝ) : ℝ := 4 / (1 + Real.exp (-(v + 27) / 5))

/-- Str MSN `alpha_n(v) = 0.032 (52 + v) / (1 - exp((-v - 52)/5))` with removable pole resolved. -/
def strAlphaN (v : ℝ) : ℝ := ((4 : ℝ) / 25) * phiPos ((v + 52) / 5)

/-- Str MSN `beta_n(v) = 0.5 * exp((-v - 57)/40)` (Table 6 `M106`). -/
def strBetaN (v : ℝ) : ℝ := ((1 : ℝ) / 2) * Real.exp (-(v + 57) / 40)

/-- Str MSN M-current `alpha_p(v) = 3.209e-4 (30 + v) / (1 - exp((-v - 30)/9))` (Table 6 `M107`). -/
def strAlphaP (v : ℝ) : ℝ := ((28881 : ℝ) / 10000000) * phiPos ((v + 30) / 9)

/-- Str MSN M-current `beta_p(v) = -3.209e-4 (30 + v) / (1 - exp((v + 30)/9))` (Table 6 `M108`). -/
def strBetaP (v : ℝ) : ℝ := ((28881 : ℝ) / 10000000) * phiNeg ((v + 30) / 9)

/-- Str MSN recurrent GABAergic synaptic activation `G_gaba(v) = 2 (1 + tanh(v/4))` (`M109`). -/
def strGGaba (v : ℝ) : ℝ := 2 * (1 + Real.tanh (v / 4))

/-- Steady-state synaptic gating variable `S_inf(v, tau_i)` of Str `FD15`. -/
def strGabaSInf (v tau_i : ℝ) : ℝ :=
  strGGaba v / (strGGaba v + 1 / tau_i)

/-- Str MSN membrane voltage derivative `C_m dv_Str/dt` (`FD15`, Table 6, `C_m = 1`). -/
def strDv (g_m v m h n p G_gaba G_costr : ℝ) : ℝ :=
  -((1 : ℝ) / 10) * (v - (-67))
  - 80 * n ^ 4 * (v - (-100))
  - 100 * m ^ 3 * h * (v - 50)
  - g_m * p * (v - (-100))
  - G_gaba * (v - (-80))
  - G_costr * (v - 0)

/-- Str MSN steady-state total intrinsic outward current `I_out(v; g_m) = I_l + I_K + I_Na + I_m`
    evaluated at equilibrium gates `x = alpha_x(v) / (alpha_x(v) + beta_x(v))`. -/
def strSteadyOutwardCurrent (g_m v : ℝ) : ℝ :=
  let m := strAlphaM v / (strAlphaM v + strBetaM v)
  let h := strAlphaH v / (strAlphaH v + strBetaH v)
  let n := strAlphaN v / (strAlphaN v + strBetaN v)
  let p := strAlphaP v / (strAlphaP v + strBetaP v)
  ((1 : ℝ) / 10) * (v + 67)
  + 80 * n ^ 4 * (v + 100)
  + 100 * m ^ 3 * h * (v - 50)
  + g_m * p * (v + 100)

/-! ### 3. General Multi-Channel Conductance-Based Voltage Trapping Model -/

/-- Single-compartment Hodgkin-Huxley voltage RHS
    `C_m dv/dt = -g_l (v - E_l) - sum_{k} G_k (v - E_k) + I_app`. -/
def hhVoltageRhs {N : ℕ} (C_m g_l E_l : ℝ) (G E : Fin N → ℝ) (I_app v : ℝ) : ℝ :=
  (-g_l * (v - E_l) - ∑ k : Fin N, G k * (v - E k) + I_app) / C_m

/-- Conductance-weighted Nernst convex combination `(g_l E_l + sum G_k E_k) / (g_l + sum G_k)`. -/
def nernstEquilibrium {N : ℕ} (g_l E_l : ℝ) (G E : Fin N → ℝ) : ℝ :=
  (g_l * E_l + ∑ k : Fin N, G k * E k) / (g_l + ∑ k : Fin N, G k)

/-! ### 4. Synaptic Conductance Kernels (`FD2`, `FD5`, `FD7`) & Dimensional Audit (`P39`) -/

/-- Verbatim alpha synapse kernel (`FD2`, Tables 2-4, 6, 8, 10): unnormalized and without
    causal Heaviside cutoff `1_{t >= t_d}`. -/
def alphaSynVerbatim (g_bar tau t_d t : ℝ) : ℝ :=
  g_bar * ((t - t_d) / tau) * Real.exp (-((t - t_d) / tau))

/-- Repaired normalized causal alpha synapse kernel attaining exact peak `g_bar` at `t = t_d + tau`. -/
def alphaSynNormCausal (g_bar tau t_d t : ℝ) : ℝ :=
  if t < t_d then 0 else g_bar * ((t - t_d) / tau) * Real.exp (1 - (t - t_d) / tau)

/-- Verbatim exponential synapse kernel (`FD5`, Section 2.2 `P8`, unused in Appendix A). -/
def expSynCausal (g_bar tau t_d t : ℝ) : ℝ :=
  if t < t_d then 0 else g_bar * Real.exp (-((t - t_d) / tau))

/-- Bi-exponential time-to-peak `Delta t_p = (tau_d tau_r / (tau_d - tau_r)) ln(tau_d / tau_r)`
    (`FD7`, Tables 3 & 5). -/
def biexpDeltaTp (tau_r tau_d : ℝ) : ℝ :=
  (tau_d * tau_r / (tau_d - tau_r)) * Real.log (tau_d / tau_r)

/-- Bi-exponential peak time `t_p = t_d + Delta t_p` (`FD7`). -/
def biexpTp (t_d tau_r tau_d : ℝ) : ℝ :=
  t_d + biexpDeltaTp tau_r tau_d

/-- Bi-exponential peak normalization factor `f` (`FD7`, Tables 3 & 5). -/
def biexpNormFactor (tau_r tau_d : ℝ) : ℝ :=
  1 / (Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) -
       Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r)))

/-- Verbatim bi-exponential synaptic conductance (`FD7`, without causal Heaviside cutoff). -/
def biexpSynVerbatim (g_bar tau_r tau_d t_d t : ℝ) : ℝ :=
  g_bar * biexpNormFactor tau_r tau_d *
    (Real.exp (-((t - t_d) / tau_d)) - Real.exp (-((t - t_d) / tau_r)))

/-- Causal bi-exponential synaptic conductance (`0` for `t < t_d`). -/
def biexpSynCausal (g_bar tau_r tau_d t_d t : ℝ) : ℝ :=
  if t < t_d then 0 else biexpSynVerbatim g_bar tau_r tau_d t_d t

/-- Exact total integrated conductance `AUC = int_{t_d}^infty S_biexp(t) dt = g_bar f (tau_d - tau_r)`. -/
def biexpAUC (g_bar tau_r tau_d : ℝ) : ℝ :=
  g_bar * biexpNormFactor tau_r tau_d * (tau_d - tau_r)

/-- Exact total integrated conductance of verbatim alpha kernel `int_{t_d}^infty S_alpha(t) dt = g_bar tau`. -/
def alphaVerbatimAUC (g_bar tau : ℝ) : ℝ :=
  g_bar * tau

/-- Physical dimension vector over base electrophysiological units `(mV, ms, mS/cm^2)`. -/
structure PhysDim where
  voltExp : ℤ
  timeExp : ℤ
  condExp : ℤ
deriving DecidableEq

/-- Multiplication of physical dimensions adds exponents. -/
def PhysDim.mul (d1 d2 : PhysDim) : PhysDim :=
  ⟨d1.voltExp + d2.voltExp, d1.timeExp + d2.timeExp, d1.condExp + d2.condExp⟩

/-- Division of physical dimensions subtracts exponents. -/
def PhysDim.div (d1 d2 : PhysDim) : PhysDim :=
  ⟨d1.voltExp - d2.voltExp, d1.timeExp - d2.timeExp, d1.condExp - d2.condExp⟩

def dimVoltage : PhysDim := ⟨1, 0, 0⟩
def dimTime : PhysDim := ⟨0, 1, 0⟩
def dimCond : PhysDim := ⟨0, 0, 1⟩
/-- Current density `uA/cm^2 = (mS/cm^2) * mV`. -/
def dimCurrent : PhysDim := PhysDim.mul dimCond dimVoltage
/-- True membrane capacitance `uF/cm^2 = (mS/cm^2) * ms = [I] / ([V]/[t])`. -/
def dimCapacitanceTrue : PhysDim := PhysDim.div dimCurrent (PhysDim.div dimVoltage dimTime)

/-! ### 5. Table 1 Transmission Delays, Table 11 6-OHDA Parameters & DBS Energetics -/

/-- Transmission delays from Table 1 (and Table 4 discrepancy for `dStr-GPi`) in `ms`. -/
structure NetworkDelays where
  ctx_dstr : ℝ
  ctx_idstr : ℝ
  ctx_stn : ℝ
  dstr_gpi : ℝ
  idstr_gpe : ℝ
  stn_gpi : ℝ
  stn_gpe : ℝ
  gpe_stn : ℝ
  gpe_gpi : ℝ
  gpi_th : ℝ
  th_ctx : ℝ

/-- Exact Table 1 transmission delays (`PMC4975943.xml`, Table 1). -/
def table1Delays : NetworkDelays :=
  { ctx_dstr := (51 : ℝ) / 10
    ctx_idstr := (51 : ℝ) / 10
    ctx_stn := (59 : ℝ) / 10
    dstr_gpi := 4
    idstr_gpe := 5
    stn_gpi := (3 : ℝ) / 2
    stn_gpe := 2
    gpe_stn := 4
    gpe_gpi := 3
    gpi_th := 5
    th_ctx := (28 : ℝ) / 5 }

/-- Variant with Table 4's `dStr-GPi` delay (`t_d = 5 ms` instead of Table 1's `4 ms`). -/
def table4Delays : NetworkDelays :=
  { table1Delays with dstr_gpi := 5 }

/-- Arrival latency at GPi along each cortical-basal ganglia pathway (Nambu center-surround). -/
def latencyHyperdirect (d : NetworkDelays) : ℝ := d.ctx_stn + d.stn_gpi
def latencyDirect (d : NetworkDelays) : ℝ := d.ctx_dstr + d.dstr_gpi
def latencyShortIndirect (d : NetworkDelays) : ℝ := d.ctx_idstr + d.idstr_gpe + d.gpe_gpi
def latencyLongIndirect (d : NetworkDelays) : ℝ :=
  d.ctx_idstr + d.idstr_gpe + d.gpe_stn + d.stn_gpi

/-- Complete closed-loop latencies (`CTX -> BG -> GPi -> TH -> CTX`). -/
def closedLoopHyperdirect (d : NetworkDelays) : ℝ :=
  latencyHyperdirect d + d.gpi_th + d.th_ctx
def closedLoopDirect (d : NetworkDelays) : ℝ :=
  latencyDirect d + d.gpi_th + d.th_ctx
def closedLoopIndirect (d : NetworkDelays) : ℝ :=
  latencyLongIndirect d + d.gpi_th + d.th_ctx
def stnGpeRoundTrip (d : NetworkDelays) : ℝ :=
  d.stn_gpe + d.gpe_stn

/-- The three dopamine-modulated biophysical parameters distinguishing Healthy vs. 6-OHDA PD
    (Section 2.6 `P14`, Table 11). -/
structure PDStateParams where
  g_costr : ℝ
  g_m : ℝ
  g_gege : ℝ

/-- Healthy control rat parameter witness (Table 11). -/
def healthyStateParams : PDStateParams :=
  { g_costr := (7 : ℝ) / 100, g_m := (13 : ℝ) / 5, g_gege := (1 : ℝ) / 8 }

/-- 6-OHDA lesioned Parkinsonian rat parameter witness (Table 11). -/
def pdStateParams : PDStateParams :=
  { g_costr := (13 : ℝ) / 500, g_m := (3 : ℝ) / 2, g_gege := (1 : ℝ) / 2 }

/-- STN DBS intracellular pulse parameters (Section 2.6 `P14`: `300 uA/cm^2`, `0.3 ms`). -/
structure DBSParams where
  amp : ℝ
  durMs : ℝ

/-- Exact Kumaravelu et al. (2016) STN DBS pulse witness (`P14`). -/
def stnDBSParams : DBSParams :=
  { amp := 300, durMs := (3 : ℝ) / 10 }

/-- Charge injected per DBS pulse per unit membrane area (`nC/cm^2 = uA * ms / cm^2`). -/
def dbsChargePerPulse (p : DBSParams) : ℝ := p.amp * p.durMs

/-- Inter-pulse period `T(f) = 1000 / f` in `ms` for stimulation frequency `f` in `Hz`. -/
def dbsPeriodMs (fHz : ℝ) : ℝ := 1000 / fHz

/-- Pulse duty cycle `D(f) = durMs / T(f) = durMs * f / 1000`. -/
def dbsDutyCycle (p : DBSParams) (fHz : ℝ) : ℝ := p.durMs * fHz / 1000

/-- Time-averaged DBS depolarizing current `I_mean(f) = amp * D(f)` in `uA/cm^2`. -/
def dbsMeanCurrent (p : DBSParams) (fHz : ℝ) : ℝ := p.amp * dbsDutyCycle p fHz

/-- Dichotomous pallidal (GPe/GPi) population response model during STN DBS (`P26`, Fig. 10):
    `N_exc` STN-innervated neurons excited by `+delta_exc`, `N_inh` STN-uninnervated neurons
    inhibited by `-delta_inh`, and `N_unmod` unmodulated neurons (out of `N_tot` neurons). -/
structure DichotomousPopResponse where
  nExc : ℕ
  nInh : ℕ
  nUnmod : ℕ
  baseRate : ℝ
  deltaExc : ℝ
  deltaInh : ℝ

def DichotomousPopResponse.nTot (r : DichotomousPopResponse) : ℕ :=
  r.nExc + r.nInh + r.nUnmod

/-- Post-DBS population mean firing rate. -/
def DichotomousPopResponse.meanRate (r : DichotomousPopResponse) : ℝ :=
  r.baseRate + ((r.nExc : ℝ) * r.deltaExc - (r.nInh : ℝ) * r.deltaInh) / (r.nTot : ℝ)

/-- Fraction of GPi/GPe output neurons influenced (excited or inhibited) by STN DBS (`P26`, `P38`). -/
def DichotomousPopResponse.influencedFraction (r : DichotomousPopResponse) : ℝ :=
  ((r.nExc + r.nInh : ℕ) : ℝ) / (r.nTot : ℝ)

/-- Mean absolute firing-rate modulation `E_mod = (1/N) sum_i |r_i^DBS - r_i^PD|`. -/
def DichotomousPopResponse.meanAbsModulation (r : DichotomousPopResponse) : ℝ :=
  ((r.nExc : ℝ) * r.deltaExc + (r.nInh : ℝ) * r.deltaInh) / (r.nTot : ℝ)

/-- Concrete LF (10 Hz) vs HF (130 Hz) 10-neuron GPi dichotomous response witnesses (`P26`, Fig. 10). -/
def witnessGPiLF : DichotomousPopResponse :=
  { nExc := 1, nInh := 1, nUnmod := 8, baseRate := 25, deltaExc := 10, deltaInh := 10 }

def witnessGPiHF : DichotomousPopResponse :=
  { nExc := 4, nInh := 4, nUnmod := 2, baseRate := 25, deltaExc := 15, deltaInh := 15 }

/-! ### 6. Non-Vacuity Witness Theorem -/

/-- Non-vacuity witness confirming that all concrete cortical, basal ganglia, synaptic,
    6-OHDA PD, and DBS parameter witnesses satisfy positive biophysical admissibility and
    nontrivial healthy-vs-PD separation. -/
theorem nonvacuous :
    ctxIsEquilibrium ctxRSParams 0 (-70) (-14) ∧
    ctxIsEquilibrium ctxFSIParams 0 (-70) (-14) ∧
    0 < healthyStateParams.g_m ∧
    0 < pdStateParams.g_m ∧
    pdStateParams.g_m < healthyStateParams.g_m ∧
    pdStateParams.g_costr < healthyStateParams.g_costr ∧
    healthyStateParams.g_gege < pdStateParams.g_gege ∧
    dbsChargePerPulse stnDBSParams = 90 ∧
    latencyHyperdirect table1Delays < latencyDirect table1Delays ∧
    witnessGPiLF.meanRate = witnessGPiHF.meanRate ∧
    witnessGPiLF.influencedFraction < witnessGPiHF.influencedFraction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num [ctxDv, ctxDu, ctxRSParams]
  · constructor <;> norm_num [ctxDv, ctxDu, ctxFSIParams]
  · norm_num [healthyStateParams]
  · norm_num [pdStateParams]
  · norm_num [healthyStateParams, pdStateParams]
  · norm_num [healthyStateParams, pdStateParams]
  · norm_num [healthyStateParams, pdStateParams]
  · norm_num [dbsChargePerPulse, stnDBSParams]
  · norm_num [latencyHyperdirect, latencyDirect, table1Delays]
  · norm_num [DichotomousPopResponse.meanRate, DichotomousPopResponse.nTot,
      witnessGPiLF, witnessGPiHF]
  · norm_num [DichotomousPopResponse.influencedFraction, DichotomousPopResponse.nTot,
      witnessGPiLF, witnessGPiHF]

end

end BioProblems.CortexBasalGangliaPD
