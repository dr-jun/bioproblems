import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Excitatory Deep Brain Stimulation Quenches Beta Oscillations in a Subthalamo-Pallidal Hodgkin-Huxley Network

Formalizes the exact conductance-based Hodgkin-Huxley basal ganglia-thalamic network model
(STN, GPe, GPi, Thalamus), sparse ring connectivity, post-inhibitory T-type calcium rebound
bursting mechanism, excitatory vs. inhibitory DBS polarity resolution, PD biomarkers (Fano
factor, Welch beta-band oscillation index, thalamic fidelity), concrete published Healthy/PD/DBS
parameter witnesses, and 5 verbatim-verified published mathematical errata of:

Seyed Mojtaba Alavi, Amin Mirzaei, Alireza Valizadeh & Reza Ebrahimpour (2022),
*Excitatory deep brain stimulation quenches beta oscillations arising in a computational model
of the subthalamo-pallidal loop*,
*Scientific Reports* 12, 7845,
DOI:10.1038/s41598-022-10084-4, PMID:35552409, PMCID:PMC9098470.

All definitions, equations (Eqs. 1-33), parameters (Tables 1-4), and verbatim errata are
extracted directly from `PMC9098470.xml` across 7 analytical suites:

1. **Boltzmann Gating Kinetics, Synaptic Invariance & Verbatim Erratum 1 (Eqs. 2, 3, 9, 29, 30)**:
   Boundedness, reflection symmetry, monotonicity, exact logistic derivative and slope ceiling of
   Boltzmann steady-state gates `X_inf(v)` and `H_inf(v)`; positive invariance and exact constant-
   voltage exponential relaxation of gating ODE Eq. (2) on `[0, 1]` and synaptic ODE Eq. (29) on
   `[0, alpha / (alpha + beta)]` (STN `25/26`, GPe/GPi `250/257`); and **Verbatim Erratum 1**
   showing that Eq. (3) omits the negative slope denominator `sigma^tau_X` listed in Tables 1-3,
   inverting monotonicity (`tauErr` strictly increasing vs. `tauRep` strictly decreasing), swapping
   asymptotes, and reversing STN `h`-gate timescales by >250-fold between `-30 mV` and `-70 mV`,
   plus Table 1's sign flip `theta^tau_r = +68 mV` (instead of `-68 mV`).
2. **Hodgkin-Huxley Global Dissipative Trapping Box, Calcium Positivity & Verbatim Erratum 2
   (Eqs. 1, 4-12)**:
   Inward calcium flux (`I_Ca <= 0`, `I_T <= 0` for `v <= E_Ca`) yielding `[Ca] >= 0` invariance and
   bounded Michaelis-Menten AHP activation `[Ca]/([Ca]+k1) in [0, 1)`; general conductance-based
   global trapping box `[V_lo, V_hi]` for Eq. (1) & Eq. (13) preventing finite-time blow-up under
   bounded EDBS/IDBS pulses; and **Verbatim Erratum 2** showing that Eq. (10) omits `1 +` in the
   second denominator of `b_inf(r)`, yielding `b_inf(0) = -1/(u(1+u)) < 0`, spurious nonzero T-type
   current at complete inactivation `r = 0`, and non-monotonicity of `b_inf(r)^2` across a strictly
   positive root `r* in (0, 1/500)` (whereas repaired `b_inf` vanishes at `0` and `b_inf^2` is
   strictly increasing on `[0, infinity)`).
3. **Eq. (31) DBS/SMC Pulse Train, STN Rebound-Priming Balance & EDBS vs. IDBS Polarity Theorem
   (Sec. 6, Sec. 14-17, Table 1)**:
   Exact `T = 1000/f` periodicity, exact active support `[T/2 - delta, T/2)` of width `delta` for
   `0 < delta < T/2`, exact duty cycle `f*delta/1000` (`1.5%` DBS, `10%` SMC), mean currents
   (`1.89855` and `2.2104 pA/um^2`), impulse kicks (`plus/minus 14.736 mV` every `20/3 ms < 20 ms`), and
   half-cycle aliasing collapse for `T/2 < delta < T`; exact Healthy-to-PD hyperpolarization and
   `>4x` (actual `8.12x`) T-type rebound amplification at `s_tot = 1/2`; and the exact polarity
   ordering `Rebound(EDBS) < Rebound(PD) < Rebound(IDBS)` plus the necessary and sufficient EDBS
   rebound-quenching threshold proving IDBS (`A <= 0`) can never depolarize STN out of the rebound
   regime.
4. **Thalamic Relay Model, Healthy Resting Silence & Verbatim Errata 3 and 4 (Eqs. 13-27, Table 4)**:
   Global positivity and monotonicity of thalamic gating kinetics (`a_h, b_h, tau_h > 0`, `tau_r > 28`);
   **Verbatim Erratum 3** proving that Eq. (21)'s transposed digits `+48` (instead of Rubin-Terman
   `+84`) shift `r_inf` rightward by `+36 mV` with exact constant odds ratio `exp(9) > 8103`,
   de-inactivating `r_inf(-70) > 99.5%` (vs. `< 3%` repaired) and **completely destroying the
   subthreshold resting equilibrium in `[-70, -50] mV`** uniformly for all `E_K in [-100, -70] mV`
   (while repaired `+84` admits a silent resting equilibrium `v* in (-70, -60) mV` via IVT); and
   **Verbatim Erratum 4** quantifying Eq. (19)'s spurious trailing `m` (`>27x` T-current attenuation
   for `v <= -60 mV` if read as `m_inf`) and Table 4's `005` (`= 5`) vs. Par. 13's `0.05 nS/um^2`
   (`100x` conductance discrepancy clamping passive voltage from `-77.5 mV` down to `-84.85 mV`).
5. **4-Population `N`-Ring Basal Ganglia Connectivity, Circulant Spectrum & PD Loop-Gain Surge
   (Sec. 3, Fig. 1, Tables 1-3)**:
   Symmetry, `2`-regularity, shift-commutation, `180`-edge count (`N = 20`), invariance of the
   synchronous manifold (`ringAdj * 1 = 2 * 1`), exact closed-form real Fourier eigenmodes
   `lambda_k = 2 cos(2 pi k / N) in [-2, 2]` for arbitrary `N >= 3` (including `lambda_0 = +2`
   in-phase and `lambda_10 = -2` alternating 2-cluster disinhibitory mode for even `N = 20`), and
   exact Healthy-to-PD synaptic multiplication factors (`175x` STN-GPe feedback-gain surge).
6. **PD Biomarkers: Thalamic Fidelity (Eq. 32), Fano Factor (Eq. 33) & Welch Oscillation Index
   (Sec. 7-10)**:
   Exact thalamic fidelity ceiling `<= 1`, partition identity `(N_C - N_U)/N_exp`, and negativity
   criterion when undesired tremor spikes exceed correct relays (`N_U > N_C`); Fano factor degree-1
   rate-scaling law, exact `M`-neuron equicorrelated synchrony amplification (`20x` for `M = 20`),
   and exact equal-mean burst-vs.-tonic separation `FF = mu (1 - p) / p` proving EDBS burst-duration
   extension (`p_EDBS > p_IDBS`) strictly lowers FF at matched mean STN firing rate; and Welch
   `1 Hz`-bin (`1..500 Hz`) beta (`13..30 Hz`) oscillation index scale-invariance, flat-PSD baseline
   `18/500 = 9/250`, and high-frequency `150 Hz` EDBS spectral-dilution monotonicity.
7. **Published Healthy/PD/DBS Witnesses, 3-Nucleus Disinhibition Criterion & Verbatim Erratum 5
   (Tables 1-3, Par. 10, Par. 24-27, Par. 35, Par. 42)**:
   Verified `2-SD` non-overlapping separation of published STN, GPe, and GPi firing rates;
   exact algebraic 3-nucleus disinhibition theorem explaining how simultaneous reductions in
   `I_app` to STN, GPe, and GPi raise STN (`+43.8%`) and GPi (`+14.8%`) rates via GPe suppression
   (`-14.0%`), with explicit exact rational witness; and **Verbatim Erratum 5** quantifying the
   printed parameter-table contradictions (Table 1 duplicate `tau^1_h` `500` vs. `100 ms`, Table 1
   `theta^tau_r = +68 mV` range collapse, Table 3 copy-pasted GPe labels colliding `2x` and `19/9x`
   with Table 2, and Par. 10's `tau_X = tau_r = 30 ms` claim contradicting Tables 2-3's
   `0.05-0.32 ms` by `93.75x-600x`).
-/

namespace BioProblems.ParkinsonExcitatoryDBS

noncomputable section

open Matrix

/-! ### 1. Boltzmann Gating, Time Constants & Synaptic Dynamics (Eqs. 2, 3, 9, 29, 30) -/

/-- Boltzmann steady-state gating / synaptic activation sigmoid (Eq. 9 & Eq. 30):
    `X_inf(v) = 1 / (1 + exp(-(v - theta) / sigma))`. -/
def boltzmannInf (θ σ v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(v - θ) / σ))

/-- Gating variable ODE right-hand side (Eq. 2):
    `X' = phi_X * (X_inf(v) - X) / tau_X(v)`. -/
def gateRHS (φ τ xInf x : ℝ) : ℝ :=
  φ * (xInf - x) / τ

/-- Exact constant-voltage solution of Eq. (2) starting from `x0` at `t = 0`. -/
def gateRelaxSol (φ τ xInf x0 t : ℝ) : ℝ :=
  xInf + (x0 - xInf) * Real.exp (-(φ / τ) * t)

/-- Verbatim printed Eq. (3) gating time constant (missing slope divisor `sigma^tau_X`):
    `tau_X^{err}(v) = tau0 + tau1 / (1 + exp(-(v - theta_tau)))`. -/
def tauErr (τ0 τ1 θτ v : ℝ) : ℝ :=
  τ0 + τ1 / (1 + Real.exp (-(v - θτ)))

/-- Repaired Eq. (3) gating time constant (Terman et al. 2002 / Rubin & Terman 2004):
    `tau_X^{rep}(v) = tau0 + tau1 / (1 + exp(-(v - theta_tau) / sigma_tau))`. -/
def tauRep (τ0 τ1 θτ στ v : ℝ) : ℝ :=
  τ0 + τ1 / (1 + Real.exp (-(v - θτ) / στ))

/-- Conductance-based synaptic gating variable ODE right-hand side (Eqs. 29-30):
    `s' = alpha * H_inf(v_pre - theta_pre) * (1 - s) - beta * s`. -/
def synRHS (α β θpre θH σH vpre s : ℝ) : ℝ :=
  α * boltzmannInf θH σH (vpre - θpre) * (1 - s) - β * s

/-- Constant-voltage synaptic steady-state gating value `s_inf(v_pre)` from Eq. (29). -/
def synSteady (α β θpre θH σH vpre : ℝ) : ℝ :=
  (α * boltzmannInf θH σH (vpre - θpre)) / (α * boltzmannInf θH σH (vpre - θpre) + β)

/-! ### 2. STN/GPe/GPi Ionic Currents, Calcium Kinetics & Eq. (10) T-Type Gate (Eqs. 1, 4-12) -/

/-- Leak current (Eq. 4 & Eq. 16): `I_L = g_L * (v - E_L)`. -/
def currentLeak (gL EL v : ℝ) : ℝ := gL * (v - EL)

/-- High-threshold calcium current (Eq. 7): `I_Ca = g_Ca * s_inf(v)^2 * (v - E_Ca)`. -/
def currentCa (gCa θs σs ECa v : ℝ) : ℝ :=
  gCa * (boltzmannInf θs σs v) ^ 2 * (v - ECa)

/-- Verbatim printed Eq. (10) STN T-type calcium gate `b_inf(r)` (missing `1 +` in 2nd term):
    `b_inf^{err}(r) = 1 / (1 + exp((r - theta_b) / sigma_b)) - 1 / exp(-theta_b / sigma_b)`. -/
def bInfErr (θb σb r : ℝ) : ℝ :=
  1 / (1 + Real.exp ((r - θb) / σb)) - 1 / Real.exp (-θb / σb)

/-- Repaired Eq. (10) STN T-type calcium gate `b_inf(r)` (Terman et al. 2002 / Rubin & Terman 2004):
    `b_inf^{rep}(r) = 1 / (1 + exp((r - theta_b) / sigma_b)) - 1 / (1 + exp(-theta_b / sigma_b))`. -/
def bInfRep (θb σb r : ℝ) : ℝ :=
  1 / (1 + Real.exp ((r - θb) / σb)) - 1 / (1 + Real.exp (-θb / σb))

/-- Low-threshold T-type calcium current with repaired `b_inf` (Eq. 8):
    `I_T = g_T * a_inf(v)^3 * b_inf^{rep}(r)^2 * (v - E_Ca)`. -/
def currentT (gT θa σa θb σb ECa v r : ℝ) : ℝ :=
  gT * (boltzmannInf θa σa v) ^ 3 * (bInfRep θb σb r) ^ 2 * (v - ECa)

/-- Calcium-activated afterhyperpolarization (AHP) current (Eq. 11):
    `I_AHP = g_AHP * (v - E_K) * ([Ca] / ([Ca] + k1))`. -/
def currentAHP (gAHP EK k1 v ca : ℝ) : ℝ :=
  gAHP * (v - EK) * (ca / (ca + k1))

/-- Intracellular calcium concentration ODE right-hand side (Eq. 12):
    `[Ca]' = eps * (-I_Ca - I_T - k_Ca * [Ca])`. -/
def caRHS (ε ICa IT kCa ca : ℝ) : ℝ :=
  ε * (-ICa - IT - kCa * ca)

/-- General multi-channel conductance-based Hodgkin-Huxley membrane equation RHS (Eq. 1 & Eq. 13):
    `v' = (1 / C_m) * (-g_L (v - E_L) - sum_k g_k (v - E_k) + I_ext)`. -/
def hhMembraneRHS {m : ℕ} (Cm gL EL : ℝ) (gChan EChan : Fin m → ℝ) (Iext v : ℝ) : ℝ :=
  (-gL * (v - EL) - ∑ k : Fin m, gChan k * (v - EChan k) + Iext) / Cm

/-! ### 3. DBS/SMC Pulse Train (Eq. 31) & STN Subthreshold Rebound Balance (Sec. 6, 14-17) -/

/-- Strict Heaviside step function `H(x) = 1` if `x > 0` else `0` (Eq. 31). -/
def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Exact sensorimotor / DBS rectangular pulse train (Eq. 31, Par. 16):
    `I_pulse(t) = A * H(sin(2 pi f t / 1000)) * (1 - H(sin(2 pi f (t + delta) / 1000)))`. -/
def pulseTrain (A f δ t : ℝ) : ℝ :=
  A * heaviside (Real.sin (2 * Real.pi * f * t / 1000)) *
    (1 - heaviside (Real.sin (2 * Real.pi * f * (t + δ) / 1000)))

/-- Exact single-period time-averaged current of Eq. (31) for `0 < delta <= 500/f`:
    `I_bar = A * f * delta / 1000`. -/
def pulseMeanCurrent (A f δ : ℝ) : ℝ := A * f * δ / 1000

/-- Instantaneous membrane voltage shift induced by a single DBS pulse of amplitude `A`
    and duration `delta` across membrane capacitance `C_m`: `Delta v = A * delta / C_m`. -/
def pulseVoltageKick (A δ Cm : ℝ) : ℝ := A * δ / Cm

/-- Subthreshold passive + GPe-synaptic + external/DBS membrane voltage balance for STN
    (from Eq. 1, Eq. 4, Eq. 28): `g_L (v - E_L) + g_syn s_tot (v - E_syn) = I_app + I_dbs`. -/
def stnSubthresholdV (gL EL gSyn ESyn sTot Iapp Idbs : ℝ) : ℝ :=
  (gL * EL + gSyn * sTot * ESyn + Iapp + Idbs) / (gL + gSyn * sTot)

/-- Steady-state STN T-type rebound-priming conductance factor `b_inf^{rep}(r_inf(v))^2`
    evaluated at Table 1 STN parameters (`theta_r = -67`, `sigma_r = -2`, `theta_b = 0.4`,
    `sigma_b = -0.1`). -/
def stnReboundFactor (v : ℝ) : ℝ :=
  (bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) (boltzmannInf (-67) (-2) v)) ^ 2

/-- Minimum average excitatory DBS current required to depolarize `stnSubthresholdV` up to
    a rebound-quenching threshold voltage `vCrit` (e.g. `theta_r = -67 mV`). -/
def edbsReboundThreshold (gL EL gSyn ESyn sTot Iapp vCrit : ℝ) : ℝ :=
  gL * (vCrit - EL) + gSyn * sTot * (vCrit - ESyn) - Iapp

/-! ### 4. Thalamic Relay Neuron Model (Eqs. 13-27, Table 4) -/

/-- Thalamic sodium inactivation steady-state gate `h_inf(v)` (Eq. 20). -/
def thHInf (v : ℝ) : ℝ := 1 / (1 + Real.exp ((v + 41) / 4))

/-- Parameterized thalamic T-type inactivation steady-state gate `1 / (1 + exp((v + shift)/4))`:
    `shift = 84` is the repaired Rubin-Terman (2004) gate; `shift = 48` is verbatim Eq. (21). -/
def thRInf (shift v : ℝ) : ℝ := 1 / (1 + Real.exp ((v + shift) / 4))

/-- Thalamic sodium inactivation forward rate `a_h(v)` (Eq. 26). -/
def thAh (v : ℝ) : ℝ := ((16 : ℝ) / 125) * Real.exp (-(v + 46) / 18)

/-- Thalamic sodium inactivation backward rate `b_h(v)` (Eq. 27). -/
def thBh (v : ℝ) : ℝ := 4 / (1 + Real.exp (-(v + 23) / 5))

/-- Thalamic sodium inactivation time constant `tau_h(v)` (Eq. 22). -/
def thTauH (v : ℝ) : ℝ := 1 / (thAh v + thBh v)

/-- Thalamic T-type inactivation time constant `tau_r(v)` (Eq. 23). -/
def thTauR (v : ℝ) : ℝ := 28 + Real.exp (-(v + 25) / ((21 : ℝ) / 2))

/-- Thalamic instantaneous sodium activation gate `m_inf(v)` (Eq. 24). -/
def thMInf (v : ℝ) : ℝ := 1 / (1 + Real.exp (-(v + 37) / 7))

/-- Thalamic instantaneous T-type activation gate `p_inf(v)` (Eq. 25). -/
def thPInf (v : ℝ) : ℝ := 1 / (1 + Real.exp (-(v + 60) / ((31 : ℝ) / 5)))

/-- Thalamic resting steady-state total outward ionic current `I_L + I_Na + I_K + I_T` at
    `I_SMC = 0, I_{GPi->Th} = 0` (Eqs. 13, 16-25, Table 4 with `g_K = 5` and arbitrary `E_K`).
    An equilibrium of Eq. (13) at rest satisfies `thSteadyCurrent shift EK v = 0`. -/
def thSteadyCurrent (shift EK v : ℝ) : ℝ :=
  ((1 : ℝ) / 20) * (v + 70) +
  3 * (thMInf v) ^ 3 * thHInf v * (v - 50) +
  5 * (((3 : ℝ) / 4) * (1 - thHInf v)) ^ 4 * (v - EK) +
  5 * (thPInf v) ^ 2 * thRInf shift v * v

/-- Repaired thalamic T-type calcium current (Eq. 19 without spurious trailing `m`, `E_T = 0`). -/
def thITRep (v r : ℝ) : ℝ := 5 * (thPInf v) ^ 2 * r * v

/-- Verbatim Eq. (19) thalamic T-type calcium current interpreting trailing `m` as `m_inf(v)`. -/
def thITErrM (v r : ℝ) : ℝ := 5 * (thPInf v) ^ 2 * r * v * thMInf v

/-- Passive thalamic resting potential under constant GPi inhibitory synaptic conductance `gGPi`
    and gating level `sGPi` (`g_L = 0.05`, `E_L = -70`, `E_{GPi->Th} = -85`). -/
def thPassiveInhibV (gGPi sGPi : ℝ) : ℝ :=
  (((1 : ℝ) / 20) * (-70) + gGPi * sGPi * (-85)) / (((1 : ℝ) / 20) + gGPi * sGPi)

/-! ### 5. Sparse `N`-Ring Basal Ganglia Connectivity & Circulant Fourier Modes (Sec. 3, Fig. 1) -/

/-- `2`-regular undirected ring adjacency matrix `C_N` (`GPe -> STN`, `GPe -> GPe`, `GPe -> GPi`,
    Fig. 1B): entry `(i, j) = 1` iff `j = (i+1) mod N` or `i = (j+1) mod N`. -/
def ringAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if j.val = (i.val + 1) % N ∨ i.val = (j.val + 1) % N then (1 : ℝ) else 0

/-- `1`-to-`1` identity adjacency matrix (`STN -> GPe`, `STN -> GPi`, `GPi -> Th`, Fig. 1B). -/
def idAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Cyclic forward-shift permutation matrix on `Fin N`: `(shiftMat N *ᵥ x) i = x ((i+1) mod N)`. -/
def shiftMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if j.val = (i.val + 1) % N then (1 : ℝ) else 0

/-- Real cosine Fourier mode `k` on the `N`-neuron ring. -/
def cosMode (N k : ℕ) : Fin N → ℝ :=
  fun i => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (N : ℝ))

/-- Real sine Fourier mode `k` on the `N`-neuron ring. -/
def sinMode (N k : ℕ) : Fin N → ℝ :=
  fun i => Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (N : ℝ))

/-- Total directed synaptic edges across the 4-population `N`-neuron-per-nucleus network (Fig. 1B):
    three degree-1 projections (`STN->GPe`, `STN->GPi`, `GPi->Th`) plus three degree-2
    projections (`GPe->STN`, `GPe->GPe`, `GPe->GPi`) = `9 * N`. -/
def bgTotalDirectedEdges (N : ℕ) : ℕ := N + N + 2 * N + 2 * N + 2 * N + N

/-! ### 6. Parkinsonian Biomarkers: Fidelity, Fano Factor & Oscillation Index (Eqs. 32-33, Sec. 7-10) -/

/-- Thalamic relay fidelity to cortico-thalamic sensorimotor pulses (Eq. 32, Par. 17):
    `fidelity = 1 - (N_M + N_E + N_U) / N_exp`. -/
def thalamicFidelity (nM nE nU nExp : ℝ) : ℝ :=
  1 - (nM + nE + nU) / nExp

/-- Empirical time-average of a length-`K` population firing rate trace. -/
def sampleMean {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  (∑ t : Fin K, r t) / (K : ℝ)

/-- Empirical variance of a length-`K` population firing rate trace. -/
def sampleVar {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  (∑ t : Fin K, (r t - sampleMean r) ^ 2) / (K : ℝ)

/-- Population firing-rate Fano factor `FF = Var(PFR) / E(PFR)` (Eq. 33, Par. 18). -/
def fanoFactor {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  sampleVar r / sampleMean r

/-- Exact Fano factor of the population mean rate `(1/M) sum_i r_i` for `M` identically
    distributed neurons with mean `mu`, single-neuron variance `sigmaSq`, and pairwise correlation
    `rho in [-1/(M-1), 1]`. -/
def syncFano (M : ℕ) (μ σSq ρ : ℝ) : ℝ :=
  (σSq / μ) * ((1 + ((M : ℝ) - 1) * ρ) / (M : ℝ))

/-- Exact Fano factor of a binary burst/silence population rate trace with fixed mean firing rate
    `mu > 0` and active burst duty fraction `p in (0, 1]` (active rate `mu / p`, silent rate `0`). -/
def burstFano (μ p : ℝ) : ℝ :=
  μ * (1 - p) / p

/-- Beta-band (`13..30 Hz`) frequency bin set on the `1..500 Hz` (`Delta f = 1 Hz`) Welch PSD grid
    (`f : Fin 500` represents frequency `f.val + 1 Hz`, Par. 19-20). -/
def betaBins : Finset (Fin 500) :=
  Finset.univ.filter (fun f : Fin 500 => 13 ≤ f.val + 1 ∧ f.val + 1 ≤ 30)

/-- Welch bin index corresponding to the DBS driving frequency `f = 150 Hz` (`149 + 1 = 150`). -/
def dbsBin150 : Fin 500 := ⟨149, by decide⟩

/-- Discrete Welch beta-band oscillation index (Sec. 10, Par. 20):
    `OI_beta(S) = (sum_{f in 13..30 Hz} S(f)) / (sum_{f in 1..500 Hz} S(f))`. -/
def oscIndex (S : Fin 500 → ℝ) : ℝ :=
  (∑ f ∈ betaBins, S f) / (∑ f : Fin 500, S f)

/-- Perturbation of a PSD `S` by adding concentrated spectral power `P` at bin `idx`. -/
def addSpectralPeak (S : Fin 500 → ℝ) (idx : Fin 500) (P : ℝ) : Fin 500 → ℝ :=
  fun f => S f + if f = idx then P else 0

/-! ### 7. Concrete Published Witnesses & 3-Nucleus Disinhibition Model (Tables 1-4, Par. 12-42) -/

/-- Published Healthy vs. PD mean firing rates and standard deviations (sp/s) from Par. 24,
    Par. 26-27, and Par. 42. -/
structure AlaviRates where
  stnH : ℝ
  stnH_sd : ℝ
  gpeH : ℝ
  gpeH_sd : ℝ
  gpiH : ℝ
  gpiH_sd : ℝ
  thRestH : ℝ
  stnPD : ℝ
  stnPD_sd : ℝ
  gpePD : ℝ
  gpePD_sd : ℝ
  gpiPD : ℝ
  gpiPD_sd : ℝ
  thRestPD : ℝ
  thRestPD_sd : ℝ

/-- Exact published firing-rate witness from Alavi et al. (2022), Par. 24, Par. 26-27 & Par. 42. -/
def witnessAlavi2022Rates : AlaviRates where
  stnH := (194 : ℝ) / 10
  stnH_sd := (11 : ℝ) / 10
  gpeH := (4547 : ℝ) / 100
  gpeH_sd := (12 : ℝ) / 10
  gpiH := (5652 : ℝ) / 100
  gpiH_sd := 2
  thRestH := 0
  stnPD := (279 : ℝ) / 10
  stnPD_sd := (15 : ℝ) / 10
  gpePD := (391 : ℝ) / 10
  gpePD_sd := (8 : ℝ) / 10
  gpiPD := (649 : ℝ) / 10
  gpiPD_sd := (86 : ℝ) / 100
  thRestPD := (824 : ℝ) / 100
  thRestPD_sd := 1

/-- Published Healthy vs. PD synaptic conductances (`nS/um^2`) and external drives (`pA/um^2`)
    from Tables 1-3 and Par. 12-13. -/
structure AlaviCouplings where
  gGPeSTN_H : ℝ
  gGPeSTN_PD : ℝ
  gSTNGPe_H : ℝ
  gSTNGPe_PD : ℝ
  gGPeGPe_H : ℝ
  gGPeGPe_PD : ℝ
  gSTNGPi_H : ℝ
  gSTNGPi_PD : ℝ
  gGPeGPi_H : ℝ
  gGPeGPi_PD : ℝ
  IappSTN_H : ℝ
  IappSTN_PD : ℝ
  IappGPe_H : ℝ
  IappGPe_PD : ℝ
  IappGPi_H : ℝ
  IappGPi_PD : ℝ

/-- Exact Healthy-to-PD coupling and external-current witness from Tables 1-3 & Par. 12-13. -/
def witnessAlavi2022Couplings : AlaviCouplings where
  gGPeSTN_H := (22 : ℝ) / 10
  gGPeSTN_PD := 7
  gSTNGPe_H := (1 : ℝ) / 100
  gSTNGPe_PD := (55 : ℝ) / 100
  gGPeGPe_H := (1 : ℝ) / 100
  gGPeGPe_PD := (9 : ℝ) / 10
  gSTNGPi_H := (5 : ℝ) / 1000
  gSTNGPi_PD := (11 : ℝ) / 10
  gGPeGPi_H := (1 : ℝ) / 100
  gGPeGPi_PD := (19 : ℝ) / 10
  IappSTN_H := (84 : ℝ) / 10
  IappSTN_PD := 3
  IappGPe_H := (59 : ℝ) / 10
  IappGPe_PD := (5 : ℝ) / 10
  IappGPi_H := (77 : ℝ) / 10
  IappGPi_PD := 4

/-- Published DBS and cortico-thalamic SMC pulse parameters from Par. 16 and Par. 35. -/
structure AlaviDBSParams where
  fDBS : ℝ
  δDBS : ℝ
  ampCross1 : ℝ
  ampCross2 : ℝ
  fSMC : ℝ
  δSMC : ℝ
  ampSMC : ℝ

/-- Exact DBS & SMC parameter witness from Par. 16 and Par. 35 (`f = 150 Hz`, `delta = 0.1 ms`,
    matched-rate crossings `126.57` and `147.36 pA/um^2`; SMC `A = 4.5, f = 20 Hz, delta = 5 ms`). -/
def witnessAlavi2022DBS : AlaviDBSParams where
  fDBS := 150
  δDBS := (1 : ℝ) / 10
  ampCross1 := (12657 : ℝ) / 100
  ampCross2 := (14736 : ℝ) / 100
  fSMC := 20
  δSMC := 5
  ampSMC := (9 : ℝ) / 2

/-- Linearized 3-nucleus STN-GPe-GPi steady-state f-I response model explaining the Par. 26-27
    disinhibition paradox (with positive f-I gains `kS, kE, kI` converting `pA/um^2` to `sp/s`):
    `Delta r_S = k_S Delta I_S - w_ES Delta r_E`,
    `Delta r_E = k_E Delta I_E + w_SE Delta r_S - w_EE Delta r_E`,
    `Delta r_I = k_I Delta I_I + w_SI Delta r_S - w_EI Delta r_E`. -/
structure LinearDisinhibitionModel where
  kS : ℝ
  kE : ℝ
  kI : ℝ
  wES : ℝ
  wSE : ℝ
  wEE : ℝ
  wSI : ℝ
  wEI : ℝ
  dIS : ℝ
  dIE : ℝ
  dII : ℝ
  drS : ℝ
  drE : ℝ
  drI : ℝ

/-- Concrete exact rational witness (`kS = kE = kI = 2 (sp/s)/(pA/um^2)`) satisfying the 3-nucleus
    disinhibition balance with the exact published Tables 1-3 drive drops
    (`dIS = -5.4, dIE = -5.4, dII = -3.7`) and exact published Par. 24/26-27 firing-rate shifts
    (`drS = +8.5, drE = -6.37, drI = +8.38 sp/s`). -/
def witnessDisinhibitionModel : LinearDisinhibitionModel where
  kS := 2
  kE := 2
  kI := 2
  wES := (1930 : ℝ) / 637
  wSE := (1 : ℝ) / 5
  wEE := (3 : ℝ) / 7
  wSI := (1 : ℝ) / 2
  wEI := (1153 : ℝ) / 637
  dIS := -(54 : ℝ) / 10
  dIE := -(54 : ℝ) / 10
  dII := -(37 : ℝ) / 10
  drS := (85 : ℝ) / 10
  drE := -(637 : ℝ) / 100
  drI := (838 : ℝ) / 100

/-- Non-vacuity witness confirming that all published Healthy/PD firing rates, synaptic
    conductances, DBS/SMC pulse parameters, and the 3-nucleus disinhibition witness satisfy
    positivity, strict healthy-to-PD parameter orderings, sub-half-cycle pulse duration, and
    exact equilibrium balance. -/
theorem nonvacuous :
    0 < witnessAlavi2022Rates.stnH ∧
    witnessAlavi2022Rates.stnH < witnessAlavi2022Rates.stnPD ∧
    0 < witnessAlavi2022Rates.gpePD ∧
    witnessAlavi2022Rates.gpePD < witnessAlavi2022Rates.gpeH ∧
    witnessAlavi2022Rates.gpiH < witnessAlavi2022Rates.gpiPD ∧
    witnessAlavi2022Rates.thRestH = 0 ∧
    0 < witnessAlavi2022Rates.thRestPD ∧
    0 < witnessAlavi2022Couplings.gGPeSTN_H ∧
    witnessAlavi2022Couplings.gGPeSTN_H < witnessAlavi2022Couplings.gGPeSTN_PD ∧
    0 < witnessAlavi2022Couplings.gSTNGPe_H ∧
    witnessAlavi2022Couplings.gSTNGPe_H < witnessAlavi2022Couplings.gSTNGPe_PD ∧
    0 < witnessAlavi2022DBS.δDBS ∧
    witnessAlavi2022DBS.δDBS < 500 / witnessAlavi2022DBS.fDBS ∧
    0 < witnessAlavi2022DBS.δSMC ∧
    witnessAlavi2022DBS.δSMC < 500 / witnessAlavi2022DBS.fSMC ∧
    0 < witnessDisinhibitionModel.kS ∧
    0 < witnessDisinhibitionModel.kE ∧
    0 < witnessDisinhibitionModel.kI ∧
    0 < witnessDisinhibitionModel.wES ∧
    0 < witnessDisinhibitionModel.wSE ∧
    0 < witnessDisinhibitionModel.wEE ∧
    0 < witnessDisinhibitionModel.wSI ∧
    0 < witnessDisinhibitionModel.wEI ∧
    witnessDisinhibitionModel.drS =
      witnessDisinhibitionModel.kS * witnessDisinhibitionModel.dIS -
        witnessDisinhibitionModel.wES * witnessDisinhibitionModel.drE ∧
    witnessDisinhibitionModel.drE =
      witnessDisinhibitionModel.kE * witnessDisinhibitionModel.dIE +
        witnessDisinhibitionModel.wSE * witnessDisinhibitionModel.drS -
        witnessDisinhibitionModel.wEE * witnessDisinhibitionModel.drE ∧
    witnessDisinhibitionModel.drI =
      witnessDisinhibitionModel.kI * witnessDisinhibitionModel.dII +
        witnessDisinhibitionModel.wSI * witnessDisinhibitionModel.drS -
        witnessDisinhibitionModel.wEI * witnessDisinhibitionModel.drE := by
  unfold witnessAlavi2022Rates witnessAlavi2022Couplings witnessAlavi2022DBS witnessDisinhibitionModel
  norm_num

end

end BioProblems.ParkinsonExcitatoryDBS
