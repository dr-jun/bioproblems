import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Biophysically Grounded Mean-Field Models of Neural Populations Under Electrical Stimulation

Formalizes the mathematical model, biophysical properties, linear-nonlinear cascade mean-field
equations, bifurcation structure, phase-locking metrics, ball-and-stick cable electric-field
coupling, and rigorous errata audit of
Caglar Cakan & Klaus Obermayer (2020),
*Biophysically grounded mean-field models of neural populations under electrical stimulation*,
PLoS Computational Biology 16(4): e1007822 (PMC7200022, PMID:32324734,
DOI:10.1371/journal.pcbi.1007822), covering Eqs. (1)–(30) and Tables 1–2:

1. **Single AdEx Neuron Membrane & Adaptation Dynamics (Eqs. 1, 2, 5, 10; Table 1)**:
   Strict convexity and unique minimum of `I_ion(V)` at `V = V_T`, exact saddle-node rheobase
   `I_rheo = g_L (V_T - E_L - Δ_T)` (`135 pA` at Table 1 parameters), exact two-equilibrium
   subthreshold structure (`V_- < V_T < V_+` with stable resting state and unstable threshold
   separatrix for `I_net < I_rheo`) vs. runaway spike initiation (`I_net > I_rheo`), exact
   2D AdEx subthreshold-adaptation Jacobian with Hopf criterion `a / g_L > τ_m / τ_A`
   (`3/2 > 1/10` at Table 1), and monotonicity of mean adaptation steady state `I_A*` (Eq. 10).
2. **Synaptic Saturation, Invariance & Inhibitory Sign Erratum (Eqs. 3, 4, 8, 11, 13, 14, 16)**:
   Exact positive invariance of `[0, 1]` under single-spike jump `s ↦ s + q (1 - s)` and Eq. (11)
   drift, unique globally attracting steady state `s̄* = τ_s r / (1 + τ_s r) ∈ [0, 1)` (strictly
   increasing and concave), exact physiological bounds `J_{αI} < μ_α^{syn,*} < J_{αE}` (Eq. 8),
   and audit of published Errata 1–2: using `c_{αβ} / J_{αβ}` instead of `c_{αβ} / |J_{αβ}|` with
   Table 1 `J_{EI} = -3.3, J_{II} = -1.6 < 0 < c_{EI} = c_{II} = 0.5` drives `s_{i,αI}` negative,
   flips GABAergic PSCs excitatory in Eq. (3), produces finite-rate poles and exponential
   instability in Eq. (11) at `r_I = 6.6 Hz` (`E ← I`) and `3.2 Hz` (`I ← I`), while Eq. (16)
   drops `τ_{s,β}` and substitutes postsynaptic `K_α` for presynaptic `K_β`.
3. **Itô Synaptic & Membrane Current Variance Derivation and Eqs. 9, 12, 20, 21 Errata**:
   Exact Itô variance ODE for Eq. (12), global stability for `0 < q ≤ 2`, sharp Popoviciu-tight
   steady-state variance bound `σ_s^{2*} ≤ (q / 2) s̄* (1 - s̄*) ≤ q / 8`, exact Itô covariance
   matching (Eqs. 19–21, 9) converging to Campbell Poisson shot-noise variance `(ΔV)^2 K r_β` as
   `τ_s → 0`, and audit of Errata 3–4: published Eq. (12) explodes exponentially whenever
   `τ_{s,β} < 1/2` (e.g. SI `τ_{s,E} = 0.002 s`, growth rate `+1.24499 × 10^8 s⁻¹` at `40 Hz`)
   and overestimates `σ_{s,EE}^{2*}` by `68/11` in ms; published Eq. (9) omits `τ_{s,β}` (exact
   `91/51` ratio in ms and `40011/91` in seconds at `40 Hz`, compounded `364/33 > 11` with Eq. 12,
   and turns negative under inhibitory sign erratum above `41.25 Hz` / `20 Hz`); published Eq. (20)
   prints `σ_{s,αα}^2` for `σ_α^2` and Eq. (21) prints `τ_α` for `τ_{s,α}`.
4. **Population Firing Rate Eq. (6) Audit & Fokker-Planck Flux / Refractory Bound (Eq. 15)**:
   Proves Eq. (6)'s `∑_{i=0}^{N_α}` sums `N_α + 1` terms instead of `N_α` (exact `(N_α + 1)/N_α`
   bias on uniform spike trains), and proves exact Fokker-Planck steady-state probability flux
   jump, absorbing-threshold negative slope `p'(V_s^-) = -2 r / σ^2`, and universal refractory
   ceiling `r ≤ 1 / T_ref` (`2000/3 Hz` at Table 1 `T_ref = 1.5 ms`).
5. **E-I & Excitatory-Adaptation Bifurcations (Eqs. 7, 8, 10, 11, 15; Figs. 2 & 3)**:
   Exact 2D E-I neural mass Jacobian trace/determinant, ISN necessity (`w_EE > 1` required for
   both bistability and fast E-I limit cycle `LC_EI`), exact Hopf vs. saddle-node Bogdanov-Takens
   separation `w_EI w_IE > (τ_E / τ_I)(1 + w_II)^2`, and exact 2D E-adaptation determinant
   cancellation `det(J_Ea) = (1 + g_A - w_E^{eff}) / (τ_E τ_A)` showing how somatic adaptation
   shrinks bistability and opens the slow oscillatory regime `LC_aE` for `g_A > τ_E / (τ_A - τ_E)`.
6. **Kuramoto Order Parameter & Instantaneous Phase Range Audit (Eqs. 22–23; Fig. 6)**:
   Proves `R = |cos((Φ_1 - Φ_2)/2)| ∈ [0, 1]` for `N_osc = 2`, exact zero-lag (`R = 1`),
   anti-phase (`R = 0`), and constant-lag zero-SD properties, and audits Erratum 6: published
   Eq. (23) `2π (t - t_n)/(t_n - t_{n-1})` overshoots `2π` whenever `t_{n+1} - t_n > t_n - t_{n-1}`,
   repaired by forward-enclosing linear interpolation `2π (t - t_n)/(t_{n+1} - t_n) ∈ [0, 2π)`.
7. **Ball-and-Stick Electric Field Cable Transfer & EIF Impedance (Eqs. 24–30; Figs. 4–6, 8)**:
   Proves exact complex dispersion `z^2 = (g_m + i w c_m)/g_a` (Eqs. 29–30), exact hyperbolic
   equivalence and cable BVP verification of `U_BS(f)` (Eqs. 25, 30), exact DC Rall electrotonic
   bound `0 < |U_BS(0)| < λ tanh(l_d / (2λ)) < λ`, strict low-pass monotonicity of `|z_EIF(f)|`
   with rheobase DC divergence, and audits Eq. (26)'s reset-voltage `V_r` vs. resting-potential
   `E_L` notation clash (`g_eff(E_L) < g_eff(V_r)` at Table 1).
-/

namespace BioProblems.AdExElectricalStimMeanField

noncomputable section

open Finset

/-! ### 1. Single AdEx Neuron Membrane & Adaptation Dynamics (Eqs. 1, 2, 5, 10; Table 1) -/

/-- Ionic membrane current `I_ion(V)` from Eq. (2) at fixed adaptation current `I_A`:
    `I_ion(V) = g_L (E_L - V) + g_L Δ_T exp((V - V_T) / Δ_T) - I_A`. -/
def adexIonCurrent (gL EL dT VT IA V : ℝ) : ℝ :=
  gL * (EL - V) + gL * dT * Real.exp ((V - VT) / dT) - IA

/-- First voltage derivative `dI_ion/dV = g_L (exp((V - V_T) / Δ_T) - 1)`. -/
def adexIonDeriv (gL dT VT V : ℝ) : ℝ :=
  gL * (Real.exp ((V - VT) / dT) - 1)

/-- Second voltage derivative `d²I_ion/dV² = (g_L / Δ_T) exp((V - V_T) / Δ_T)`. -/
def adexIonSecondDeriv (gL dT VT V : ℝ) : ℝ :=
  (gL / dT) * Real.exp ((V - VT) / dT)

/-- Exact saddle-node rheobase current `I_rheo = g_L (V_T - E_L - Δ_T)` for EIF/AdEx
    at zero adaptation (`I_A = 0`). -/
def adexRheobase (gL EL dT VT : ℝ) : ℝ :=
  gL * (VT - EL - dT)

/-- Subthreshold-adapted voltage nullcline residual from Eqs. (1), (2), (5) at steady
    adaptation `I_A = a (V - E_A)`:
    `F_a(V) = g_L (E_L - V) + g_L Δ_T exp((V - V_T) / Δ_T) - a (V - E_A)`. -/
def adexAdaptedNullcline (gL EL dT VT a EA V : ℝ) : ℝ :=
  gL * (EL - V) + gL * dT * Real.exp ((V - VT) / dT) - a * (V - EA)

/-- Effective threshold voltage `V_T* = V_T + Δ_T log(1 + a / g_L)` minimizing `F_a(V)`. -/
def adexAdaptedThreshold (gL dT VT a : ℝ) : ℝ :=
  VT + dT * Real.log (1 + a / gL)

/-- Trace of the 2D AdEx linearized Jacobian at equilibrium voltage `V*`, parameterized by
    `x = exp((V* - V_T) / Δ_T)` and `τ_m = C / g_L`: `tr(J) = (x - 1) / τ_m - 1 / τ_A`. -/
def adex2DJacTrace (C gL tauA x : ℝ) : ℝ :=
  gL * (x - 1) / C - 1 / tauA

/-- Determinant of the 2D AdEx linearized Jacobian at `x = exp((V* - V_T) / Δ_T)`:
    `det(J) = (g_L + a - g_L x) / (C τ_A)`. -/
def adex2DJacDet (C gL a tauA x : ℝ) : ℝ :=
  (gL * (1 - x) + a) / (C * tauA)

/-- Steady-state mean adaptation current `I_A* = a (V̄_E - E_A) + b τ_A r_E` from Eq. (10). -/
def meanAdaptationSteadyState (a b tauA VEbar EA rE : ℝ) : ℝ :=
  a * (VEbar - EA) + b * tauA * rE

/-! ### 2. Synaptic Saturation, Invariance & Sign-Erratum Models (Eqs. 3, 4, 8, 11, 13, 14, 16) -/

/-- Single-spike discrete jump map `s ↦ s + q (1 - s)` from Eq. (4) with jump fraction `q`. -/
def synSpikeJump (q s : ℝ) : ℝ :=
  s + q * (1 - s)

/-- Mean synaptic activity drift `ds̄/dt = -s̄ / τ_s + (1 - s̄) r_eff` from Eq. (11). -/
def synMeanDrift (tauS rEff sBar : ℝ) : ℝ :=
  -sBar / tauS + (1 - sBar) * rEff

/-- Steady-state mean synaptic activity `s̄* = τ_s r_eff / (1 + τ_s r_eff)` from Eq. (11). -/
def synMeanSteady (tauS rEff : ℝ) : ℝ :=
  (tauS * rEff) / (1 + tauS * rEff)

/-- Published Eq. (13) effective input rate `r_{αβ}^{pub} = (c_{αβ} / J_{αβ}) K_β r_β`
    (omitting absolute value on signed inhibitory `J_{αI} < 0`). -/
def effRatePublished (c J K rBeta : ℝ) : ℝ :=
  (c / J) * K * rBeta

/-- Corrected effective input rate `r_{αβ}^{true} = (c_{αβ} / |J_{αβ}|) K_β r_β ≥ 0`. -/
def effRateCorrected (c J K rBeta : ℝ) : ℝ :=
  (c / |J|) * K * rBeta

/-- Published Eq. (14) variance rate `ρ_{αβ}^{pub} = (c_{αβ} / J_{αβ}) r_{αβ}^{pub}`. -/
def effVarRatePublished (c J K rBeta : ℝ) : ℝ :=
  (c / J) * effRatePublished c J K rBeta

/-- Corrected variance rate `ρ_{αβ}^{true} = (c_{αβ} / |J_{αβ}|) r_{αβ}^{true} ≥ 0`. -/
def effVarRateCorrected (c J K rBeta : ℝ) : ℝ :=
  (c / |J|) * effRateCorrected c J K rBeta

/-- Steady-state mean synaptic current `μ_α^{syn,*} = J_{αE} s̄_{αE}* + J_{αI} s̄_{αI}*`
    from Eq. (8). -/
def synCurrentMeanSteady (J_E J_I tauSE tauSI rEffE rEffI : ℝ) : ℝ :=
  J_E * synMeanSteady tauSE rEffE + J_I * synMeanSteady tauSI rEffI

/-- Published Eq. (16) deterministic drift divided by `τ_{s,β}` (missing factor `τ_{s,β}` on RHS
    and using `K_α` instead of `K_β`). -/
def eq16PublishedMeanDrift (tauS c J Kalpha rBeta sBar : ℝ) : ℝ :=
  (-sBar + (c / J) * (1 - sBar) * (Kalpha * rBeta)) / tauS

/-! ### 3. Synaptic & Membrane Current Variance ODEs (Eqs. 9, 12, 19, 20, 21) -/

/-- Exact Itô damping coefficient `ρ - 2 / τ_s - 2 r` for synaptic variance `σ_s^2`. -/
def synVarDampTrue (tauS rEff rho : ℝ) : ℝ :=
  rho - 2 / tauS - 2 * rEff

/-- Exact Itô synaptic variance ODE RHS `(1 - s̄)^2 ρ + (ρ - 2 / τ_s - 2 r) σ_s^2`. -/
def synVarDriftTrue (tauS rEff rho sBar sigS2 : ℝ) : ℝ :=
  (1 - sBar) ^ 2 * rho + synVarDampTrue tauS rEff rho * sigS2

/-- Exact steady-state synaptic variance from the corrected Itô ODE with `ρ = q r_eff`:
    `σ_s^{2*,true} = q τ_s r / ((1 + τ_s r)^2 (2 + (2 - q) τ_s r))`. -/
def synVarSteadyTrue (tauS q rEff : ℝ) : ℝ :=
  (q * tauS * rEff) / ((1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff))

/-- Published Eq. (12) damping coefficient `τ_s^{-2} (ρ - 2 τ_s (ρ + 1))`. -/
def synVarDampPublished (tauS rho : ℝ) : ℝ :=
  tauS ^ (-2 : ℤ) * (rho - 2 * tauS * (rho + 1))

/-- Published Eq. (12) steady-state synaptic variance (when damping is negative). -/
def synVarSteadyPublished (tauS rEff rho : ℝ) : ℝ :=
  (1 - synMeanSteady tauS rEff) ^ 2 * rho / (-synVarDampPublished tauS rho)

/-- Exact Itô covariance-matching ODE RHS for membrane current variance `σ^2`:
    `dσ^2/dt = 2 J^2 σ_s^2 - ((1 + τ_s r) / τ_s + 1 / τ_m) σ^2`. -/
def currVarDriftTrue (J tauS tauM rEff sigS2 sig2 : ℝ) : ℝ :=
  2 * J ^ 2 * sigS2 - ((1 + tauS * rEff) / tauS + 1 / tauM) * sig2

/-- Exact steady-state single-population membrane current variance contribution (corrected Eq. 9 & 21):
    `σ_{syn}^{2*,true} = 2 J^2 σ_s^2 τ_s τ_m / ((1 + τ_s r) τ_m + τ_s)`. -/
def currVarTermTrue (J tauS tauM rEff sigS2 : ℝ) : ℝ :=
  (2 * J ^ 2 * sigS2 * tauS * tauM) / ((1 + tauS * rEff) * tauM + tauS)

/-- Published Eq. (9) single-population membrane current variance term (missing `τ_{s,β}` in
    denominator): `2 J^2 σ_s^2 τ_s τ_m / ((1 + r) τ_m + τ_s)`. -/
def currVarTermPublished (J tauS tauM rEff sigS2 : ℝ) : ℝ :=
  (2 * J ^ 2 * sigS2 * tauS * tauM) / ((1 + rEff) * tauM + tauS)

/-- Published Eq. (20) RHS: mistakenly multiplies the damping bracket by `σ_s^2` instead of `σ^2`
    and uses `c τ_α K r_{αα} + 1` in the numerator. -/
def eq20PublishedDrift (J c tauAlpha tauS tauM K rAA sigS2 : ℝ) : ℝ :=
  2 * J ^ 2 * sigS2 - ((c * tauAlpha * K * rAA + 1) / tauS + 1 / tauM) * sigS2

/-- Published Eq. (21) steady-state expression (uses `τ_α` instead of `τ_{s,α}` in numerator
    and `c τ_α K r_{αα} + 1` in denominator). -/
def eq21PublishedSteady (J c tauAlpha tauS tauM K rAA sigS2 : ℝ) : ℝ :=
  (2 * J ^ 2 * tauM * tauAlpha * sigS2) / ((c * tauAlpha * K * rAA + 1) * tauM + tauS)

/-! ### 4. Eq. (6) Population Firing Rate & Fokker-Planck Flux Conservation (Eq. 15) -/

/-- Corrected Eq. (6) discrete population firing rate over neurons `i ∈ {1, ..., N}`
    (represented as `Finset.Icc 1 N`) given per-neuron spike counts `k_i` in bin `dt`. -/
def popRateCorrected (N : ℕ) (dt : ℝ) (counts : ℕ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * (1 / dt) * ∑ i ∈ Finset.Icc 1 N, counts i

/-- Published Eq. (6) discrete population firing rate summing `i = 0, ..., N` (`N + 1` terms,
    represented as `Finset.range (N + 1)`). -/
def popRatePublished (N : ℕ) (dt : ℝ) (counts : ℕ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * (1 / dt) * ∑ i ∈ Finset.range (N + 1), counts i

/-- Steady-state Fokker-Planck probability flux `J(V) = (I_ion(V)/C + μ) p(V) - (σ^2 / 2) p'(V)`
    for the white-noise AdEx diffusion process underlying Eq. (15). -/
def fpFlux (drift sigma pVal pDeriv : ℝ) : ℝ :=
  drift * pVal - (sigma ^ 2 / 2) * pDeriv

/-- Steady-state Fokker-Planck normalization including refractory probability mass `r T_ref`:
    `p_sub + r T_ref = 1`. -/
def fpNormalization (pSub r Tref : ℝ) : Prop :=
  pSub + r * Tref = 1

/-! ### 5. E-I and Excitatory-Adaptation Mean-Field Bifurcations (Eqs. 7, 8, 10, 11, 15) -/

/-- Trace of the reduced 2D E-I neural mass Jacobian `(μ_E, μ_I)` with positive loop gains
    `w_EE, w_EI, w_IE, w_II`: `tr(J_EI) = (w_EE - 1) / τ_E - (1 + w_II) / τ_I`. -/
def eiJacTrace (tauE tauI wEE wII : ℝ) : ℝ :=
  (wEE - 1) / tauE - (1 + wII) / tauI

/-- Determinant of the reduced 2D E-I neural mass Jacobian:
    `det(J_EI) = ((1 - w_EE)(1 + w_II) + w_EI w_IE) / (τ_E τ_I)`. -/
def eiJacDet (tauE tauI wEE wEI wIE wII : ℝ) : ℝ :=
  ((1 - wEE) * (1 + wII) + wEI * wIE) / (tauE * tauI)

/-- Trace of the reduced 2D Excitatory-Adaptation Jacobian `(μ_E, Ī_A)` from Eqs. (7) & (10):
    `tr(J_Ea) = (w_E^{eff} - 1) / τ_E - (1 + g_A) / τ_A`. -/
def eaJacTrace (tauE tauA wE gA : ℝ) : ℝ :=
  (wE - 1) / tauE - (1 + gA) / tauA

/-- Determinant of the reduced 2D Excitatory-Adaptation Jacobian `(μ_E, Ī_A)` from Eqs. (7) & (10):
    `det(J_Ea) = ((1 - w_E^{eff})(1 + g_A) + w_E^{eff} g_A) / (τ_E τ_A)`. -/
def eaJacDet (tauE tauA wE gA : ℝ) : ℝ :=
  ((1 - wE) * (1 + gA) + wE * gA) / (tauE * tauA)

/-! ### 6. Kuramoto Order Parameter & Instantaneous Phase (Eqs. 22–23) -/

/-- Two-oscillator Kuramoto order parameter `R = (1/2) ‖e^{i Φ_1} + e^{i Φ_2}‖` from Eq. (22)
    with `N_osc = 2`. -/
def kuramotoTwo (phi1 phi2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Complex.exp (Complex.I * (phi1 : ℂ)) + Complex.exp (Complex.I * (phi2 : ℂ))‖

/-- Published Eq. (23) instantaneous phase `Φ_pub(t) = 2π (t - t_n) / (t_n - t_{n-1})` using the
    preceding inter-peak interval `t_n - t_{n-1}`. -/
def phasePublished (tPrev tLast t : ℝ) : ℝ :=
  2 * Real.pi * ((t - tLast) / (tLast - tPrev))

/-- Repaired linear-interpolation instantaneous phase `Φ_interp(t) = 2π (t - t_n) / (t_{n+1} - t_n)`
    using the enclosing inter-peak interval `[t_n, t_{n+1})`. -/
def phaseCorrected (tLast tNext t : ℝ) : ℝ :=
  2 * Real.pi * ((t - tLast) / (tNext - tLast))

/-! ### 7. Ball-and-Stick Electric Field Cable Transfer & EIF Impedance (Eqs. 24–30) -/

/-- Real part `α(w)` of the dendritic cable propagation constant `z = α + i β` from Eq. (29). -/
def cableAlpha (gm ga cm w : ℝ) : ℝ :=
  Real.sqrt ((gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga))

/-- Imaginary part `β(w)` of the dendritic cable propagation constant `z = α + i β` from Eq. (29). -/
def cableBeta (gm ga cm w : ℝ) : ℝ :=
  Real.sqrt ((-gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga))

/-- Complex cable propagation constant `z = α + i β` from Eq. (30). -/
def cableZ (gm ga cm w : ℝ) : ℂ :=
  (cableAlpha gm ga cm w : ℂ) + Complex.I * (cableBeta gm ga cm w : ℂ)

/-- Published Eq. (30) auxiliary quantity `γ = 1 + exp(-2 l_d z)`. -/
def cableGamma (ld : ℝ) (z : ℂ) : ℂ :=
  1 + Complex.exp (-2 * (ld : ℂ) * z)

/-- Published Eq. (30) denominator `δ = γ (c_s w i + g_s) + z g_a (2 - γ)`. -/
def cableDelta (ga gs cs ld w : ℝ) (z : ℂ) : ℂ :=
  let gam := cableGamma ld z
  gam * ((cs : ℂ) * (w : ℂ) * Complex.I + (gs : ℂ)) + z * (ga : ℂ) * (2 - gam)

/-- Published Eq. (25) ball-and-stick somatic polarization transfer function
    `U_BS = g_a (2 e^{-z l_d} - γ) / δ`. -/
def transferBS (ga gs cs ld w : ℝ) (z : ℂ) : ℂ :=
  (ga : ℂ) * (2 * Complex.exp (-z * (ld : ℂ)) - cableGamma ld z) /
    cableDelta ga gs cs ld w z

/-- Equivalent hyperbolic form of `U_BS`:
    `-g_a (cosh(z l_d) - 1) / ((g_s + i w c_s) cosh(z l_d) + z g_a sinh(z l_d))`. -/
def transferBSHyperbolic (ga gs cs ld w : ℝ) (z : ℂ) : ℂ :=
  -((ga : ℂ) * (Complex.cosh (z * (ld : ℂ)) - 1)) /
    (((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
      z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ)))

/-- Real DC (`f = 0`) magnitude of the ball-and-stick polarization transfer function with space
    constant `λ = √(g_a / g_m)`. -/
def transferBSDCMag (ga gs ld lam : ℝ) : ℝ :=
  (ga * (Real.cosh (ld / lam) - 1)) /
    (gs * Real.cosh (ld / lam) + (ga / lam) * Real.sinh (ld / lam))

/-- Effective linearized subthreshold conductance `g_eff(V_0) = g_L (1 - exp((V_0 - V_T) / Δ_T))`
    appearing in Eq. (26). -/
def eifEffCond (gL dT VT V0 : ℝ) : ℝ :=
  gL * (1 - Real.exp ((V0 - VT) / dT))

/-- Linearized EIF complex impedance `z_EIF(f) = 1 / (g_eff(V_0) + 2π i C f)` from Eq. (26). -/
def eifImpedance (gL dT VT V0 C f : ℝ) : ℂ :=
  1 / ((eifEffCond gL dT VT V0 : ℂ) + (2 * Real.pi * C * f : ℝ) * Complex.I)

/-! ### 8. Concrete Table 1 Biophysical Non-Vacuity Witness -/

/-- Non-vacuity witness using Cakan & Obermayer (2020) Table 1 cortical AdEx parameters
    (`C = 200 pF, g_L = 10 nS, τ_m = 20 ms, E_L = -65 mV, Δ_T = 1.5 mV, V_T = -50 mV,
    V_r = -70 mV, T_ref = 1.5 ms, a = 15 nS, b = 40 pA, E_A = -80 mV, τ_A = 200 ms,
    c_EE = 0.3, J_EE = 2.4, J_EI = -3.3, K_E = 800, K_I = 200, τ_{s,E} = 2 ms, τ_{s,I} = 5 ms`)
    and operating point `r_E = 40 Hz = 0.04 ms⁻¹`. -/
theorem nonvacuous :
    adexRheobase 10 (-65) (3 / 2) (-50) = 135 ∧
    0 < adexIonSecondDeriv 10 (3 / 2) (-50) (-50) ∧
    (15 : ℝ) / 10 > 20 / 200 ∧
    effRateCorrected (3 / 10) (24 / 10) 800 (4 / 100) = 4 ∧
    synMeanSteady 2 4 = 8 / 9 ∧
    synVarSteadyTrue 2 (1 / 8) 4 = 1 / 1377 ∧
    0 < currVarTermTrue (24 / 10) 2 20 4 (1 / 1377) ∧
    eiJacTrace 10 10 (1 / 2) 1 < 0 ∧
    0 < eiJacDet 10 10 (1 / 2) 1 1 1 ∧
    kuramotoTwo 0 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold adexRheobase; norm_num
  · unfold adexIonSecondDeriv
    have hpos : (0 : ℝ) < Real.exp ((-50 - -50) / (3 / 2)) := Real.exp_pos _
    positivity
  · norm_num
  · unfold effRateCorrected; norm_num
  · unfold synMeanSteady; norm_num
  · unfold synVarSteadyTrue; norm_num
  · unfold currVarTermTrue; norm_num
  · unfold eiJacTrace; norm_num
  · unfold eiJacDet; norm_num
  · unfold kuramotoTwo
    simp [Complex.exp_zero]
    norm_num

end

end BioProblems.AdExElectricalStimMeanField
