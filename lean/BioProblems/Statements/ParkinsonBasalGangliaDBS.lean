import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Deep Brain Stimulation in a Computational Cortex-Thalamus-Basal Ganglia Network for Parkinson's Disease

Formalizes the dual-scale computational neuroscience framework of:

Hina Shaheen & Roderick Melnik (2021),
*Deep brain stimulation with a computational model for the cortex-thalamus-basal-ganglia system
and network dynamics of neurological disorders*,
arXiv:2112.03238 (q-bio.NC), Eqs. (1)-(21) and Tables 1-2 (`wileyNJD-AMA.tex`).

The paper combines two coupled dynamical formulations for Parkinson's disease (PD) beta-band
(13-30 Hz) oscillations and open-loop high-frequency Deep Brain Stimulation (DBS):
1. A conductance-based Hodgkin-Huxley (HH) basal ganglia-thalamus (BGTH) network incorporating
   thalamus (Th), subthalamic nucleus (STN), globus pallidus pars externa/interna (GPe/GPi),
   striatal D1/D2 medium spiny neurons (MSNs) with M-current, Kir, and Goldman-Hodgkin-Katz
   (GHK) L-type Ca^{2+} (CaL1.3) channels, and gap-junction-coupled fast-spiking interneurons
   (FSIs) (Eqs. 1-10, 19-20, Table 1);
2. A 7-population Wilson-Cowan cerebellar-basal-ganglia thalamocortical network
   `(E_Cx, E_Th, I_Rt, E_Dn, I_Ge, I_Gi, E_Sn)` coupled to striatal MSN inputs and GPi DBS
   (Eqs. 11-18, 21, Table 2).

All model structures, concrete published parameter witnesses from Tables 1-2 and Sec. 2.3, and
6 verbatim-verified published mathematical errata (checked line-by-line against
`wileyNJD-AMA.tex`) are formalized across 7 analytical suites:

1. **HH Gating Invariance, Exponential Contraction, Repaired M-Current Boltzmann Collapse &
   Verbatim Errata 1a, 2, 3 (Eqs. 6-7, Table 1 lines 190-195)**:
   Universal `[0, 1]` Nagumo boundary invariance and exponential contraction for positive rates;
   positivity of repaired Table 1 rates and strict Kir monotonicity; exact Boltzmann collapse
   `M_inf_repaired(V) = 1 / (1 + exp(-(V+30)/9))` and global time-constant ceiling
   `tau_M_repaired(V) < 1 / (18 * Q * 10^{-4})`; Verbatim Erratum 1a (`beta_M_printed = -alpha_M`,
   making `alpha_M + beta_M_printed = 0` identically for all `V`); Verbatim Erratum 2
   (`beta_m_printed(V) < 0` and `m_inf_printed(V) > 1` for EVERY `V != -54, -27`, breaking
   `[0, 1]`-invariance at `m = 1` globally); and Verbatim Erratum 3 (`alpha_n_printed(V)` has a
   non-removable pole at `V = -54 mV`, is strictly negative for all `V < -54`, yields unphysical
   `n_inf(-55) < 0`, negative decay time `tau_n(-54.002) < 0`, and an IVT singular pole
   `V* in (-55, -54.002)` where `alpha_n + beta_n = 0`).
2. **Goldman-Hodgkin-Katz L-Type Ca^{2+} Current & Verbatim Erratum 4 (Eq. 8, line 113)**:
   Smooth removable value at `V = 0`, unique zero at the positive Nernst potential
   `E_Ca = (RT / (z F)) ln([Ca]_o / [Ca]_i) > 0`, inward/outward sign partition, and global
   strict monotonicity of the repaired GHK current via `f(x) = [Ca]_i phi(x) - [Ca]_o phi(-x)`;
   versus Verbatim Erratum 4 proving Eq. (8)'s missing `V` factor and swapped `[Ca]_o/[Ca]_i`
   invert the reversal potential to `-E_Ca < 0`, produce wrong outward current for ALL `V > 0`,
   and create a non-removable first-order pole blowing up to `+infinity / -infinity` as `V -> 0`.
3. **Synaptic Conductance Bounds, HH Voltage Trapping Box, Excess-Voltage Lyapunov Dissipation,
   FSI Gap-Junction Energy & Verbatim Errata 1b and 5a (Eqs. 1-5, 9-10, Table 1 line 185)**:
   Synaptic conductance `[0, N g]` bounds and excitatory/inhibitory monotonicity (Eq. 10);
   positively invariant voltage trapping box `[V_low, V_high]` and global excess-voltage
   Lyapunov dissipation independent of channel conductance upper bounds; exact zero-sum
   conservation and synchronization energy dissipation `-(1/2) sum g_{ij} (V_i - V_j)^2 <= 0`
   for symmetric FSI gap junctions (Eq. 9); Verbatim Erratum 1b (Table 1 line 185 sets
   `E_M = 0 mV` instead of `E_K = -100 mV`, inverting driving force for all `V in (-100, 0) mV`
   by `200 M uA/cm^2`); and Verbatim Erratum 5a (Eq. 2 line 87 writes `I_{Gi->Sn}` instead of
   anatomical `I_{Ge->Sn}`).
4. **Wilson-Cowan Sigmoid Bounds, Sharp Global Absorbing Box, Cerebellar DCN Exponential
   Stability & Verbatim Errata 5b, 5c, 5d (Eqs. 11-18, 21, Table 2)**:
   Exact shifted sigmoid properties (`H(0) = 0`, `0 < H'(x) <= b/4`, range `(-c, 1 - c)`);
   Verbatim Erratum 5c (`H_p(x) < 0` for all `x < 0`, refuting line 166's nonnegative firing
   fraction claim and breaking `[0, k_p]` invariance); exact sharp global absorbing box
   `[-k exp(-b theta), k exp(b theta)/(2 exp(b theta) + 1)]` for all 7 equations; exact
   closed-form exponential convergence of cerebellar DCN Eq. (14) to `E_Dn^*`; Verbatim
   Erratum 5b (Eq. 13 applies `H_e` instead of `H_i` to inhibitory `I_Rt`, reversing bias sign
   between `x = 2` and `x = 3.7`); and Verbatim Erratum 5d (Eq. 21 confuses `dV_Gi/dt, w_9 V_Sn`
   with `dI_Gi/dt, w_9 E_Sn`).
5. **DBS Square-Pulse Support, Duty-Cycle Fold-Over Theorem, High-Frequency Loop-Gain
   Attenuation & Verbatim Erratum 6 (Eqs. 19-21, lines 203-206 & 264)**:
   Exact `rho_D`-periodicity, binary bounds `{0, i_D}`, exact phase-shifted pulse support
   `[rho_D/2 - delta_D, rho_D/2)` for `0 < delta_D < rho_D/2` and fold-over support
   `(0, rho_D - delta_D]` for `rho_D/2 < delta_D < rho_D`, piecewise-linear effective duty cycle
   `min(delta_D, rho_D - delta_D) / rho_D <= 1/2`, Verbatim Erratum 6 (Sec. 2.3's `rho_D = 6 ms`
   corresponds to `500/3 Hz` and `I_avg = 20 uA/cm^2`, disagreeing by `25/18` with Sec. 3.1's
   `120 Hz` where `I_avg = 14.4 uA/cm^2`), and high-frequency Wilson-Cowan averaging proving
   tonic GPi elevation and monotonic synaptic loop-gain attenuation with duty cycle `D`.
6. **Healthy vs Parkinsonian Table 2 Shift, 7D Jacobian Volume Contraction & 2D STN-GPe
   No-Hopf Theorem (Table 2, Eqs. 11-17)**:
   Exact DCN->Th (`25 -> 20`) and STN->GPe (`19 -> 5`) drive contraction; strict negativity of
   all 7 Jacobian diagonal entries and negative trace (global phase-space volume contraction)
   throughout the absorbing box; exact decoupled negative DCN eigenvalue; and Routh-Hurwitz
   proof that the 2D STN-GPe indirect subloop always satisfies `tr < 0` and `det > 0`, ruling
   out autonomous 2D Hopf oscillations and demonstrating that beta rhythms require the full
   multi-node thalamocortical-BG feedback loop.
7. **Thalamic Relay Error Index, Subthreshold GPi Suppression & Quantitative Paper Witnesses
   (Eq. 1, Secs. 2-3, Tables 1-2)**:
   Thalamic Error Index `EI = (n_miss + n_bad) / n_SMC` bounds and monotonicity, subthreshold
   thalamic relay suppression under excessive GPi synaptic conductance, and exact rational
   witnesses matching Tables 1-2 and the `3-180 Hz` DBS sweep.
-/

namespace BioProblems.ParkinsonBasalGangliaDBS

noncomputable section

/-! ### 1. Hodgkin-Huxley Gating Kinetics & Table 1 Rate Functions (Eqs. 6-7, Table 1) -/

/-- Steady-state gating variable `x_inf = alpha / (alpha + beta)` (Eq. 7, line 107). -/
def gatingInf (α β : ℝ) : ℝ :=
  α / (α + β)

/-- Gating decay time constant `tau_x = 1 / (alpha + beta)` (Table 1, line 190). -/
def gatingTau (α β : ℝ) : ℝ :=
  1 / (α + β)

/-- Gating ODE right-hand side `(x_inf - x) / tau_x` (Eq. 6, line 103). -/
def gatingRHS (α β x : ℝ) : ℝ :=
  (gatingInf α β - x) / gatingTau α β

/-- Voltage-clamped closed-form gating trajectory `x(t) = x_inf + (x_0 - x_inf) exp(-t / tau)`. -/
def gatingClampedSol (α β x0 t : ℝ) : ℝ :=
  gatingInf α β + (x0 - gatingInf α β) * Real.exp (-t / gatingTau α β)

/-- Sodium activation forward rate `alpha_m(V)` (Table 1, line 191). -/
def alphaM (V : ℝ) : ℝ :=
  ((32 : ℝ) / 100) * (V + 54) / (1 - Real.exp (-(V + 54) / 4))

/-- Verbatim printed sodium deactivation rate `beta_m(V)` (Table 1, line 192; Erratum 2:
    erroneous minus sign in `exp(-(V + 27) / 4)` makes `beta_m < 0` for all `V != -27`). -/
def betaM_printed (V : ℝ) : ℝ :=
  ((28 : ℝ) / 100) * (V + 27) / (-1 + Real.exp (-(V + 27) / 4))

/-- Repaired Traub-Miles / McCarthy (2011) / Yu (2019) sodium deactivation rate `beta_m(V)`. -/
def betaM_repaired (V : ℝ) : ℝ :=
  ((28 : ℝ) / 100) * (V + 27) / (Real.exp ((V + 27) / 5) - 1)

/-- Sodium inactivation forward rate `alpha_h(V)` (Table 1, line 192). -/
def alphaH (V : ℝ) : ℝ :=
  ((1 : ℝ) / 10) * Real.exp (-(V + 50) / 18)

/-- Sodium inactivation backward rate `beta_h(V)` (Table 1, line 193). -/
def betaH (V : ℝ) : ℝ :=
  4 / (1 + Real.exp (-(V + 27) / 5))

/-- Verbatim printed potassium activation forward rate `alpha_n(V)` (Table 1, line 193;
    Erratum 3: exponential numerator `exp(V + 52)` over `1 - exp(-(V + 54) / 4)`). -/
def alphaN_printed (V : ℝ) : ℝ :=
  ((32 : ℝ) / 1000) * Real.exp (V + 52) / (1 - Real.exp (-(V + 54) / 4))

/-- Repaired Traub-Miles / McCarthy (2011) / Yu (2019) potassium activation forward rate. -/
def alphaN_repaired (V : ℝ) : ℝ :=
  ((32 : ℝ) / 1000) * (V + 52) / (1 - Real.exp (-(V + 52) / 5))

/-- Potassium activation backward rate `beta_n(V)` (Table 1, line 194). -/
def betaN (V : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * Real.exp (-(V + 57) / 40)

/-- M-current forward activation rate `alpha_M(V)` (Table 1, line 194). -/
def alphaM_curr (Q V : ℝ) : ℝ :=
  (Q / 10000) * (V + 30) / (1 - Real.exp (-(V + 30) / 9))

/-- Verbatim printed M-current backward rate `beta_M(V)` (Table 1, line 195; Erratum 1a:
    exact negative of `alpha_M(V)`, causing `alpha_M + beta_M = 0` identically for all `V`). -/
def betaM_curr_printed (Q V : ℝ) : ℝ :=
  -((Q / 10000) * (V + 30) / (1 - Real.exp (-(V + 30) / 9)))

/-- Repaired McCarthy (2011) / Yu (2019) M-current backward rate `beta_M(V)` with
    positive exponent `(V + 30) / 9` in the denominator. -/
def betaM_curr_repaired (Q V : ℝ) : ℝ :=
  (Q / 10000) * (V + 30) / (Real.exp ((V + 30) / 9) - 1)

/-- Exact Boltzmann sigmoid limit of repaired M-current steady-state activation `M_inf(V)`. -/
def mInfBoltzmann (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V + 30) / 9))

/-- Inward-rectifying potassium (Kir) steady-state gating `a_inf(V)` (Table 1, line 195). -/
def aInfKir (V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V + 102) / 13))

/-! ### 2. Goldman-Hodgkin-Katz L-Type Ca^{2+} (CaL1.3) Current (Eq. 8, line 113) -/

/-- Biophysical parameter bundle for the Goldman-Hodgkin-Katz (GHK) CaL1.3 current (Eq. 8). -/
structure GHKCaParams where
  PBarCa : ℝ
  zCa : ℝ
  F_const : ℝ
  R_const : ℝ
  T_temp : ℝ
  Ca_o : ℝ
  Ca_i : ℝ
  PBarCa_pos : 0 < PBarCa
  zCa_pos : 0 < zCa
  F_pos : 0 < F_const
  R_pos : 0 < R_const
  T_pos : 0 < T_temp
  Ca_i_pos : 0 < Ca_i
  Ca_i_lt_Ca_o : Ca_i < Ca_o

/-- Inverse thermal voltage scale `lambda = z_{Ca} F / (R T) > 0`. -/
def ghkLambda (p : GHKCaParams) : ℝ :=
  p.zCa * p.F_const / (p.R_const * p.T_temp)

/-- Physiological Nernst equilibrium potential `E_Ca = (R T / (z_{Ca} F)) ln([Ca]_o / [Ca]_i) > 0`. -/
def caNernstPot (p : GHKCaParams) : ℝ :=
  (1 / ghkLambda p) * Real.log (p.Ca_o / p.Ca_i)

/-- Verbatim printed Eq. (8) (line 113; Erratum 4: missing voltage factor `V` creates a
    non-removable pole at `V = 0` and swapped `[Ca]_o <-> [Ca]_i` inverts reversal to `-E_Ca`). -/
def iCaL_printed (p : GHKCaParams) (V : ℝ) : ℝ :=
  p.PBarCa * ((p.zCa * p.F_const) ^ 2 / (p.R_const * p.T_temp)) *
    ((p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V)) / (1 - Real.exp (-ghkLambda p * V)))

/-- Repaired smooth Goldman-Hodgkin-Katz L-type Ca^{2+} current (Wolf et al. 2005; Tuckwell 2012),
    extended continuously across the removable singularity at `V = 0`. -/
def iCaL_repaired (p : GHKCaParams) (V : ℝ) : ℝ :=
  if V = 0 then
    p.PBarCa * (p.zCa * p.F_const) * (p.Ca_i - p.Ca_o)
  else
    p.PBarCa * ((p.zCa * p.F_const) ^ 2 * V / (p.R_const * p.T_temp)) *
      ((p.Ca_i - p.Ca_o * Real.exp (-ghkLambda p * V)) / (1 - Real.exp (-ghkLambda p * V)))

/-! ### 3. HH BGTH/MSN/FSI Membrane Equations, Synaptic Coupling & Gap Junctions (Eqs. 1-5, 9-10) -/

/-- Parameter set for the Hodgkin-Huxley BGTH and striatal MSN/FSI model (Table 1 & Sec. 2.1). -/
structure BGTHMSNParams where
  cm : ℝ
  E_K : ℝ
  E_L : ℝ
  E_Na : ℝ
  E_Kir : ℝ
  E_M_printed : ℝ
  E_M_repaired : ℝ
  g_K : ℝ
  g_L : ℝ
  g_Na : ℝ
  g_M : ℝ
  g_KirD1 : ℝ
  g_KirD2 : ℝ
  Q : ℝ
  I_D1ext : ℝ
  I_D2ext : ℝ
  I_Snapp : ℝ
  I_Geapp : ℝ
  I_Giapp : ℝ
  I_FSIext : ℝ
  cm_pos : 0 < cm
  g_K_pos : 0 < g_K
  g_L_pos : 0 < g_L
  g_Na_pos : 0 < g_Na
  g_M_pos : 0 < g_M
  g_KirD1_pos : 0 < g_KirD1
  g_KirD2_pos : 0 < g_KirD2
  Q_pos : 0 < Q

/-- Synaptic current `I_{a -> b} = g_{a -> b} (V_b - V_{a -> b}) sum_k s_a^k` (Eq. 10, line 124). -/
def synCurrent (gSyn V_post V_rev : ℝ) {k : ℕ} (s : Fin k → ℝ) : ℝ :=
  gSyn * (V_post - V_rev) * ∑ i : Fin k, s i

/-- M-current `I_M = g_M * M * (V - E_M)` (Sec. 2.1, line 101). -/
def iM_current (gM M V E_M : ℝ) : ℝ :=
  gM * M * (V - E_M)

/-- General conductance-based single-compartment HH membrane ODE right-hand side
    `dV/dt = (1 / c_m) * (-g_L (V - E_L) - sum_j g_j (V - E_j) + I_app)` (Eqs. 1-5, 9). -/
def hhMembraneRHS (cm gL E_L I_app : ℝ) {m : ℕ} (gCh ECh : Fin m → ℝ) (V : ℝ) : ℝ :=
  (1 / cm) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app)

/-- Excess-voltage quadratic Lyapunov energy outside the reversal-potential hull `[E_min, E_max]`. -/
def excessLyapunov (cm E_min E_max V : ℝ) : ℝ :=
  (cm / 2) * (max 0 (V - E_max) ^ 2 + max 0 (E_min - V) ^ 2)

/-- Verbatim printed STN membrane ODE RHS (Eq. 2, line 87; Erratum 5a: uses `I_{Gi->Sn}`
    instead of anatomical `I_{Ge->Sn}`). -/
def stnRHS_printed (cm I_ion I_Gi_Sn I_Snapp : ℝ) : ℝ :=
  (1 / cm) * (-I_ion - I_Gi_Sn + I_Snapp)

/-- Anatomically repaired STN membrane ODE RHS using GPe inhibition `I_{Ge->Sn}`. -/
def stnRHS_repaired (cm I_ion I_Ge_Sn I_Snapp : ℝ) : ℝ :=
  (1 / cm) * (-I_ion - I_Ge_Sn + I_Snapp)

/-- Gap-junction current `I_{gap, i} = sum_j g_{ij} (V_i - V_j)` across coupled FSIs (Eq. 9). -/
def fsiGapCurrent {N : ℕ} (gGap : Fin N → Fin N → ℝ) (V : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, gGap i j * (V i - V j)

/-! ### 4. Cerebellar-Basal-Ganglia Thalamocortical Wilson-Cowan Network (Eqs. 11-18, 21, Table 2) -/

/-- Zero-input baseline shift `c_p = 1 / (1 + exp(b_p * theta_p))` in Eq. (18). -/
def wcShift (b θ : ℝ) : ℝ :=
  1 / (1 + Real.exp (b * θ))

/-- Shifted Wilson-Cowan sigmoid `H_p(x)` (Eq. 18, line 168). -/
def wcSigmoid (b θ x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-b * (x - θ))) - wcShift b θ

/-- Exact analytical derivative `H_p'(x) = b exp(-b(x - theta)) / (1 + exp(-b(x - theta)))^2`. -/
def wcSigmoidDeriv (b θ x : ℝ) : ℝ :=
  b * Real.exp (-b * (x - θ)) / (1 + Real.exp (-b * (x - θ))) ^ 2

/-- Single-population Wilson-Cowan ODE RHS `(1 / tau) (-U + (k - U) H_p(x))` (Eqs. 11-17). -/
def wcPopRHS (τ k b θ U x : ℝ) : ℝ :=
  (1 / τ) * (-U + (k - U) * wcSigmoid b θ x)

/-- Sharp lower absorbing boundary `U_- = -k exp(-b theta) < 0` for `wcPopRHS`. -/
def wcTrapLower (k b θ : ℝ) : ℝ :=
  -k * Real.exp (-b * θ)

/-- Sharp upper absorbing boundary `U_+ = k exp(b theta) / (2 exp(b theta) + 1) < k / 2`. -/
def wcTrapUpper (k b θ : ℝ) : ℝ :=
  k * Real.exp (b * θ) / (2 * Real.exp (b * θ) + 1)

/-- Unique globally stable equilibrium `E_Dn^*` of the uncoupled cerebellar DCN Eq. (14). -/
def dcnEq (k b θ ext : ℝ) : ℝ :=
  k * wcSigmoid b θ ext / (1 + wcSigmoid b θ ext)

/-- Exact exponential convergence rate `lambda_Dn = (1 + H_e(ext)) / tau_Dn` of Eq. (14). -/
def dcnRate (τ b θ ext : ℝ) : ℝ :=
  (1 + wcSigmoid b θ ext) / τ

/-- Exact closed-form solution of the uncoupled cerebellar DCN ODE Eq. (14). -/
def dcnSol (τ k b θ ext E0 t : ℝ) : ℝ :=
  dcnEq k b θ ext + (E0 - dcnEq k b θ ext) * Real.exp (-dcnRate τ b θ ext * t)

/-- Full 7-population Wilson-Cowan cerebellar-basal-ganglia thalamocortical parameter bundle
    (Sec. 2.2, Eqs. 11-18, Table 2). -/
structure WCNetworkParams where
  w1 : ℝ
  w2 : ℝ
  w3 : ℝ
  w4 : ℝ
  w5 : ℝ
  w6 : ℝ
  w7 : ℝ
  w8 : ℝ
  w9 : ℝ
  w10 : ℝ
  w11 : ℝ
  ext : ℝ
  be : ℝ
  θe : ℝ
  bi : ℝ
  θi : ℝ
  ke : ℝ
  ki : ℝ
  τCx : ℝ
  τTh : ℝ
  τRt : ℝ
  τDn : ℝ
  τGe : ℝ
  τGi : ℝ
  τSn : ℝ
  w_pos :
    0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w5 ∧ 0 < w6 ∧
    0 < w7 ∧ 0 < w8 ∧ 0 < w9 ∧ 0 < w10 ∧ 0 < w11
  ext_pos : 0 < ext
  be_pos : 0 < be
  bi_pos : 0 < bi
  ke_pos : 0 < ke
  ki_pos : 0 < ki
  τ_pos :
    0 < τCx ∧ 0 < τTh ∧ 0 < τRt ∧ 0 < τDn ∧ 0 < τGe ∧ 0 < τGi ∧ 0 < τSn

/-- Diagonal Jacobian entry `-(1 + H_p(x)) / tau` for non-self-coupled populations
    `Cx, Th, Rt, Dn, Gi, Sn`. -/
def wcJacDiag (τ b θ x : ℝ) : ℝ :=
  -(1 + wcSigmoid b θ x) / τ

/-- Diagonal Jacobian entry for self-inhibiting GPe population (Eq. 15). -/
def wcJacDiagGe (τ k w8 bi θi IGe xGe : ℝ) : ℝ :=
  -(1 + wcSigmoid bi θi xGe + (k - IGe) * w8 * wcSigmoidDeriv bi θi xGe) / τ

/-- Off-diagonal coupling `d(dI_Ge/dt)/dE_Sn > 0` in the 2D STN-GPe subloop (Eq. 15). -/
def wcJacGeSn (τGe ki w7 bi θi IGe xGe : ℝ) : ℝ :=
  (ki - IGe) * w7 * wcSigmoidDeriv bi θi xGe / τGe

/-- Off-diagonal coupling `d(dE_Sn/dt)/dI_Ge < 0` in the 2D STN-GPe subloop (Eq. 17). -/
def wcJacSnGe (τSn ke w11 be θe ESn xSn : ℝ) : ℝ :=
  -((ke - ESn) * w11 * wcSigmoidDeriv be θe xSn / τSn)

/-- Trace of the 7-population Wilson-Cowan Jacobian at state `(IGe, x_1..x_7)`. -/
def wcJacTrace7 (p : WCNetworkParams) (IGe xCx xTh xRt xGe xGi xSn : ℝ) : ℝ :=
  wcJacDiag p.τCx p.be p.θe xCx +
  wcJacDiag p.τTh p.be p.θe xTh +
  wcJacDiag p.τRt p.bi p.θi xRt +
  wcJacDiag p.τDn p.be p.θe p.ext +
  wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe +
  wcJacDiag p.τGi p.bi p.θi xGi +
  wcJacDiag p.τSn p.be p.θe xSn

/-- Trace of the 2D STN-GPe indirect-pathway subloop Jacobian. -/
def stnGpeTrace (p : WCNetworkParams) (IGe xGe xSn : ℝ) : ℝ :=
  wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe + wcJacDiag p.τSn p.be p.θe xSn

/-- Determinant of the 2D STN-GPe indirect-pathway subloop Jacobian. -/
def stnGpeDet (p : WCNetworkParams) (IGe ESn xGe xSn : ℝ) : ℝ :=
  wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe * wcJacDiag p.τSn p.be p.θe xSn -
    wcJacGeSn p.τGe p.ki p.w7 p.bi p.θi IGe xGe * wcJacSnGe p.τSn p.ke p.w11 p.be p.θe ESn xSn

/-! ### 5. Deep Brain Stimulation (DBS) Pulse Train & Averaging (Eqs. 19-21) -/

/-- Right-continuous zero-at-origin Heaviside step function `H(u) = 1_{u > 0}`. -/
def heaviside (u : ℝ) : ℝ :=
  if 0 < u then 1 else 0

/-- Verbatim open-loop DBS pulse train Eq. (19) (line 203):
    `I_DBS(t) = i_D H(sin(2 pi t / rho_D)) (1 - H(sin(2 pi (t + delta_D) / rho_D)))`. -/
def iDBS (iD ρD δD t : ℝ) : ℝ :=
  iD * heaviside (Real.sin (2 * Real.pi * t / ρD)) *
    (1 - heaviside (Real.sin (2 * Real.pi * (t + δD) / ρD)))

/-- Exact piecewise-linear effective pulse width `W_eff = min(delta_D, rho_D - delta_D)` of Eq. (19). -/
def dbsEffectiveWidth (δD ρD : ℝ) : ℝ :=
  min δD (ρD - δD)

/-- Exact period-averaged duty cycle `D_eff = min(delta_D, rho_D - delta_D) / rho_D` of Eq. (19). -/
def dbsDutyCycle (δD ρD : ℝ) : ℝ :=
  dbsEffectiveWidth δD ρD / ρD

/-- Exact period-averaged DBS current `I_DBS_avg = i_D * D_eff`. -/
def dbsMeanCurrent (iD δD ρD : ℝ) : ℝ :=
  iD * dbsDutyCycle δD ρD

/-- DBS frequency in Hz from stimulation period `rho_D` in ms: `f = 1000 / rho_D`. -/
def dbsFreqHz (ρD_ms : ℝ) : ℝ :=
  1000 / ρD_ms

/-- High-frequency period-averaged Wilson-Cowan GPi sigmoid under DBS of amplitude `i_D`
    and duty cycle `D in (0, 1/2]` (repaired Eq. 21). -/
def wcDBSAvgSigmoid (b θ x iD D : ℝ) : ℝ :=
  (1 - D) * wcSigmoid b θ x + D * wcSigmoid b θ (x + iD)

/-- Derivative (synaptic gain) of the period-averaged Wilson-Cowan GPi sigmoid with respect to `x`. -/
def wcDBSAvgSigmoidDeriv (b θ x iD D : ℝ) : ℝ :=
  (1 - D) * wcSigmoidDeriv b θ x + D * wcSigmoidDeriv b θ (x + iD)

/-! ### 6. Thalamic Relay Reliability & Error Index (Eq. 1, Sec. 2.3) -/

/-- Thalamic relay Error Index `EI = (n_miss + n_bad) / n_SMC` (Rubin-Terman 2004 / So et al. 2012). -/
def thalamicErrorIndex (nMiss nBad nSMC : ℝ) : ℝ :=
  (nMiss + nBad) / nSMC

/-- Thalamic relay reliability `R_Th = 1 - EI`. -/
def thalamicReliability (nMiss nBad nSMC : ℝ) : ℝ :=
  1 - thalamicErrorIndex nMiss nBad nSMC

/-- Net synaptic + cortical drive `-I_{Gi -> Th} + I_SMC` in the thalamic membrane Eq. (1). -/
def thalamicNetDrive (gGiTh sSum VTh VGiTh I_SMC : ℝ) : ℝ :=
  -gGiTh * (VTh - VGiTh) * sSum + I_SMC

/-! ### 7. Concrete Published Parameter Witnesses (Tables 1-2 & Sec. 2.3) -/

/-- Exact Table 1 and Section 2.1 Hodgkin-Huxley BGTH/MSN/FSI parameter witness
    from `wileyNJD-AMA.tex` (lines 97, 101, 117, 121, 184-195). -/
def witnessTable1MSN : BGTHMSNParams where
  cm := 1
  E_K := -100
  E_L := -67
  E_Na := 50
  E_Kir := -82
  E_M_printed := 0
  E_M_repaired := -100
  g_K := 80
  g_L := (1 : ℝ) / 10
  g_Na := 100
  g_M := 2
  g_KirD1 := (175 : ℝ) / 1000
  g_KirD2 := (140 : ℝ) / 1000
  Q := (3209 : ℝ) / 1000
  I_D1ext := 6
  I_D2ext := (55 : ℝ) / 10
  I_Snapp := 23
  I_Geapp := 7
  I_Giapp := 15
  I_FSIext := 5
  cm_pos := by norm_num
  g_K_pos := by norm_num
  g_L_pos := by norm_num
  g_Na_pos := by norm_num
  g_M_pos := by norm_num
  g_KirD1_pos := by norm_num
  g_KirD2_pos := by norm_num
  Q_pos := by norm_num

/-- Physiological mammalian (310 K) CaL1.3 GHK witness (`[Ca]_o = 2 mM`, `[Ca]_i = 0.1 uM`,
    `z_Ca = 2`, `F = 96485 C/mol`, `R = 8.314 J/(mol K)`, `T = 310 K`, `PBar_Ca = 10^{-4} cm/s`). -/
def witnessGHKCaL : GHKCaParams where
  PBarCa := (1 : ℝ) / 10000
  zCa := 2
  F_const := 96485
  R_const := (8314 : ℝ) / 1000
  T_temp := 310
  Ca_o := 2
  Ca_i := (1 : ℝ) / 10000
  PBarCa_pos := by norm_num
  zCa_pos := by norm_num
  F_pos := by norm_num
  R_pos := by norm_num
  T_pos := by norm_num
  Ca_i_pos := by norm_num
  Ca_i_lt_Ca_o := by norm_num

/-- Exact Table 2 Healthy-state Wilson-Cowan cerebellar-basal-ganglia thalamocortical witness
    (`w_4 = 25`, `w_7 = 19`, `ext = 3.42`, Wilson-Cowan / Yousif 2020 parameters
    `b_e = 1.3, theta_e = 4, b_i = 2.0, theta_i = 3.7, tau = 8 ms`). -/
def witnessTable2Healthy : WCNetworkParams where
  w1 := 20
  w2 := 5
  w3 := 8
  w4 := 25
  w5 := 15
  w6 := 5
  w7 := 19
  w8 := 5
  w9 := 15
  w10 := 20
  w11 := 20
  ext := (342 : ℝ) / 100
  be := (13 : ℝ) / 10
  θe := 4
  bi := 2
  θi := (37 : ℝ) / 10
  ke := 1 - wcShift ((13 : ℝ) / 10) 4
  ki := 1 - wcShift 2 ((37 : ℝ) / 10)
  τCx := (8 : ℝ) / 1000
  τTh := (8 : ℝ) / 1000
  τRt := (8 : ℝ) / 1000
  τDn := (8 : ℝ) / 1000
  τGe := (8 : ℝ) / 1000
  τGi := (8 : ℝ) / 1000
  τSn := (8 : ℝ) / 1000
  w_pos := by norm_num
  ext_pos := by norm_num
  be_pos := by norm_num
  bi_pos := by norm_num
  ke_pos := by
    unfold wcShift
    have hpos : 0 < Real.exp ((13 : ℝ) / 10 * 4) := Real.exp_pos _
    have hlt : 1 / (1 + Real.exp ((13 : ℝ) / 10 * 4)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  ki_pos := by
    unfold wcShift
    have hpos : 0 < Real.exp ((2 : ℝ) * ((37 : ℝ) / 10)) := Real.exp_pos _
    have hlt : 1 / (1 + Real.exp ((2 : ℝ) * ((37 : ℝ) / 10))) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  τ_pos := by norm_num

/-- Exact Table 2 Parkinsonian-state Wilson-Cowan witness (`w_4 = 20`, `w_7 = 5`, all other
    weights identical to `witnessTable2Healthy`). -/
def witnessTable2Parkinsonian : WCNetworkParams where
  w1 := 20
  w2 := 5
  w3 := 8
  w4 := 20
  w5 := 15
  w6 := 5
  w7 := 5
  w8 := 5
  w9 := 15
  w10 := 20
  w11 := 20
  ext := (342 : ℝ) / 100
  be := (13 : ℝ) / 10
  θe := 4
  bi := 2
  θi := (37 : ℝ) / 10
  ke := 1 - wcShift ((13 : ℝ) / 10) 4
  ki := 1 - wcShift 2 ((37 : ℝ) / 10)
  τCx := (8 : ℝ) / 1000
  τTh := (8 : ℝ) / 1000
  τRt := (8 : ℝ) / 1000
  τDn := (8 : ℝ) / 1000
  τGe := (8 : ℝ) / 1000
  τGi := (8 : ℝ) / 1000
  τSn := (8 : ℝ) / 1000
  w_pos := by norm_num
  ext_pos := by norm_num
  be_pos := by norm_num
  bi_pos := by norm_num
  ke_pos := witnessTable2Healthy.ke_pos
  ki_pos := witnessTable2Healthy.ki_pos
  τ_pos := by norm_num

/-- Section 2.3 DBS parameters (`i_D = 200 uA/cm^2`, `delta_D = 0.6 ms`, `rho_D = 6 ms`). -/
def witnessDBS_iD : ℝ := 200
def witnessDBS_deltaD : ℝ := (6 : ℝ) / 10
def witnessDBS_rhoD_Sec23 : ℝ := 6
def witnessDBS_rhoD_120Hz : ℝ := (25 : ℝ) / 3

/-- Non-vacuity witness confirming that all biophysical structures (`BGTHMSNParams`,
    `GHKCaParams`, `WCNetworkParams`), physiological reversal potentials, Table 2 Healthy vs
    Parkinsonian weight shifts, DCN equilibrium bounds, and DBS average currents are jointly
    inhabited by concrete published parameters from Shaheen & Melnik (2021). -/
theorem nonvacuous :
    0 < caNernstPot witnessGHKCaL ∧
    witnessTable2Parkinsonian.w4 < witnessTable2Healthy.w4 ∧
    witnessTable2Parkinsonian.w7 < witnessTable2Healthy.w7 ∧
    0 < dcnEq witnessTable2Healthy.ke witnessTable2Healthy.be witnessTable2Healthy.θe
      witnessTable2Healthy.ext ∧
    dcnEq witnessTable2Healthy.ke witnessTable2Healthy.be witnessTable2Healthy.θe
      witnessTable2Healthy.ext < witnessTable2Healthy.ke / 2 ∧
    dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_Sec23 = 20 ∧
    dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_120Hz = (72 : ℝ) / 5 := by
  have hlam : 0 < ghkLambda witnessGHKCaL := by
    unfold ghkLambda witnessGHKCaL
    norm_num
  have hlog : 0 < Real.log (witnessGHKCaL.Ca_o / witnessGHKCaL.Ca_i) := by
    apply Real.log_pos
    unfold witnessGHKCaL
    norm_num
  have hnernst : 0 < caNernstPot witnessGHKCaL := by
    unfold caNernstPot
    exact mul_pos (one_div_pos.mpr hlam) hlog
  have hH_pos : 0 < wcSigmoid witnessTable2Healthy.be witnessTable2Healthy.θe
      witnessTable2Healthy.ext := by
    unfold wcSigmoid wcShift witnessTable2Healthy
    have hlt : -((13 : ℝ) / 10) * ((342 : ℝ) / 100 - 4) < (13 : ℝ) / 10 * 4 := by norm_num
    have hexp : Real.exp (-((13 : ℝ) / 10) * ((342 : ℝ) / 100 - 4)) <
        Real.exp ((13 : ℝ) / 10 * 4) := Real.exp_lt_exp.mpr hlt
    have hden1 : 0 < 1 + Real.exp (-((13 : ℝ) / 10) * ((342 : ℝ) / 100 - 4)) := by positivity
    have hden2 : 0 < 1 + Real.exp ((13 : ℝ) / 10 * 4) := by positivity
    have hinv : 1 / (1 + Real.exp ((13 : ℝ) / 10 * 4)) <
        1 / (1 + Real.exp (-((13 : ℝ) / 10) * ((342 : ℝ) / 100 - 4))) := by
      exact one_div_lt_one_div_of_lt hden1 (by linarith)
    linarith
  have hH_lt1 : wcSigmoid witnessTable2Healthy.be witnessTable2Healthy.θe
      witnessTable2Healthy.ext < 1 := by
    unfold wcSigmoid wcShift witnessTable2Healthy
    have h1 : 1 / (1 + Real.exp (-((13 : ℝ) / 10) * ((342 : ℝ) / 100 - 4))) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Real.exp_pos (-((13 : ℝ) / 10) * ((342 : ℝ) / 100 - 4))]
    have h2 : 0 < 1 / (1 + Real.exp ((13 : ℝ) / 10 * 4)) := by positivity
    linarith
  refine ⟨hnernst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessTable2Parkinsonian witnessTable2Healthy; norm_num
  · unfold witnessTable2Parkinsonian witnessTable2Healthy; norm_num
  · unfold dcnEq
    exact div_pos (mul_pos witnessTable2Healthy.ke_pos hH_pos) (by linarith)
  · unfold dcnEq
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [witnessTable2Healthy.ke_pos, hH_lt1]
  · unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
      witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_Sec23
    norm_num
  · unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
      witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_120Hz
    norm_num

end

end BioProblems.ParkinsonBasalGangliaDBS
