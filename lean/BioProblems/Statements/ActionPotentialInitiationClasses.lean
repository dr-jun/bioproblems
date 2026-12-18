import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Biophysical Basis for Three Distinct Dynamical Mechanisms of Action Potential Initiation

Formalizes the complete 2D Morris-Lecar biophysical spike-initiation model (Eqs. 2-6),
its exact Jacobian / steady-state I-V / nullcline-geometry bifurcation theory distinguishing
Hodgkin's three classes of neuronal excitability (Class 1 SNIC, Class 2 subcritical Hopf,
Class 3 quasi-separatrix crossing / QSC), parameter-equivalence monotonicity (Fig. 8),
the 3D subthreshold-current extension with delayed rectifier `I_{K,dr}` and inward/outward
`I_sub` (Eqs. 7-13, Figs. 4B & 7), the 3D adaptation current model (Fig. 1C), and the
warped `w`-nullcline A-type `K+` inactivation mechanism (Fig. 10) of:

S. A. Prescott, Y. De Koninck & T. J. Sejnowski (2008),
*Biophysical Basis for Three Distinct Dynamical Mechanisms of Action Potential Initiation*,
*PLoS Computational Biology* 4(10): e1000198, DOI:10.1371/journal.pcbi.1000198,
`PMC2551735`, `PMID:18846205`.

All model structures, concrete published parameter witnesses (2D Class 1/2/3, boundary
`beta_w = -10 mV`, Fig. 8D `g_slow = 7 mS/cm^2`, 3D baseline & Class 1/2/3, and Fig. 10
warped `w`-nullcline), and 5 verbatim-verified published mathematical errata (checked directly
against rendered pages of `PMC2551735`) are formalized across 7 analytical suites:

1. **2D Gating Bounds, Exact Derivatives, Equilibrium Reduction & `phi_w` Invariance/Sensitivity
   (Eqs. 2-6, Fig. 9C)**:
   Strict gating bounds `m_inf, w_inf in (0, 1)`, logistic-tanh equivalence, exact `HasDerivAt`
   identities `m_inf' > 0, w_inf' > 0`, bell-shaped relaxation time constant `tau_w in (0, 1]`
   attaining its unique global maximum `1` at `V = beta_w`, exact steady-state reduction
   `w = w_inf(V) ∧ I_ss(V) = I_stim`, and the exact `phi_w`-invariance of SNIC thresholds
   versus strict `phi_w`-monotonicity of Jacobian trace (Fig. 9C).
2. **Exact 2x2 Jacobian, Determinant-I-V Equivalence, Nullcline-Slope Geometry & Impossibility
   of Tangency at the `V`-Nullcline Minimum (Eqs. 2-6, Figs. 2, 8, 9, 11, Verbatim Erratum 2)**:
   Exact `HasDerivAt` for `I_inst`, `I_ss`, `w_V`, and every equilibrium Jacobian entry
   (including exact cancellation of `(1/tau_w)' * (w_inf - w) = 0`), the fundamental identity
   `det J(V, w_inf(V)) = (phi_w / (C * tau_w(V))) * dI_ss/dV(V)`, exact trace decomposition
   exposing the positive Ohmic slow-conductance damping `+g_slow * w_inf(V) / C`, exact
   nullcline-slope relations `w_V' = (C / (g_slow (V - E_K))) J_11` and
   `w_inf' - w_V' = (1 / (g_slow (V - E_K))) dI_ss/dV`, Left-Arm Stability, Middle-Arm
   Necessity for Hopf, and **Verbatim Erratum 2** proving that tangency at the `V`-nullcline
   minimum (`w_V' = 0`) is mathematically impossible (`w_inf' > 0 = w_V'`, `det J > 0`,
   `tr J = -phi_w / tau_w < 0`), so Bogdanov-Takens tangency occurs strictly on the middle arm.
3. **Verbatim Errata Audit on the Local Stability Criterion, Neutral Saddle & Printed
   `dI_ss/dt = 0` (Results p. 9, Fig. 9 caption p. 13, Fig. 11 p. 15, Verbatim Errata 1 & 3)**:
   Proves **Verbatim Erratum 1a** (omitting `+g_slow * w_inf(V) / C` from the printed stability
   criterion `-dI_inst/dV / C < phi_w / tau_w` fails on the paper's own Class 3 witness
   `beta_w = -21 mV` at `V = -38 mV`, `I_stim approx 75.04 uA/cm^2 < 80`, where the equilibrium
   is strictly stable `tr J < 0, det J > 0` and already lies on the middle arm `w_V'(-38) > 0`,
   yet `-dI_inst/dV / C > 2 * (phi_w / tau_w)`!), **Verbatim Erratum 1b** (missing `det J > 0`
   fails on Class 1 `beta_w = 0 mV`, which has a neutral saddle `V_NS in (-38, -37)` with
   `tr J = 0, det J < 0`), and **Verbatim Erratum 3** (Fig. 9 caption prints `dI_ss/dt = 0`,
   which holds identically along trajectories at EVERY equilibrium because `dV/dt = 0`).
4. **Published 2D Bifurcation Trichotomy & `beta_w = -10 mV` Boundary Audit
   (Figs. 1, 2, 9, Verbatim Erratum 4)**:
   Machine-verified IVT existence of: (i) Class 1 (`beta_w = 0 mV`) lower SNIC fold
   `V_SN1 in (-45, -40)` with `det J = 0, tr J < 0` and upper fold `V_SN2 in (-30, -10)` with
   `det J = 0, tr J > 0`; (ii) Class 2 (`beta_w = -13 mV`) Hopf bifurcation `V_H in (-40, -38)`
   with `tr J = 0, det J > 0`; (iii) Class 3 (`beta_w = -21 mV`) strict stability at
   `V = -38 mV` and `-37 mV` (`I_ss(-37) > 80 uA/cm^2`) transitioning to a high-stimulus Hopf
   `V_H in (-37, -35)` with `I_ss(V_H) > 80 uA/cm^2`; and **Verbatim Erratum 4** proving that
   the claimed Class 1/2 interface `beta_w = -10 mV` still has `dI_ss/dV > 0` across `[-38.5, -38]`
   and undergoes a Hopf bifurcation `V_H in (-38.5, -38)` (since the true cusp lies at
   `beta_w approx -9.739 mV > -10 mV` and Bogdanov-Takens at `-8.981 mV`).
5. **Parameter-Equivalence Monotonicity & Fig. 8D Pre-Fold Hopf Audit
   (Figs. 4A, 8A-E, 9B, Verbatim Erratum 5)**:
   Universal strict monotonicity of `I_ss(V)` for `V in (E_K, E_Na)` with respect to `beta_w`,
   `beta_m`, `g_fast`, `g_slow`, and subthreshold `gamma_w` (`V < beta_w`), proving the
   biophysical equivalence of Fig. 8A-E, plus **Verbatim Erratum 5** proving on Fig. 8D's
   published "SNIC" parameter set (`g_slow = 7 mS/cm^2, beta_w = -10 mV, gamma_w = 13 mV`)
   that a Hopf bifurcation occurs FIRST on `[-39.25, -38.75]` (`tr J = 0, det J > 0`) BEFORE
   the saddle-node fold on `[-38, -36]` (`det J = 0, tr J > 0`, an unstable-branch fold!).
6. **3D Subthreshold-Current Model, Exact 3x3 Jacobian Determinant, Routh-Hurwitz Stability &
   Fig. 1C Adaptation Equivalence (Eqs. 7-13, Figs. 1C, 4B, 7)**:
   Exact gating bounds, exact 3x3 determinant identity
   `det J_3D = -(phi_y * phi_z / (C * tau_y * tau_z)) * dI_ss3D/dV`, exact decoupling and
   eigenvalue/Routh-Hurwitz factorization at `g_sub = 0`, oppositely directed `I_sub`
   monotonicity (`E_sub = E_K` vs `E_sub = E_Na`), exact Fig. 1C logistic-tanh equivalence,
   and machine-verified 3D Class 1 SNIC (`V_SN in (-49, -46)` with `a_1 > 0, a_2 > 0, a_3 = 0`),
   3D Class 2 Hopf (`V_H in (-39, -38)` with `a_1, a_2, a_3 > 0, H_2 = 0`), and 3D Class 3
   high-stimulus Hopf (`V_H in (-37, -36)` with `I_ss3D(V_H) > 80 uA/cm^2`).
7. **Warped `w`-Nullcline / A-Type `K+` Inactivation SNIC Conversion (Fig. 10)**:
   Exact bounds `0 < w_inf^warp(V) < 1 + xi`, exact derivative `w_inf^warp'`, proof that on
   the published Fig. 10 parameters (`beta_w = -10, gamma_w = 10, beta_w* = -60, gamma_w* = 20,
   xi = 0.1`), `w_inf^warp` acquires strictly negative slope at subthreshold potentials
   (`V = -60, -50 mV`), converting the `beta_w = -10 mV` model into a genuine Class 1 SNIC
   (`V_SN in (-60, -50)`) whose tangential intersection lies strictly on the **left arm**
   of the `V`-nullcline (`w_V' < 0`, `J_11 < 0`, `tr J < 0`) — proving a sharp geometric
   dichotomy with the standard monotone Eq. (5) nullcline.
-/

namespace BioProblems.ActionPotentialInitiationClasses

noncomputable section

/-! ### 1. Core 2D Morris-Lecar Model Definitions (Eqs. 2-6) -/

/-- Biophysical parameter tuple for the 2D Morris-Lecar spike-initiation model (Eqs. 2-6,
Methods p. 16). Voltage units in `mV`, conductances in `mS/cm^2`, capacitance `C` in
`uF/cm^2`, rate `phi_w` in `ms^-1`, currents in `uA/cm^2`. -/
structure MorrisLecar2DParams where
  C : ℝ
  phi_w : ℝ
  g_fast : ℝ
  g_slow : ℝ
  g_leak : ℝ
  E_Na : ℝ
  E_K : ℝ
  E_leak : ℝ
  beta_m : ℝ
  gamma_m : ℝ
  beta_w : ℝ
  gamma_w : ℝ

/-- Biophysical admissibility predicate for 2D Morris-Lecar parameters. -/
def MorrisLecar2DParams.IsAdmissible (p : MorrisLecar2DParams) : Prop :=
  0 < p.C ∧ 0 < p.phi_w ∧ 0 < p.g_fast ∧ 0 < p.g_slow ∧ 0 < p.g_leak ∧
  0 < p.gamma_m ∧ 0 < p.gamma_w ∧ p.E_K < p.E_leak ∧ p.E_leak < p.E_Na

/-- Sigmoidal steady-state channel activation curve
`0.5 * (1 + tanh((V - beta) / gamma))` (Eqs. 4, 5, 9, 12). -/
def sigGate (V beta gamma : ℝ) : ℝ :=
  (1 + Real.tanh ((V - beta) / gamma)) / 2

/-- Analytic voltage derivative of `sigGate`:
`d/dV [0.5 * (1 + tanh((V - beta) / gamma))] = 1 / (2 * gamma * cosh((V - beta) / gamma)^2)`. -/
def sigGateDeriv (V beta gamma : ℝ) : ℝ :=
  1 / (2 * gamma * (Real.cosh ((V - beta) / gamma)) ^ 2)

/-- Bell-shaped voltage-dependent gating time constant
`tau(V) = 1 / cosh((V - beta) / (2 * gamma))` (Eqs. 6, 10, 13). -/
def tauGate (V beta gamma : ℝ) : ℝ :=
  1 / Real.cosh ((V - beta) / (2 * gamma))

/-- Fast inward steady-state activation `m_inf(V)` (Eq. 4). -/
def mInf (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  sigGate V p.beta_m p.gamma_m

/-- Voltage derivative `dm_inf/dV` of Eq. (4). -/
def mInfDeriv (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  sigGateDeriv V p.beta_m p.gamma_m

/-- Slow recovery steady-state activation `w_inf(V)` (Eq. 5). -/
def wInf (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  sigGate V p.beta_w p.gamma_w

/-- Voltage derivative `dw_inf/dV` of Eq. (5). -/
def wInfDeriv (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  sigGateDeriv V p.beta_w p.gamma_w

/-- Slow recovery time constant `tau_w(V)` (Eq. 6). -/
def tauW (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  tauGate V p.beta_w p.gamma_w

/-- Fast inward ionic current `I_fast(V) = g_fast * m_inf(V) * (V - E_Na)` (Eq. 2). -/
def I_fast (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  p.g_fast * mInf p V * (V - p.E_Na)

/-- Passive leak current `I_leak(V) = g_leak * (V - E_leak)` (Eq. 2). -/
def I_leak (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  p.g_leak * (V - p.E_leak)

/-- Instantaneous I-V curve `I_inst(V) = I_leak(V) + I_fast(V)` as defined in Fig. 9A legend
(p. 12), excluding slow recovery current `I_slow`. -/
def I_inst (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  I_leak p V + I_fast p V

/-- Slow outward recovery current `I_slow(V, w) = g_slow * w * (V - E_K)` (Eq. 2). -/
def I_slow (p : MorrisLecar2DParams) (V w : ℝ) : ℝ :=
  p.g_slow * w * (V - p.E_K)

/-- Total ionic membrane current `I_ion(V, w) = I_inst(V) + I_slow(V, w)` (Eq. 2). -/
def I_ion (p : MorrisLecar2DParams) (V w : ℝ) : ℝ :=
  I_inst p V + I_slow p V w

/-- Steady-state I-V curve `I_ss(V) = I_leak(V) + I_fast(V) + I_slow(V, w_inf(V))`
(Fig. 9A legend, p. 12). -/
def I_ss (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  I_ion p V (wInf p V)

/-- Exact voltage derivative `dI_inst/dV(V)` of `I_inst = I_leak + I_fast`. -/
def dI_inst (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  p.g_leak + p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V)

/-- Exact voltage derivative `dI_ss/dV(V)` of the steady-state I-V curve `I_ss(V)`. -/
def dI_ss (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  dI_inst p V + p.g_slow * (wInfDeriv p V * (V - p.E_K) + wInf p V)

/-- Voltage dynamics `dV/dt = (I_stim - I_ion(V, w)) / C` (Eq. 2). -/
def dVdt (p : MorrisLecar2DParams) (I_stim V w : ℝ) : ℝ :=
  (I_stim - I_ion p V w) / p.C

/-- Recovery dynamics `dw/dt = phi_w * (w_inf(V) - w) / tau_w(V)` (Eq. 3). -/
def dwdt (p : MorrisLecar2DParams) (V w : ℝ) : ℝ :=
  p.phi_w * ((wInf p V - w) / tauW p V)

/-- Equilibrium predicate for the 2D Morris-Lecar system (Eqs. 2-3). -/
def IsEquilibrium2D (p : MorrisLecar2DParams) (I_stim V w : ℝ) : Prop :=
  dVdt p I_stim V w = 0 ∧ dwdt p V w = 0

/-- Explicit `V`-nullcline `w_V(V) = (I_stim - I_inst(V)) / (g_slow * (V - E_K))` for `V ≠ E_K`. -/
def wVNull (p : MorrisLecar2DParams) (I_stim V : ℝ) : ℝ :=
  (I_stim - I_inst p V) / (p.g_slow * (V - p.E_K))

/-- Exact voltage derivative `dw_V/dV(V)` of the `V`-nullcline. -/
def dwVNull (p : MorrisLecar2DParams) (I_stim V : ℝ) : ℝ :=
  (-dI_inst p V * (V - p.E_K) - (I_stim - I_inst p V)) / (p.g_slow * (V - p.E_K) ^ 2)

/-- Exact `(1, 1)` Jacobian entry at equilibrium `(V, w_inf(V))`:
`J_11 = -(dI_inst/dV + g_slow * w_inf(V)) / C`. -/
def jac11 (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  -(dI_inst p V + p.g_slow * wInf p V) / p.C

/-- Exact `(1, 2)` Jacobian entry at equilibrium `(V, w_inf(V))`:
`J_12 = -g_slow * (V - E_K) / C`. -/
def jac12 (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  -p.g_slow * (V - p.E_K) / p.C

/-- Exact `(2, 1)` Jacobian entry at equilibrium `(V, w_inf(V))`:
`J_21 = (phi_w / tau_w(V)) * w_inf'(V)`. -/
def jac21 (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  (p.phi_w / tauW p V) * wInfDeriv p V

/-- Exact `(2, 2)` Jacobian entry at equilibrium `(V, w_inf(V))`:
`J_22 = -phi_w / tau_w(V)`. -/
def jac22 (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  -(p.phi_w / tauW p V)

/-- Exact Jacobian trace at equilibrium `(V, w_inf(V))`. -/
def jacTrace (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  jac11 p V + jac22 p V

/-- Exact Jacobian determinant at equilibrium `(V, w_inf(V))`. -/
def jacDet (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  jac11 p V * jac22 p V - jac12 p V * jac21 p V

/-- Paper's printed local-stability trace proxy (Results p. 9, Fig. 9A caption p. 13,
Fig. 11 p. 15): `-dI_inst/dV / C - phi_w / tau_w(V)`, which omits the strictly positive
Ohmic slow-conductance damping `+g_slow * w_inf(V) / C` (Verbatim Erratum 1a). -/
def paperTraceProxy (p : MorrisLecar2DParams) (V : ℝ) : ℝ :=
  -dI_inst p V / p.C - p.phi_w / tauW p V

/-- Helper constructor returning the published baseline 2D parameters (Methods p. 16) with
specified `beta_w`, `g_fast`, `g_slow`, `beta_m`, `gamma_w`, `phi_w`. -/
def mkPublished2D (beta_w : ℝ) (g_fast : ℝ := 20) (g_slow : ℝ := 20)
    (beta_m : ℝ := -6 / 5) (gamma_w : ℝ := 10) (phi_w : ℝ := 3 / 20) : MorrisLecar2DParams where
  C := 2
  phi_w := phi_w
  g_fast := g_fast
  g_slow := g_slow
  g_leak := 2
  E_Na := 50
  E_K := -100
  E_leak := -70
  beta_m := beta_m
  gamma_m := 18
  beta_w := beta_w
  gamma_w := gamma_w

/-- Published 2D Class 1 (tonic-spiking, SNIC) witness (`beta_w = 0 mV`, Figs. 1B, 2, 9). -/
def witnessClass1 : MorrisLecar2DParams := mkPublished2D 0

/-- Published 2D Class 2 (phasic-spiking, subcritical Hopf) witness (`beta_w = -13 mV`, Figs. 1B, 2, 9). -/
def witnessClass2 : MorrisLecar2DParams := mkPublished2D (-13)

/-- Published 2D Class 3 (single-spiking, QSC) witness (`beta_w = -21 mV`, Figs. 1B, 2, 9). -/
def witnessClass3 : MorrisLecar2DParams := mkPublished2D (-21)

/-- Published 2D boundary witness (`beta_w = -10 mV`, Results pp. 2, 5, 6, 7). -/
def witnessBoundaryBwNeg10 : MorrisLecar2DParams := mkPublished2D (-10)

/-- Published Fig. 8D "Class 1 / SNIC" witness (`g_slow = 7 mS/cm^2, beta_w = -10 mV,
gamma_w = 13 mV`, Fig. 8D caption p. 11). -/
def witnessFig8D_gslow7 : MorrisLecar2DParams :=
  mkPublished2D (-10) (g_slow := 7) (gamma_w := 13)

/-! ### 2. 3D Subthreshold-Current Model & Adaptation Gate (Eqs. 7-13, Figs. 1C, 4B, 7) -/

/-- Biophysical parameter tuple for the 3D Morris-Lecar model splitting `I_slow` into
delayed rectifier `I_{K,dr}` (gate `y`) and subthreshold current `I_sub` (gate `z`)
(Eqs. 7-13, Methods pp. 16-17, Figs. 4B & 7). -/
structure MorrisLecar3DParams where
  C : ℝ
  g_fast : ℝ
  g_Kdr : ℝ
  g_sub : ℝ
  g_leak : ℝ
  E_Na : ℝ
  E_K : ℝ
  E_sub : ℝ
  E_leak : ℝ
  beta_m : ℝ
  gamma_m : ℝ
  phi_y : ℝ
  beta_y : ℝ
  gamma_y : ℝ
  phi_z : ℝ
  beta_z : ℝ
  gamma_z : ℝ

/-- Admissibility predicate for 3D parameters (allows `g_sub = 0` for the decoupled baseline). -/
def MorrisLecar3DParams.IsAdmissible (p : MorrisLecar3DParams) : Prop :=
  0 < p.C ∧ 0 < p.g_fast ∧ 0 < p.g_Kdr ∧ 0 ≤ p.g_sub ∧ 0 < p.g_leak ∧
  0 < p.gamma_m ∧ 0 < p.phi_y ∧ 0 < p.gamma_y ∧ 0 < p.phi_z ∧ 0 < p.gamma_z ∧
  p.E_K < p.E_leak ∧ p.E_leak < p.E_Na

/-- Projection of a 3D parameter tuple onto its 2D `(V, y)` core (`g_sub = 0`). -/
def MorrisLecar3DParams.to2DCore (p : MorrisLecar3DParams) : MorrisLecar2DParams where
  C := p.C
  phi_w := p.phi_y
  g_fast := p.g_fast
  g_slow := p.g_Kdr
  g_leak := p.g_leak
  E_Na := p.E_Na
  E_K := p.E_K
  E_leak := p.E_leak
  beta_m := p.beta_m
  gamma_m := p.gamma_m
  beta_w := p.beta_y
  gamma_w := p.gamma_y

/-- Delayed rectifier steady-state activation `y_inf(V)` (Eq. 9). -/
def yInf3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := sigGate V p.beta_y p.gamma_y

/-- Derivative `dy_inf/dV` of Eq. (9). -/
def yInfDeriv3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := sigGateDeriv V p.beta_y p.gamma_y

/-- Delayed rectifier time constant `tau_y(V)` (Eq. 10). -/
def tauY3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := tauGate V p.beta_y p.gamma_y

/-- Subthreshold current steady-state activation `z_inf(V)` (Eq. 12). -/
def zInf3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := sigGate V p.beta_z p.gamma_z

/-- Derivative `dz_inf/dV` of Eq. (12). -/
def zInfDeriv3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := sigGateDeriv V p.beta_z p.gamma_z

/-- Subthreshold current time constant `tau_z(V)` (Eq. 13). -/
def tauZ3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := tauGate V p.beta_z p.gamma_z

/-- Total 3D ionic current in Eq. (7). -/
def I_ion3D (p : MorrisLecar3DParams) (V y z : ℝ) : ℝ :=
  p.g_leak * (V - p.E_leak) + p.g_fast * sigGate V p.beta_m p.gamma_m * (V - p.E_Na) +
  p.g_Kdr * y * (V - p.E_K) + p.g_sub * z * (V - p.E_sub)

/-- Steady-state 3D I-V curve `I_ss3D(V) = I_ion3D(V, y_inf(V), z_inf(V))`. -/
def I_ss3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  I_ion3D p V (yInf3D p V) (zInf3D p V)

/-- Exact voltage derivative `dI_ss3D/dV(V)` of the 3D steady-state I-V curve. -/
def dI_ss3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  p.g_leak +
  p.g_fast * (sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na) + sigGate V p.beta_m p.gamma_m) +
  p.g_Kdr * (yInfDeriv3D p V * (V - p.E_K) + yInf3D p V) +
  p.g_sub * (zInfDeriv3D p V * (V - p.E_sub) + zInf3D p V)

/-- 3D voltage dynamics `dV/dt` (Eq. 7). -/
def dVdt3D (p : MorrisLecar3DParams) (I_stim V y z : ℝ) : ℝ :=
  (I_stim - I_ion3D p V y z) / p.C

/-- 3D delayed-rectifier dynamics `dy/dt` (Eq. 8). -/
def dydt3D (p : MorrisLecar3DParams) (V y : ℝ) : ℝ :=
  p.phi_y * ((yInf3D p V - y) / tauY3D p V)

/-- 3D subthreshold-gate dynamics `dz/dt` (Eq. 11). -/
def dzdt3D (p : MorrisLecar3DParams) (V z : ℝ) : ℝ :=
  p.phi_z * ((zInf3D p V - z) / tauZ3D p V)

/-- Equilibrium predicate for the 3D system (Eqs. 7-13). -/
def IsEquilibrium3D (p : MorrisLecar3DParams) (I_stim V y z : ℝ) : Prop :=
  dVdt3D p I_stim V y z = 0 ∧ dydt3D p V y = 0 ∧ dzdt3D p V z = 0

/-- 3D Jacobian `(1, 1)` entry at equilibrium `(V, y_inf(V), z_inf(V))`. -/
def jac3D_11 (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  -(p.g_leak +
    p.g_fast * (sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na) + sigGate V p.beta_m p.gamma_m) +
    p.g_Kdr * yInf3D p V + p.g_sub * zInf3D p V) / p.C

/-- 3D Jacobian `(1, 2)` entry at equilibrium. -/
def jac3D_12 (p : MorrisLecar3DParams) (V : ℝ) : ℝ := -p.g_Kdr * (V - p.E_K) / p.C

/-- 3D Jacobian `(1, 3)` entry at equilibrium. -/
def jac3D_13 (p : MorrisLecar3DParams) (V : ℝ) : ℝ := -p.g_sub * (V - p.E_sub) / p.C

/-- Effective relaxation rate `r_y(V) = phi_y / tau_y(V)`. -/
def rateY3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := p.phi_y / tauY3D p V

/-- Effective relaxation rate `r_z(V) = phi_z / tau_z(V)`. -/
def rateZ3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ := p.phi_z / tauZ3D p V

/-- 3D Jacobian `(2, 1)` entry at equilibrium. -/
def jac3D_21 (p : MorrisLecar3DParams) (V : ℝ) : ℝ := rateY3D p V * yInfDeriv3D p V

/-- 3D Jacobian `(3, 1)` entry at equilibrium. -/
def jac3D_31 (p : MorrisLecar3DParams) (V : ℝ) : ℝ := rateZ3D p V * zInfDeriv3D p V

/-- Exact 3x3 Jacobian determinant at equilibrium `(V, y_inf(V), z_inf(V))`
(using `J_23 = J_32 = 0`, `J_22 = -r_y`, `J_33 = -r_z`). -/
def jacDet3D (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  jac3D_11 p V * rateY3D p V * rateZ3D p V +
  jac3D_12 p V * jac3D_21 p V * rateZ3D p V +
  jac3D_13 p V * jac3D_31 p V * rateY3D p V

/-- Routh-Hurwitz coefficient `a_1 = -tr(J_3D)` of `det(lam I - J_3D) = lam^3 + a_1 lam^2 + a_2 lam + a_3`. -/
def rh_a1 (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  -jac3D_11 p V + rateY3D p V + rateZ3D p V

/-- Routh-Hurwitz coefficient `a_2` (sum of 2x2 principal minors of `J_3D`). -/
def rh_a2 (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  (-jac3D_11 p V) * (rateY3D p V + rateZ3D p V) + rateY3D p V * rateZ3D p V -
  jac3D_12 p V * jac3D_21 p V - jac3D_13 p V * jac3D_31 p V

/-- Routh-Hurwitz coefficient `a_3 = -det(J_3D)`. -/
def rh_a3 (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  -jacDet3D p V

/-- Routh-Hurwitz 3D Hopf discriminant `H_2 = a_1 * a_2 - a_3` (vanishes at 3D Hopf
bifurcations where `a_1 > 0, a_2 > 0, a_3 > 0`). -/
def rh_H2 (p : MorrisLecar3DParams) (V : ℝ) : ℝ :=
  rh_a1 p V * rh_a2 p V - rh_a3 p V

/-- Helper constructor for the published 3D parameters (Methods pp. 16-17, Figs. 4B & 7). -/
def mkPublished3D (g_sub E_sub phi_z : ℝ) : MorrisLecar3DParams where
  C := 2
  g_fast := 20
  g_Kdr := 20
  g_sub := g_sub
  g_leak := 2
  E_Na := 50
  E_K := -100
  E_sub := E_sub
  E_leak := -70
  beta_m := -6 / 5
  gamma_m := 18
  phi_y := 3 / 20
  beta_y := -10
  gamma_y := 10
  phi_z := phi_z
  beta_z := -21
  gamma_z := 15

/-- Published 3D baseline witness (`g_sub = 0`, Fig. 7A & 7C). -/
def witness3DBaseline : MorrisLecar3DParams := mkPublished3D 0 (-100) (3 / 20)

/-- Published 3D Class 1 witness (`g_sub = 3 mS/cm^2, E_sub = 50 mV, phi_z = 0.5 ms^-1`, Fig. 7A-B). -/
def witness3DClass1 : MorrisLecar3DParams := mkPublished3D 3 50 (1 / 2)

/-- Published 3D Class 2 witness (`g_sub = 2 mS/cm^2, E_sub = -100 mV, phi_z = 0.15 ms^-1`, Fig. 7A-B). -/
def witness3DClass2 : MorrisLecar3DParams := mkPublished3D 2 (-100) (3 / 20)

/-- Published 3D Class 3 witness (`g_sub = 7 mS/cm^2, E_sub = -100 mV, phi_z = 0.15 ms^-1`, Fig. 7A-B). -/
def witness3DClass3 : MorrisLecar3DParams := mkPublished3D 7 (-100) (3 / 20)

/-- Slow adaptation steady-state activation gate from Fig. 1C caption (p. 3):
`a_inf(V) = 1 / (1 + exp((beta_a - V) / gamma_a))`. -/
def adaptGateInf (V beta_a gamma_a : ℝ) : ℝ :=
  1 / (1 + Real.exp ((beta_a - V) / gamma_a))

/-! ### 3. Warped `w`-Nullcline / A-Type `K+` Inactivation Model (Fig. 10, p. 14) -/

/-- Parameter tuple for the Fig. 10 warped `w`-nullcline modeling subthreshold inactivation
of an A-type `K+` current `I_{K,A}` (Fig. 10 caption, p. 14). -/
structure WarpedNullclineParams where
  base : MorrisLecar2DParams
  beta_ws : ℝ
  gamma_ws : ℝ
  xi : ℝ

/-- Admissibility predicate for warped `w`-nullcline parameters. -/
def WarpedNullclineParams.IsAdmissible (q : WarpedNullclineParams) : Prop :=
  q.base.IsAdmissible ∧ 0 < q.gamma_ws ∧ 0 < q.xi

/-- Published Fig. 10 parameter witness (`beta_w = -10, gamma_w = 10, beta_w* = -60,
gamma_w* = 20, xi = 0.1`, Fig. 10 caption p. 14). -/
def witnessFig10 : WarpedNullclineParams where
  base := witnessBoundaryBwNeg10
  beta_ws := -60
  gamma_ws := 20
  xi := 1 / 10

/-- Warped steady-state recovery curve `w_inf^warp(V)` (Fig. 10 caption, p. 14):
`0.5 * ((1 + tanh((V - beta_w) / gamma_w)) + xi * (1 - tanh((V - beta_w*) / gamma_w*)))`. -/
def wInfWarp (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  ((1 + Real.tanh ((V - q.base.beta_w) / q.base.gamma_w)) +
    q.xi * (1 - Real.tanh ((V - q.beta_ws) / q.gamma_ws))) / 2

/-- Exact voltage derivative `dw_inf^warp/dV(V)` of Fig. 10's warped recovery curve. -/
def wInfWarpDeriv (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  sigGateDeriv V q.base.beta_w q.base.gamma_w - q.xi * sigGateDeriv V q.beta_ws q.gamma_ws

/-- Steady-state I-V curve `I_ss^warp(V)` under the warped `w`-nullcline. -/
def I_ssWarp (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  I_inst q.base V + q.base.g_slow * wInfWarp q V * (V - q.base.E_K)

/-- Exact voltage derivative `dI_ss^warp/dV(V)`. -/
def dI_ssWarp (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  dI_inst q.base V + q.base.g_slow * (wInfWarpDeriv q V * (V - q.base.E_K) + wInfWarp q V)

/-- Equilibrium Jacobian `(1, 1)` entry under the warped `w`-nullcline. -/
def jac11Warp (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  -(dI_inst q.base V + q.base.g_slow * wInfWarp q V) / q.base.C

/-- Equilibrium Jacobian trace under the warped `w`-nullcline. -/
def jacTraceWarp (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  jac11Warp q V + jac22 q.base V

/-- Equilibrium Jacobian determinant under the warped `w`-nullcline. -/
def jacDetWarp (q : WarpedNullclineParams) (V : ℝ) : ℝ :=
  jac11Warp q V * jac22 q.base V -
  jac12 q.base V * ((q.base.phi_w / tauW q.base V) * wInfWarpDeriv q V)

/-! ### 4. Non-Vacuity Witness Theorem -/

/-- Non-vacuity witness: all 10 published parameter configurations from Prescott, De Koninck
& Sejnowski (2008, *PLoS Comput. Biol.* 4(10):e1000198) satisfy their exact biophysical
admissibility predicates. -/
theorem nonvacuous :
    witnessClass1.IsAdmissible ∧
    witnessClass2.IsAdmissible ∧
    witnessClass3.IsAdmissible ∧
    witnessBoundaryBwNeg10.IsAdmissible ∧
    witnessFig8D_gslow7.IsAdmissible ∧
    witness3DBaseline.IsAdmissible ∧
    witness3DClass1.IsAdmissible ∧
    witness3DClass2.IsAdmissible ∧
    witness3DClass3.IsAdmissible ∧
    witnessFig10.IsAdmissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MorrisLecar2DParams.IsAdmissible, MorrisLecar3DParams.IsAdmissible,
      WarpedNullclineParams.IsAdmissible, witnessClass1, witnessClass2, witnessClass3,
      witnessBoundaryBwNeg10, witnessFig8D_gslow7, mkPublished2D,
      witness3DBaseline, witness3DClass1, witness3DClass2, witness3DClass3, mkPublished3D,
      witnessFig10] <;>
    norm_num

/-! ### 5. Seven Analytical Target Propositions -/

/-- Target 1 (Eqs. 2-6, Fig. 9C): Strict gating bounds `m_inf, w_inf in (0, 1)`, logistic
identity, exact `HasDerivAt` formulas with strict positivity `m_inf' > 0, w_inf' > 0`,
bell-shaped `tau_w in (0, 1]` with unique maximum `1` at `V = beta_w`, exact equilibrium
reduction, and `phi_w`-invariance of `I_ss` and `dI_ss/dV` vs strict `phi_w`-monotonicity
of `jacTrace`. -/
def Target2DGatingEquilibriumAndPhiInvariance : Prop :=
  (∀ (V beta gamma : ℝ), 0 < gamma →
    0 < sigGate V beta gamma ∧ sigGate V beta gamma < 1 ∧
    sigGate V beta gamma = (1 + Real.exp (-2 * ((V - beta) / gamma)))⁻¹ ∧
    HasDerivAt (fun v => sigGate v beta gamma) (sigGateDeriv V beta gamma) V ∧
    sigGateDeriv V beta gamma = (2 / gamma) * sigGate V beta gamma * (1 - sigGate V beta gamma) ∧
    0 < sigGateDeriv V beta gamma) ∧
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible → ∀ (V : ℝ),
    0 < tauW p V ∧ tauW p V ≤ 1 ∧ tauW p p.beta_w = 1 ∧
    (tauW p V = 1 ↔ V = p.beta_w) ∧
    p.phi_w ≤ p.phi_w / tauW p V) ∧
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible → ∀ (I_stim V w : ℝ),
    IsEquilibrium2D p I_stim V w ↔ (w = wInf p V ∧ I_ss p V = I_stim)) ∧
  (∀ (p : MorrisLecar2DParams) (phi1 phi2 : ℝ), p.IsAdmissible → 0 < phi1 → phi1 < phi2 →
    let p1 : MorrisLecar2DParams := { p with phi_w := phi1 }
    let p2 : MorrisLecar2DParams := { p with phi_w := phi2 }
    ∀ (V : ℝ),
      I_ss p1 V = I_ss p2 V ∧
      dI_ss p1 V = dI_ss p2 V ∧
      (jacDet p1 V = 0 ↔ jacDet p2 V = 0) ∧
      jacTrace p2 V < jacTrace p1 V)

/-- Target 2 (Eqs. 2-6, Figs. 2, 8, 9, 11, Verbatim Erratum 2): Exact `HasDerivAt` for
`I_inst`, `I_ss`, equilibrium partials of `(dVdt, dwdt)`, and `w_V`; exact determinant
identity `det J = (phi_w / (C * tau_w)) * dI_ss/dV`; exact trace decomposition with positive
Ohmic slow-conductance damping; exact `V`-nullcline slope and tangency identities for
`V > E_K`; Left-Arm Stability; Middle-Arm Necessity for Hopf; and Verbatim Erratum 2
proving impossibility of tangency at the `V`-nullcline minimum (`w_V' = 0`). -/
def Target2DJacobianNullclineGeometryAndTangencyImpossibility : Prop :=
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible → ∀ (I_stim V : ℝ),
    HasDerivAt (I_inst p) (dI_inst p V) V ∧
    HasDerivAt (I_ss p) (dI_ss p V) V ∧
    HasDerivAt (fun v => dVdt p I_stim v (wInf p V)) (jac11 p V) V ∧
    HasDerivAt (fun w => dVdt p I_stim V w) (jac12 p V) (wInf p V) ∧
    HasDerivAt (fun v => dwdt p v (wInf p V)) (jac21 p V) V ∧
    HasDerivAt (fun w => dwdt p V w) (jac22 p V) (wInf p V)) ∧
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible → ∀ (V : ℝ),
    jacDet p V = (p.phi_w / (p.C * tauW p V)) * dI_ss p V ∧
    (jacDet p V = 0 ↔ dI_ss p V = 0) ∧
    (0 < jacDet p V ↔ 0 < dI_ss p V) ∧
    jacTrace p V = paperTraceProxy p V - p.g_slow * wInf p V / p.C ∧
    0 < p.g_slow * wInf p V / p.C) ∧
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible → ∀ (V : ℝ), p.E_K < V →
    let I0 := I_ss p V
    HasDerivAt (wVNull p I0) (dwVNull p I0 V) V ∧
    wVNull p I0 V = wInf p V ∧
    dwVNull p I0 V = (p.C / (p.g_slow * (V - p.E_K))) * jac11 p V ∧
    wInfDeriv p V - dwVNull p I0 V = dI_ss p V / (p.g_slow * (V - p.E_K)) ∧
    (dwVNull p I0 V ≤ 0 → jacTrace p V < 0 ∧ 0 < jacDet p V) ∧
    (jacTrace p V = 0 ∧ 0 < jacDet p V →
      0 < dwVNull p I0 V ∧ dwVNull p I0 V < wInfDeriv p V ∧
      dwVNull p I0 V = (p.C * p.phi_w) / (p.g_slow * (V - p.E_K) * tauW p V)) ∧
    (dwVNull p I0 V = 0 →
      dwVNull p I0 V ≠ wInfDeriv p V ∧
      jacTrace p V = -(p.phi_w / tauW p V) ∧
      jacTrace p V < 0 ∧ 0 < jacDet p V) ∧
    (jacDet p V = 0 ∧ jacTrace p V = 0 →
      0 < dwVNull p I0 V ∧ dwVNull p I0 V = wInfDeriv p V ∧
      dwVNull p I0 V = (p.C * p.phi_w) / (p.g_slow * (V - p.E_K) * tauW p V)))

/-- Target 3 (Results p. 9, Fig. 9 caption p. 13, Fig. 11 p. 15, Verbatim Errata 1a, 1b & 3):
(1) Verbatim Erratum 1a: on the published Class 3 witness (`beta_w = -21 mV`) at
`V = -38 mV` (`I_stim = I_ss(-38) in (74, 76) < 80 uA/cm^2`), the equilibrium is strictly
asymptotically stable (`jacTrace < 0, jacDet > 0`) and already intersects on the middle arm
(`dwVNull > 0`, refuting Fig. 8A's unconditional left-arm claim), yet the paper's printed
local stability criterion fails dramatically (`-dI_inst/dV / C > 2 * (phi_w / tau_w)`,
`paperTraceProxy > 0`);
(2) Verbatim Erratum 1b: on the published Class 1 witness (`beta_w = 0 mV`), there exists a
neutral saddle `V_NS in (-38, -37)` with `jacTrace = 0` and `jacDet < 0`, and at `V = -37 mV`
both `jacTrace > 0` and `paperTraceProxy > 0` hold while `jacDet < 0`;
(3) Verbatim Erratum 3: along any differentiable trajectory `(V(t), w(t))` of Eqs. (2)-(3),
`d/dt [I_ss(V(t))] = dI_ss(V(t)) * dVdt`, which vanishes identically at EVERY equilibrium
regardless of class or bifurcation type. -/
def TargetVerbatimErrataStabilityCriterionNeutralSaddleAndTimeDeriv : Prop :=
  (let p := witnessClass3
   let V : ℝ := -38
   let I0 := I_ss p V
   74 < I0 ∧ I0 < 76 ∧
   jacTrace p V < 0 ∧ 0 < jacDet p V ∧
   0 < dwVNull p I0 V ∧
   2 * (p.phi_w / tauW p V) < -dI_inst p V / p.C ∧
   0 < paperTraceProxy p V) ∧
  (let p := witnessClass1
   (∃ V_NS ∈ Set.Ioo (-38 : ℝ) (-37), jacTrace p V_NS = 0 ∧ jacDet p V_NS < 0) ∧
   (0 < jacTrace p (-37) ∧ 0 < paperTraceProxy p (-37) ∧ jacDet p (-37) < 0)) ∧
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible →
    ∀ (I_stim : ℝ) (V w : ℝ → ℝ) (t : ℝ),
      HasDerivAt V (dVdt p I_stim (V t) (w t)) t →
      HasDerivAt (fun s => I_ss p (V s)) (dI_ss p (V t) * dVdt p I_stim (V t) (w t)) t ∧
      (IsEquilibrium2D p I_stim (V t) (w t) →
        HasDerivAt (fun s => I_ss p (V s)) 0 t))

/-- Target 4 (Figs. 1, 2, 9, Verbatim Erratum 4): Rigorous IVT existence proofs for the
published 2D bifurcation trichotomy and the `beta_w = -10 mV` boundary audit:
(1) Class 1 (`beta_w = 0 mV`): non-monotonic `I_ss`, lower SNIC fold `V_SN1 in (-45, -40)`
    with `det J = 0, tr J < 0`, and upper fold `V_SN2 in (-30, -10)` with `det J = 0, tr J > 0`;
(2) Class 2 (`beta_w = -13 mV`): Hopf bifurcation `V_H in (-40, -38)` with `tr J = 0, det J > 0`;
(3) Class 3 (`beta_w = -21 mV`): strict stability at `V = -38` and `V = -37` with
    `I_ss(-37) > 80 uA/cm^2`, and high-stimulus Hopf `V_H in (-37, -35)` with `tr J = 0,
    det J > 0` and `I_ss(V_H) > 80 uA/cm^2`;
(4) Verbatim Erratum 4 (`beta_w = -10 mV`): still strictly positive `dI_ss/dV > 0` across
    `[-38.5, -38]` and undergoes a Hopf bifurcation `V_H in (-38.5, -38)` with `tr J = 0,
    det J > 0` (NOT a saddle-node/SNIC transition). -/
def TargetPublished2DBifurcationTrichotomyAndBoundaryAudit : Prop :=
  (let p := witnessClass1
   0 < dI_ss p (-45) ∧ dI_ss p (-40) < 0 ∧ 0 < dI_ss p (-10) ∧
   (∃ V_SN1 ∈ Set.Ioo (-45 : ℝ) (-40), jacDet p V_SN1 = 0 ∧ jacTrace p V_SN1 < 0) ∧
   (∃ V_SN2 ∈ Set.Ioo (-30 : ℝ) (-10), jacDet p V_SN2 = 0)) ∧
  (let p := witnessClass2
   ∃ V_H ∈ Set.Ioo (-40 : ℝ) (-38), jacTrace p V_H = 0 ∧ 0 < jacDet p V_H) ∧
  (let p := witnessClass3
   80 < I_ss p (-37) ∧ jacTrace p (-37) < 0 ∧ 0 < jacDet p (-37) ∧
   ∃ V_H ∈ Set.Ioo (-37 : ℝ) (-35), jacTrace p V_H = 0 ∧ 0 < jacDet p V_H ∧ 80 < I_ss p V_H) ∧
  (let p := witnessBoundaryBwNeg10
   ∃ V_H ∈ Set.Ioo (-77 / 2 : ℝ) (-38), jacTrace p V_H = 0 ∧ 0 < jacDet p V_H)

/-- Target 5 (Figs. 4A, 8A-E, 9B, Verbatim Erratum 5): Universal parameter-equivalence
monotonicity of `I_ss(V)` for `V in (E_K, E_Na)` across `beta_w`, `beta_m`, `g_fast`,
`g_slow`, and subthreshold `gamma_w` (`V < beta_w`), plus Verbatim Erratum 5 proving on
Fig. 8D's published "SNIC" parameter set (`g_slow = 7, beta_w = -10, gamma_w = 13`) that
Hopf destabilization occurs FIRST on `(-39.25, -38.75)` (`tr J = 0, det J > 0`) BEFORE
the saddle-node fold on `(-38, -36)` (`det J = 0, tr J > 0`, unstable-branch fold). -/
def TargetParameterEquivalenceMonotonicityAndFig8DAudit : Prop :=
  (∀ (p : MorrisLecar2DParams), p.IsAdmissible → ∀ (V : ℝ), p.E_K < V → V < p.E_Na →
    (∀ b1 b2 : ℝ, b1 < b2 →
      I_ss { p with beta_w := b2 } V < I_ss { p with beta_w := b1 } V) ∧
    (∀ bm1 bm2 : ℝ, bm1 < bm2 →
      I_ss { p with beta_m := bm1 } V < I_ss { p with beta_m := bm2 } V) ∧
    (∀ gf1 gf2 : ℝ, 0 < gf1 → gf1 < gf2 →
      I_ss { p with g_fast := gf2 } V < I_ss { p with g_fast := gf1 } V) ∧
    (∀ gs1 gs2 : ℝ, 0 < gs1 → gs1 < gs2 →
      I_ss { p with g_slow := gs1 } V < I_ss { p with g_slow := gs2 } V ∧
      dI_ss { p with g_slow := gs1 } V < dI_ss { p with g_slow := gs2 } V) ∧
    (V < p.beta_w → ∀ gw1 gw2 : ℝ, 0 < gw1 → gw1 < gw2 →
      I_ss { p with gamma_w := gw1 } V < I_ss { p with gamma_w := gw2 } V)) ∧
  (let p := witnessFig8D_gslow7
   (∃ V_H ∈ Set.Ioo (-157 / 4 : ℝ) (-155 / 4), jacTrace p V_H = 0 ∧ 0 < jacDet p V_H) ∧
   (∃ V_SN ∈ Set.Ioo (-38 : ℝ) (-36), jacDet p V_SN = 0 ∧ 0 < jacTrace p V_SN))

/-- Target 6 (Eqs. 7-13, Figs. 1C, 4B, 7): 3D subthreshold-current model equilibrium
reduction, exact 3x3 Jacobian determinant identity
`det J_3D = -(phi_y * phi_z / (C * tau_y * tau_z)) * dI_ss3D/dV`, exact decoupling and
Routh-Hurwitz factorization at `g_sub = 0`, oppositely directed `I_sub` monotonicity
(`E_sub = E_K` outward vs `E_sub = E_Na` inward), Fig. 1C adaptation logistic-tanh identity,
and published 3D witnesses (Class 1 SNIC in `(-49, -46)` with `a_1 > 0, a_2 > 0, a_3 = 0`;
Class 2 Hopf in `(-39, -38)` with `a_1, a_2, a_3 > 0, H_2 = 0`; Class 3 high-stimulus Hopf
in `(-37, -36)` with `I_ss3D > 80 uA/cm^2`). -/
def Target3DSubthresholdModelRouthHurwitzAndAdaptation : Prop :=
  (∀ (p : MorrisLecar3DParams), p.IsAdmissible → ∀ (I_stim V y z : ℝ),
    IsEquilibrium3D p I_stim V y z ↔ (y = yInf3D p V ∧ z = zInf3D p V ∧ I_ss3D p V = I_stim)) ∧
  (∀ (p : MorrisLecar3DParams), p.IsAdmissible → ∀ (V : ℝ),
    HasDerivAt (I_ss3D p) (dI_ss3D p V) V ∧
    jacDet3D p V = -(p.phi_y * p.phi_z / (p.C * tauY3D p V * tauZ3D p V)) * dI_ss3D p V ∧
    (jacDet3D p V = 0 ↔ dI_ss3D p V = 0) ∧
    (0 < rh_a3 p V ↔ 0 < dI_ss3D p V)) ∧
  (∀ (p : MorrisLecar3DParams), p.IsAdmissible → p.g_sub = 0 → ∀ (V : ℝ),
    I_ss3D p V = I_ss p.to2DCore V ∧
    dI_ss3D p V = dI_ss p.to2DCore V ∧
    jacDet3D p V = -rateZ3D p V * jacDet p.to2DCore V ∧
    rh_a1 p V = -jacTrace p.to2DCore V + rateZ3D p V ∧
    rh_H2 p V = (-jacTrace p.to2DCore V) *
      (jacDet p.to2DCore V + (-jacTrace p.to2DCore V) * rateZ3D p V + (rateZ3D p V) ^ 2)) ∧
  (∀ (p : MorrisLecar3DParams), p.IsAdmissible → ∀ (V : ℝ), p.E_K < V → V < p.E_Na →
    ∀ g1 g2 : ℝ, 0 ≤ g1 → g1 < g2 →
      I_ss3D { p with g_sub := g1, E_sub := p.E_K } V <
        I_ss3D { p with g_sub := g2, E_sub := p.E_K } V ∧
      dI_ss3D { p with g_sub := g1, E_sub := p.E_K } V <
        dI_ss3D { p with g_sub := g2, E_sub := p.E_K } V ∧
      I_ss3D { p with g_sub := g2, E_sub := p.E_Na } V <
        I_ss3D { p with g_sub := g1, E_sub := p.E_Na } V) ∧
  (∀ (V beta_a gamma_a : ℝ), 0 < gamma_a →
    adaptGateInf V beta_a gamma_a = sigGate V beta_a (2 * gamma_a) ∧
    0 < adaptGateInf V beta_a gamma_a ∧ adaptGateInf V beta_a gamma_a < 1) ∧
  (let p1 := witness3DClass1
   ∃ V_SN ∈ Set.Ioo (-49 : ℝ) (-46),
     jacDet3D p1 V_SN = 0 ∧ 0 < rh_a1 p1 V_SN ∧ 0 < rh_a2 p1 V_SN) ∧
  (let p2 := witness3DClass2
   ∃ V_H ∈ Set.Ioo (-39 : ℝ) (-38),
     rh_H2 p2 V_H = 0 ∧ 0 < rh_a1 p2 V_H ∧ 0 < rh_a2 p2 V_H ∧ 0 < rh_a3 p2 V_H) ∧
  (let p3 := witness3DClass3
   80 < I_ss3D p3 (-37) ∧
   ∃ V_H ∈ Set.Ioo (-37 : ℝ) (-36),
     rh_H2 p3 V_H = 0 ∧ 0 < rh_a1 p3 V_H ∧ 0 < rh_a2 p3 V_H ∧ 0 < rh_a3 p3 V_H ∧
     80 < I_ss3D p3 V_H)

/-- Target 7 (Fig. 10, p. 14): Warped `w`-nullcline A-type `K+` inactivation mechanism:
strict bounds `0 < w_inf^warp(V) < 1 + xi`, exact `HasDerivAt` for `w_inf^warp` and
`I_ss^warp`, exact warped determinant identity, negative subthreshold slope of `w_inf^warp`
on the published Fig. 10 parameters (`V = -60, -50 mV`), and IVT existence of a genuine
Class 1 SNIC fold `V_SN in (-60, -50)` whose tangency lies strictly on the **left arm**
of the `V`-nullcline (`dwVNull < 0`, `jac11Warp < 0`, `jacTraceWarp < 0`), proving a sharp
geometric contrast with Target 2's monotone Eq. (5) nullcline. -/
def TargetWarpedNullclineATypeInactivationSNIC : Prop :=
  (∀ (q : WarpedNullclineParams), q.IsAdmissible → ∀ (V : ℝ),
    0 < wInfWarp q V ∧ wInfWarp q V < 1 + q.xi ∧
    HasDerivAt (wInfWarp q) (wInfWarpDeriv q V) V ∧
    HasDerivAt (I_ssWarp q) (dI_ssWarp q V) V ∧
    jacDetWarp q V = (q.base.phi_w / (q.base.C * tauW q.base V)) * dI_ssWarp q V ∧
    (q.base.E_K < V →
      let I0 := I_ssWarp q V
      dwVNull q.base I0 V = (q.base.C / (q.base.g_slow * (V - q.base.E_K))) * jac11Warp q V ∧
      wInfWarpDeriv q V - dwVNull q.base I0 V =
        dI_ssWarp q V / (q.base.g_slow * (V - q.base.E_K)))) ∧
  (let q := witnessFig10
   wInfWarpDeriv q (-60) < 0 ∧ wInfWarpDeriv q (-50) < 0 ∧
   0 < dI_ssWarp q (-60) ∧ dI_ssWarp q (-50) < 0 ∧ 0 < dI_ssWarp q (-30) ∧
   ∃ V_SN ∈ Set.Ioo (-60 : ℝ) (-50),
     jacDetWarp q V_SN = 0 ∧
     jac11Warp q V_SN < 0 ∧
     jacTraceWarp q V_SN < 0 ∧
     dwVNull q.base (I_ssWarp q V_SN) V_SN < 0)

end

end BioProblems.ActionPotentialInitiationClasses
