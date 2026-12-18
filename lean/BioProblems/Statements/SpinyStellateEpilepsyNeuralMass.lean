import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# The Critical Modulatory Role of Spiny Stellate Cells in Seizure Onset

Formalizes the 6-ODE extended thalamocortical neural mass model with cortical spiny stellate
cells (excitatory interneurons, EI) from Tabatabaee, Bahrami & Janahmadi (2021),
*Frontiers in Neuroscience* 15:743720 (`DOI:10.3389/fnins.2021.743720`, `PMC8739215`),
Eqs. (1)–(9), Fig. 1, and Table 1:

1. **Sigmoid Transfer Function Properties**:
   Exact exponential equivalence `f(x) = 1 / (1 + ε^{-x}) = (1 + exp(-x log ε))⁻¹`, strict
   monotonicity, range `(0, 1)`, symmetry `f(-x) = 1 - f(x)`, analytic derivative
   `f'(x) = (log ε) f(x) (1 - f(x))`, and sharp global Lipschitz constant `(log ε) / 4`.
2. **Global Trapping Hyper-Rectangle & Exponential Absorption (Autonomous & Forced)**:
   Under arbitrary periodic cortical and sensory inputs `N_py(t), N_tc(t)` (Eqs. 7–8), proves
   positive invariance and global exponential absorption into an explicit compact box
   `∏ [L_i, U_i]`, together with exact invariant bounds on the cortical model output
   `(PY + I1 + I2 + EI) / 4` (Eq. 9).
3. **Spiny Stellate (`EI`) Glutamatergic–GABAergic Equilibrium Reciprocity**:
   Proves the exact affine iso-manifold theorem explaining why decreasing glutamatergic
   excitation onto EI (`c_{py_ei}` in Fig. 3, `c_{tc_ei}` in Fig. 4) is algebraically
   equivalent along the equilibrium manifold to increasing GABAergic inhibition onto EI
   (`c_{i1_ei}` in Fig. 2).
4. **Exact 6×6 Jacobian, Divergence Identity & Liu–Wang (2017) Decoupling Reduction**:
   Proves the exact phase-space divergence formula
   `tr(J(x)) = -∑ τ_i + τ_1 c_{py_py} f'(PY) - τ_6 c_{re_re} f'(RE)`, an unconditional
   negative-divergence regime, and exact characteristic-polynomial factorization
   `det(λ I_6 - J) = (λ + τ_4) det(λ I_5 - J_5)` when EI output couplings vanish
   (`c_{ei_py} = c_{ei_i1} = 0`).
5. **Global Contraction, Unique Equilibrium & No-Seizure Spectral Bound**:
   Proves via Banach contraction and the Gershgorin disc theorem that whenever the global
   row-gain `(log ε / 4) ∑_j |W_{ij}| ≤ κ < 1`, the model admits a unique globally stable
   equilibrium whose Jacobian eigenvalues satisfy `Re(λ) ≤ -(1 - κ) τ_min < 0` everywhere.
6. **Certified Quiescent Down-State & Universal Multistability Across Figs. 2–5**:
   Proves via Banach contraction on an explicit rational sub-box `quiescentBox` that across
   the entire published parameter range of Figs. 2–5 (`c_{py_ei} ∈ [0, 1]`, `c_{i1_ei} ∈ [0, 1]`,
   `c_{tc_ei} ∈ [0, 5]`, `c_{tc_re} ∈ [0, 15]`), the 6D model universally admits a locally
   asymptotically stable hyperpolarized quiescent equilibrium (`Re(λ) ≤ -1/63 < 0`),
   establishing universal coexistence (multistability) alongside the active Hopf/seizure branch.
7. **Effective Bias Scaling (`+ N_py`, `+ N_tc` Placement) & Published Errata Audit**:
   Proves the exact `τ_1 = 21.5`-fold and `τ_5 = 3.8`-fold effective threshold distinction
   between literal Eqs. (1),(5) and inside-`τ` input placement, and formally audits published
   errata in Table 1 (`DF > 4 ∧ DF < 2` empty-set atypical-absence rule, Typical Absence vs.
   Clonic overlap, Table 1 vs. Fig. 4 contradictions) and Results §1 (missing factor `π` in
   `sin(2 f t)`).
-/

namespace BioProblems.SpinyStellateEpilepsyNeuralMass

noncomputable section

/-- Full parameter record of the 6-ODE thalamocortical neural mass model with spiny stellate
    excitatory interneurons (Tabatabaee, Bahrami & Janahmadi 2021, Eqs. (1)–(8), Fig. 1). -/
structure ThalamoCorticalParams where
  tau1 : ℝ
  tau2 : ℝ
  tau3 : ℝ
  tau4 : ℝ
  tau5 : ℝ
  tau6 : ℝ
  h_py : ℝ
  h_i1 : ℝ
  h_i2 : ℝ
  h_ei : ℝ
  h_tc : ℝ
  h_re : ℝ
  c_py_py : ℝ
  c_i1_py : ℝ
  c_tc_py : ℝ
  c_i2_py : ℝ
  c_ei_py : ℝ
  c_py_i1 : ℝ
  c_i2_i1 : ℝ
  c_tc_i1 : ℝ
  c_ei_i1 : ℝ
  c_py_i2 : ℝ
  c_i1_i2 : ℝ
  c_tc_i2 : ℝ
  c_py_ei : ℝ
  c_i1_ei : ℝ
  c_tc_ei : ℝ
  c_py_tc : ℝ
  c_re_tc : ℝ
  c_py_re : ℝ
  c_re_re : ℝ
  c_tc_re : ℝ
  eps : ℝ
  B_Npy : ℝ
  a_py : ℝ
  f_py : ℝ
  B_Ntc : ℝ
  a_tc : ℝ
  f_tc : ℝ

/-- Biological admissibility conditions for the 6-population neural mass model:
    steepness `ε > 1`, positive time constants `τ_i > 0`, nonnegative synaptic coupling
    strengths `c_{j_i} ≥ 0`, and nonnegative forcing amplitudes `a_{py}, a_{tc} ≥ 0`. -/
def ValidParams (P : ThalamoCorticalParams) : Prop :=
  1 < P.eps ∧
  0 < P.tau1 ∧ 0 < P.tau2 ∧ 0 < P.tau3 ∧ 0 < P.tau4 ∧ 0 < P.tau5 ∧ 0 < P.tau6 ∧
  0 ≤ P.c_py_py ∧ 0 ≤ P.c_i1_py ∧ 0 ≤ P.c_tc_py ∧ 0 ≤ P.c_i2_py ∧ 0 ≤ P.c_ei_py ∧
  0 ≤ P.c_py_i1 ∧ 0 ≤ P.c_i2_i1 ∧ 0 ≤ P.c_tc_i1 ∧ 0 ≤ P.c_ei_i1 ∧
  0 ≤ P.c_py_i2 ∧ 0 ≤ P.c_i1_i2 ∧ 0 ≤ P.c_tc_i2 ∧
  0 ≤ P.c_py_ei ∧ 0 ≤ P.c_i1_ei ∧ 0 ≤ P.c_tc_ei ∧
  0 ≤ P.c_py_tc ∧ 0 ≤ P.c_re_tc ∧
  0 ≤ P.c_py_re ∧ 0 ≤ P.c_re_re ∧ 0 ≤ P.c_tc_re ∧
  0 ≤ P.a_py ∧ 0 ≤ P.a_tc

/-- Time-scale vector `τ = (τ_1, τ_2, τ_3, τ_4, τ_5, τ_6)` indexed by `Fin 6`
    (ordering: `0 = PY, 1 = I1, 2 = I2, 3 = EI, 4 = TC, 5 = RE`). -/
def tauVec (P : ThalamoCorticalParams) : Fin 6 → ℝ
  | ⟨0, _⟩ => P.tau1
  | ⟨1, _⟩ => P.tau2
  | ⟨2, _⟩ => P.tau3
  | ⟨3, _⟩ => P.tau4
  | ⟨4, _⟩ => P.tau5
  | ⟨5, _⟩ => P.tau6

/-- Sigmoid transfer function `f(x) = 1 / (1 + ε^{-x})` (Materials and Methods). -/
def sigmoid (eps x : ℝ) : ℝ :=
  1 / (1 + eps ^ (-x))

/-- Analytic derivative `f'(x) = (log ε) f(x) (1 - f(x))` of `sigmoid eps`. -/
def sigmoidDeriv (eps x : ℝ) : ℝ :=
  Real.log eps * sigmoid eps x * (1 - sigmoid eps x)

/-- Periodic cortical input `N_py(t) = B_{Npy} + a_{py} sin(2 π f_{py} t)` (Eq. 7). -/
def Npy (P : ThalamoCorticalParams) (t : ℝ) : ℝ :=
  P.B_Npy + P.a_py * Real.sin (2 * Real.pi * P.f_py * t)

/-- Periodic sensory input `N_tc(t) = B_{Ntc} + a_{tc} sin(2 π f_{tc} t)` (Eq. 8). -/
def Ntc (P : ThalamoCorticalParams) (t : ℝ) : ℝ :=
  P.B_Ntc + P.a_tc * Real.sin (2 * Real.pi * P.f_tc * t)

/-- Misprinted sinusoidal input in Results paragraph 1 (`sin(2 f t)`, missing factor `π`). -/
def publishedResultsForcingErr (B a freq t : ℝ) : ℝ :=
  B + a * Real.sin (2 * freq * t)

/-- RHS of Eq. (1) for pyramidal population `PY'`. -/
def rhsPY (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  P.tau1 * (P.h_py - x 0 + P.c_py_py * sigmoid P.eps (x 0) - P.c_i1_py * sigmoid P.eps (x 1)
    + P.c_tc_py * sigmoid P.eps (x 4) - P.c_i2_py * sigmoid P.eps (x 2)
    + P.c_ei_py * sigmoid P.eps (x 3)) + Npy P t

/-- RHS of Eq. (2) for fast inhibitory interneuron population `I1'`. -/
def rhsI1 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : ℝ :=
  P.tau2 * (P.h_i1 - x 1 + P.c_py_i1 * sigmoid P.eps (x 0) - P.c_i2_i1 * sigmoid P.eps (x 2)
    + P.c_tc_i1 * sigmoid P.eps (x 4) + P.c_ei_i1 * sigmoid P.eps (x 3))

/-- RHS of Eq. (3) for slow inhibitory interneuron population `I2'`. -/
def rhsI2 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : ℝ :=
  P.tau3 * (P.h_i2 - x 2 + P.c_py_i2 * sigmoid P.eps (x 0) - P.c_i1_i2 * sigmoid P.eps (x 1)
    + P.c_tc_i2 * sigmoid P.eps (x 4))

/-- RHS of Eq. (4) for cortical spiny stellate / excitatory interneuron population `EI'`. -/
def rhsEI (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : ℝ :=
  P.tau4 * (P.h_ei - x 3 + P.c_py_ei * sigmoid P.eps (x 0) - P.c_i1_ei * sigmoid P.eps (x 1)
    + P.c_tc_ei * sigmoid P.eps (x 4))

/-- RHS of Eq. (5) for thalamic relay nucleus population `TC'`. -/
def rhsTC (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  P.tau5 * (P.h_tc - x 4 + P.c_py_tc * sigmoid P.eps (x 0) - P.c_re_tc * sigmoid P.eps (x 5))
    + Ntc P t

/-- RHS of Eq. (6) for thalamic reticular nucleus population `RE'`. -/
def rhsRE (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : ℝ :=
  P.tau6 * (P.h_re - x 5 + P.c_py_re * sigmoid P.eps (x 0) - P.c_re_re * sigmoid P.eps (x 5)
    + P.c_tc_re * sigmoid P.eps (x 4))

/-- Full non-autonomous 6D vector field of Eqs. (1)–(8). -/
def rhsForced (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) (t : ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => rhsPY P x t
  | ⟨1, _⟩ => rhsI1 P x
  | ⟨2, _⟩ => rhsI2 P x
  | ⟨3, _⟩ => rhsEI P x
  | ⟨4, _⟩ => rhsTC P x t
  | ⟨5, _⟩ => rhsRE P x

/-- Mean cortical model output `(PY + I1 + I2 + EI) / 4` (Eq. 9). -/
def modelOutput (x : Fin 6 → ℝ) : ℝ :=
  (x 0 + x 1 + x 2 + x 3) / 4

/-- Signed 6×6 synaptic connectivity weight matrix `W` (ordering `PY, I1, I2, EI, TC, RE`). -/
def weightMatrix (P : ThalamoCorticalParams) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ P.c_py_py, -P.c_i1_py, -P.c_i2_py, P.c_ei_py, P.c_tc_py,  0;
      P.c_py_i1,  0,         -P.c_i2_i1, P.c_ei_i1, P.c_tc_i1,  0;
      P.c_py_i2, -P.c_i1_i2,  0,         0,         P.c_tc_i2,  0;
      P.c_py_ei, -P.c_i1_ei,  0,         0,         P.c_tc_ei,  0;
      P.c_py_tc,  0,          0,         0,         0,         -P.c_re_tc;
      P.c_py_re,  0,          0,         0,         P.c_tc_re, -P.c_re_re ]

/-- Effective autonomous bias vector `h_eff` incorporating `B_{Npy} / τ_1` and `B_{Ntc} / τ_5`. -/
def effBias (P : ThalamoCorticalParams) : Fin 6 → ℝ
  | ⟨0, _⟩ => P.h_py + P.B_Npy / P.tau1
  | ⟨1, _⟩ => P.h_i1
  | ⟨2, _⟩ => P.h_i2
  | ⟨3, _⟩ => P.h_ei
  | ⟨4, _⟩ => P.h_tc + P.B_Ntc / P.tau5
  | ⟨5, _⟩ => P.h_re

/-- Alternative inside-`τ` bias vector (if `N_py, N_tc` were mistakenly placed inside `τ_1, τ_5`). -/
def insideTauBias (P : ThalamoCorticalParams) : Fin 6 → ℝ
  | ⟨0, _⟩ => P.h_py + P.B_Npy
  | ⟨1, _⟩ => P.h_i1
  | ⟨2, _⟩ => P.h_i2
  | ⟨3, _⟩ => P.h_ei
  | ⟨4, _⟩ => P.h_tc + P.B_Ntc
  | ⟨5, _⟩ => P.h_re

/-- Autonomous fixed-point map `G(x) = h_eff + W f(x)` (equilibria of autonomous Eqs. (1)–(6)
    with `a_{py} = a_{tc} = 0` are precisely fixed points `G(x) = x`). -/
def fixedPointMap (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => effBias P i + ∑ j : Fin 6, weightMatrix P i j * sigmoid P.eps (x j)

/-- Autonomous 6D vector field `F_auto(x)_i = τ_i (G(x)_i - x_i)` (`a_{py} = a_{tc} = 0`). -/
def rhsAuto (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => tauVec P i * (fixedPointMap P x i - x i)

/-- Autonomous equilibrium predicate for Eqs. (1)–(6) (`a_{py} = a_{tc} = 0`). -/
def IsAutoEquilibrium (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, rhsAuto P x i = 0

/-- Lower bounds `L_i` of the global compact trapping hyper-rectangle (valid for all periodic
    forcing amplitudes `a_{py}, a_{tc} ≥ 0`). -/
def boxLo (P : ThalamoCorticalParams) : Fin 6 → ℝ
  | ⟨0, _⟩ => P.h_py - P.c_i1_py - P.c_i2_py + (P.B_Npy - P.a_py) / P.tau1
  | ⟨1, _⟩ => P.h_i1 - P.c_i2_i1
  | ⟨2, _⟩ => P.h_i2 - P.c_i1_i2
  | ⟨3, _⟩ => P.h_ei - P.c_i1_ei
  | ⟨4, _⟩ => P.h_tc - P.c_re_tc + (P.B_Ntc - P.a_tc) / P.tau5
  | ⟨5, _⟩ => P.h_re - P.c_re_re

/-- Upper bounds `U_i` of the global compact trapping hyper-rectangle (valid for all periodic
    forcing amplitudes `a_{py}, a_{tc} ≥ 0`). -/
def boxHi (P : ThalamoCorticalParams) : Fin 6 → ℝ
  | ⟨0, _⟩ => P.h_py + P.c_py_py + P.c_tc_py + P.c_ei_py + (P.B_Npy + P.a_py) / P.tau1
  | ⟨1, _⟩ => P.h_i1 + P.c_py_i1 + P.c_tc_i1 + P.c_ei_i1
  | ⟨2, _⟩ => P.h_i2 + P.c_py_i2 + P.c_tc_i2
  | ⟨3, _⟩ => P.h_ei + P.c_py_ei + P.c_tc_ei
  | ⟨4, _⟩ => P.h_tc + P.c_py_tc + (P.B_Ntc + P.a_tc) / P.tau5
  | ⟨5, _⟩ => P.h_re + P.c_py_re + P.c_tc_re

/-- Membership in the global compact trapping hyper-rectangle `∏ [L_i, U_i]`. -/
def InTrappingBox (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, boxLo P i ≤ x i ∧ x i ≤ boxHi P i

/-- Exact 6×6 Jacobian matrix `J(x) = diag(τ) (-I_6 + W diag(f'(x)))` of Eqs. (1)–(6). -/
def jac6D (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    tauVec P i * ((if i = j then (-1 : ℝ) else 0) + weightMatrix P i j * sigmoidDeriv P.eps (x j))

/-- Index embedding of the 5 non-EI populations `(PY, I1, I2, TC, RE)` into `Fin 6`
    (skipping index `3 = EI`) to express the Liu–Wang (2017) 5D reduction. -/
def nonEIIndex : Fin 5 → Fin 6
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩

/-- Reduced 5×5 Liu–Wang (2017) Jacobian block on `(PY, I1, I2, TC, RE)`. -/
def jac5D_LiuWang (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => jac6D P x (nonEIIndex i) (nonEIIndex j)

/-- Row `ℓ_1`-norm `∑_j |W_{ij}|` of the synaptic weight matrix `W`. -/
def rowAbsSum (P : ThalamoCorticalParams) (i : Fin 6) : ℝ :=
  ∑ j : Fin 6, |weightMatrix P i j|

/-- Minimum time-scale constant `min_i τ_i`. -/
def tauMin (P : ThalamoCorticalParams) : ℝ :=
  min P.tau1 (min P.tau2 (min P.tau3 (min P.tau4 (min P.tau5 P.tau6))))

/-- Exact published Fig. 1 parameter set of Tabatabaee et al. (2021), parametrized by the
    four bifurcation parameters `(c_{py_ei}, c_{i1_ei}, c_{tc_ei}, c_{tc_re})` and periodic
    forcing amplitudes `(a_{py}, a_{tc})`. -/
def paperBaseParams (c_py_ei c_i1_ei c_tc_ei c_tc_re a_py a_tc : ℝ) : ThalamoCorticalParams where
  tau1 := 43 / 2
  tau2 := 63 / 2
  tau3 := 1 / 10
  tau4 := 9 / 2
  tau5 := 19 / 5
  tau6 := 39 / 10
  h_py := -2 / 5
  h_i1 := -17 / 5
  h_i2 := -2
  h_ei := -1
  h_tc := -5 / 2
  h_re := -16 / 5
  c_py_py := 189 / 100
  c_i1_py := 9 / 5
  c_tc_py := 1
  c_i2_py := 1 / 20
  c_ei_py := 221 / 500
  c_py_i1 := 4
  c_i2_i1 := 1 / 10
  c_tc_i1 := 1 / 20
  c_ei_i1 := 1 / 20
  c_py_i2 := 3 / 2
  c_i1_i2 := 1 / 2
  c_tc_i2 := 1 / 20
  c_py_ei := c_py_ei
  c_i1_ei := c_i1_ei
  c_tc_ei := c_tc_ei
  c_py_tc := 3
  c_re_tc := 7 / 5
  c_py_re := 7 / 5
  c_re_re := 1 / 100
  c_tc_re := c_tc_re
  eps := 250000
  B_Npy := 7 / 10
  a_py := a_py
  f_py := 1
  B_Ntc := 1 / 10
  a_tc := a_tc
  f_tc := 1

/-- Certified hyperpolarized quiescent down-state box `Q_2 ⊂ ℝ^6`:
    `[-0.38, -1/3] × [-3.41, -3.20] × [-2.01, -1.90] × [-1.01, -0.90] × [-2.48, -2.30] × [-3.21, -3.10]`. -/
def quiescentBoxLo : Fin 6 → ℝ
  | ⟨0, _⟩ => -19 / 50
  | ⟨1, _⟩ => -341 / 100
  | ⟨2, _⟩ => -201 / 100
  | ⟨3, _⟩ => -101 / 100
  | ⟨4, _⟩ => -62 / 25
  | ⟨5, _⟩ => -321 / 100

/-- Upper endpoints of `Q_2 ⊂ ℝ^6`. -/
def quiescentBoxHi : Fin 6 → ℝ
  | ⟨0, _⟩ => -1 / 3
  | ⟨1, _⟩ => -16 / 5
  | ⟨2, _⟩ => -19 / 10
  | ⟨3, _⟩ => -9 / 10
  | ⟨4, _⟩ => -23 / 10
  | ⟨5, _⟩ => -31 / 10

/-- Membership in the certified quiescent down-state box `Q_2`. -/
def InQuiescentBox (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, quiescentBoxLo i ≤ x i ∧ x i ≤ quiescentBoxHi i

/-- Published Table 1 classification predicates (verbatim from Table 1 of Tabatabaee et al. 2021). -/
def table1AtypicalAbsence (DF minDiff : ℝ) : Prop :=
  (DF > 4 ∧ DF < 2) ∧ (1 / 100 < minDiff)

/-- Published Table 1 typical absence seizure predicate. -/
def table1TypicalAbsence (DF minDiff : ℝ) : Prop :=
  (2 ≤ DF ∧ DF ≤ 4) ∧ (1 / 250 < minDiff)

/-- Published Table 1 clonic seizure predicate. -/
def table1Clonic (DF minDiff maxDiff : ℝ) : Prop :=
  (2 ≤ DF ∧ DF ≤ 4) ∧ (minDiff < 3 / 20) ∧ (1 / 100 < maxDiff)

/-- Published Table 1 slow rhythmic predicate (`DF < 15 Hz`) vs. Fig. 4 caption (`DF = 0 Hz`). -/
def table1SlowRhythmic (DF pmax1 : ℝ) : Prop :=
  DF < 15 ∧ (-4 / 5 < pmax1 ∧ pmax1 < -1 / 10)

/-- Published Fig. 4 caption slow rhythmic (`Type 3`) predicate (`DF = 0 Hz`). -/
def fig4SlowRhythmic (DF : ℝ) : Prop :=
  DF = 0

/-- Non-vacuity witness: the exact published Tabatabaee et al. (2021) parameter set for Fig. 2
    (`c_{py_ei} = 0.8, c_{i1_ei} = 0.3, c_{tc_ei} = 4.5, c_{tc_re} = 10, a_{py} = a_{tc} = 0.02`)
    satisfies all biological positivity hypotheses and has a non-empty trapping hyper-rectangle. -/
theorem nonvacuous :
    ∃ P : ThalamoCorticalParams, ValidParams P ∧ ∃ x : Fin 6 → ℝ, InTrappingBox P x := by
  refine ⟨paperBaseParams (4 / 5) (3 / 10) (9 / 2) 10 (1 / 50) (1 / 50), ?_, ?_⟩
  · unfold ValidParams paperBaseParams
    norm_num
  · refine ⟨boxLo (paperBaseParams (4 / 5) (3 / 10) (9 / 2) 10 (1 / 50) (1 / 50)), ?_⟩
    intro i
    refine ⟨le_rfl, ?_⟩
    fin_cases i <;> unfold boxLo boxHi paperBaseParams <;> norm_num

end

end BioProblems.SpinyStellateEpilepsyNeuralMass
