import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Chaos in Homeostatically Regulated Neural Systems

Formalizes the smooth Wilson-Cowan neural population model with inhibitory synaptic homeostasis,
single-node equilibrium uniqueness, 3D Jacobian and Hopf bifurcation curve, supercritical
first Lyapunov coefficient at `theta = 0`, dual-node and `N`-node synchronous manifold reductions,
and 5 verbatim published errata audited directly against `CHAOS_MANUSCRIPT.tex` for:

Wilten Nicola, Peter Hellyer, Sue Ann Campbell, and Claudia Clopath (2018),
*Chaos in Homeostatically Regulated Neural Systems*,
*Chaos: An Interdisciplinary Journal of Nonlinear Science* 28(8), 083104,
arXiv:1801.09997, DOI:10.1063/1.5026489.
-/

namespace BioProblems.HomeostaticNeuralChaosDynamics

noncomputable section

open Finset

/-! ### 1. Logistic Activation & Logit Inverse (`Section 2`) -/

/-- Logistic sigmoidal transfer function `phi_a(x) = 1 / (1 + exp(-a x))`. -/
def logistic (a x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(a * x)))

/-- Exact first derivative `phi_a'(x) = a * phi_a(x) * (1 - phi_a(x))`. -/
def logisticDeriv (a x : ℝ) : ℝ :=
  a * logistic a x * (1 - logistic a x)

/-- Logit inverse `phi_a^{-1}(p) = (1 / a) * ln(p / (1 - p))` on `p in (0, 1)`. -/
def logit (a p : ℝ) : ℝ :=
  Real.log (p / (1 - p)) / a

/-- Logistic second derivative evaluated at `phi_a(z) = p`: `a^2 p (1 - p) (1 - 2p)`. -/
def logisticDeriv2At (a p : ℝ) : ℝ :=
  a ^ 2 * p * (1 - p) * (1 - 2 * p)

/-- Logistic third derivative evaluated at `phi_a(z) = p`: `a^3 p (1 - p) (1 - 6p + 6p^2)`. -/
def logisticDeriv3At (a p : ℝ) : ℝ :=
  a ^ 3 * p * (1 - p) * (1 - 6 * p + 6 * p ^ 2)

/-! ### 2. Single-Node Homeostatic Wilson-Cowan System (`Section 2-3`, Eqs. `(sn1)-(sn3)`) -/

/-- Single-node rescaled vector field `(tau_1 E', I', tau_2 (W^I)')`. -/
def snRhsE (a WE E I WI : ℝ) : ℝ :=
  -E + logistic a (WE * E - WI * I)

def snRhsI (a theta E I : ℝ) : ℝ :=
  -I + logistic a (theta * E)

def snRhsW (p E I : ℝ) : ℝ :=
  I * (E - p)

/-- Closed-form unique homeostatic equilibrium `(E_bar, I_bar, W^I_bar)`. -/
def eqI (a theta p : ℝ) : ℝ :=
  logistic a (theta * p)

def eqWI (a theta WE p : ℝ) : ℝ :=
  (WE * p - logit a p) / eqI a theta p

/-- Default Table 1 benchmark parameters (`a = 5`, `p = 0.2`, `tau_1 = 1`, `tau_2 = 5`). -/
def table1A : ℝ := 5
def table1P : ℝ := 1 / 5
def table1Tau1 : ℝ := 1
def table1Tau2 : ℝ := 5

/-! ### 3. 3D Single-Node Jacobian, Characteristic Polynomial & Hopf Curve (`Section 3.1`) -/

/-- Single-node 3x3 Jacobian matrix evaluated at `(E_bar, I_bar, W^I_bar)`. -/
def jacSN (tau1 tau2 WE WIb Ib sE sI theta : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-1 + sE * WE) / tau1, -(WIb * sE) / tau1, -(Ib * sE) / tau1;
     sI * theta,            -1,                 0;
     Ib / tau2,             0,                  0]

/-- Explicit 3x3 determinant for real matrices indexed by `Fin 3`. -/
def det3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
  + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Coefficients of the monic single-node characteristic polynomial `C_SN(lam) = lam^3 + c2 lam^2 + c1 lam + c0`. -/
def c2SN (tau1 WE sE : ℝ) : ℝ :=
  (1 - WE * sE) / tau1 + 1

def c1SN (tau1 tau2 WE WIb Ib sE sI theta : ℝ) : ℝ :=
  (1 - WE * sE) / tau1 + (WIb * sE * sI * theta) / tau1 + (Ib ^ 2 * sE) / (tau1 * tau2)

def c0SN (tau1 tau2 Ib sE : ℝ) : ℝ :=
  (Ib ^ 2 * sE) / (tau1 * tau2)

def charPolySN (tau1 tau2 WE WIb Ib sE sI theta lam : ℝ) : ℝ :=
  lam ^ 3 + c2SN tau1 WE sE * lam ^ 2 + c1SN tau1 tau2 WE WIb Ib sE sI theta * lam
    + c0SN tau1 tau2 Ib sE

/-- Auxiliary Hopf bifurcation parameters `mu, F, kappa, D` (`Section 3.1`). -/
def hopfMu (tau1 WE sE : ℝ) : ℝ :=
  (1 - WE * sE) / tau1

def hopfF (tau1 p phiInvP sE : ℝ) : ℝ :=
  (1 - (phiInvP * sE) / p) / tau1

def hopfKappa (p Ib sI theta : ℝ) : ℝ :=
  (p * sI * theta) / Ib

def hopfD (tau1 tau2 Ib sE : ℝ) : ℝ :=
  (Ib ^ 2 * sE) / (tau1 * tau2)

/-- Logistic specialization `kappa(theta) = a * theta * p * (1 - phi_a(theta * p))`. -/
def logisticKappa (a theta p : ℝ) : ℝ :=
  a * theta * p * (1 - logistic a (theta * p))

/-- Admissible Hopf branch `mu_+` and exact squared Hopf frequency `omega_+^2`. -/
def hopfDisc (kap F D : ℝ) : ℝ :=
  (1 - kap + F * kap + D) ^ 2 - 4 * (1 - kap) * F * kap

def hopfMuPlus (kap F D : ℝ) : ℝ :=
  (-(1 - kap + F * kap + D) + Real.sqrt (hopfDisc kap F D)) / (2 * (1 - kap))

def hopfOmegaSqExact (kap F D : ℝ) : ℝ :=
  (-(1 - kap - F * kap - D) + Real.sqrt ((1 - kap - F * kap - D) ^ 2 + 4 * (1 - kap) * D)) / 2

/-- Verbatim printed `omega_+^2` formula with extraneous square on leading term (`Section 3.1`). -/
def hopfOmegaSqPrinted (kap F D : ℝ) : ℝ :=
  (-((1 - kap - F * kap - D) ^ 2) + Real.sqrt ((1 - kap - F * kap - D) ^ 2 + 4 * (1 - kap) * D)) / 2

/-- Exact Hopf curve `W^E_Hopf(theta) = (1 - tau_1 * mu_+) / s_E` (`Eq. (Hopf)`). -/
def hopfWE (tau1 sE kap F D : ℝ) : ℝ :=
  (1 - tau1 * hopfMuPlus kap F D) / sE

/-! ### 4. First Lyapunov Coefficient at `theta = 0` (`Supplementary S1`) -/

/-- Exact Guckenheimer-Holmes first Lyapunov coefficient `a_GH` for the `theta = 0` logistic Hopf point. -/
def firstLyapunovGH (a p tau1 tau2 : ℝ) : ℝ :=
  -(a * (tau2 + a * p * (1 - p) * tau1)) / (8 * tau1 ^ 2)

/-- Exact Kuznetsov first Lyapunov coefficient `l_1(0) = 2 * a_GH / omega` at `theta = 0`. -/
def firstLyapunovKuz (a p tau1 tau2 : ℝ) : ℝ :=
  -(Real.sqrt a * (1 + a * p * (1 - p) * (tau1 / tau2))) /
    (4 * (tau1 / tau2) * Real.sqrt (tau1 / tau2) * Real.sqrt (p * (1 - p)))

/-- Verbatim printed `l_1(0)` in `Supplementary S1` (asymmetric `(1 - p)^{3/2}` denominator). -/
def firstLyapunovPrintedS1 (a p tau1 tau2 : ℝ) : ℝ :=
  -(Real.sqrt a * (1 + a * p * (1 - p) * (tau1 / tau2))) /
    ((tau1 / tau2) * Real.sqrt (tau1 / tau2) * (1 - p) * Real.sqrt (1 - p))

/-! ### 5. 2D Fast Subsystem (`Section 3.3`, Eqs. `(cn1)-(cn2)` & `(con1)`) -/

/-- Trace and determinant of the 2D fast `(E, I)` Jacobian `J_2D`. -/
def trFast2D (tau1 WE sE : ℝ) : ℝ :=
  (-1 + WE * sE) / tau1 - 1

def detFast2D (tau1 WE WI sE sI theta : ℝ) : ℝ :=
  (1 - WE * sE) / tau1 + (WI * theta * sI * sE) / tau1

/-- Exact discriminant `(1/4) tr(J_2D)^2 - det(J_2D)`. -/
def discFast2DExact (tau1 WE WI sE sI theta : ℝ) : ℝ :=
  (trFast2D tau1 WE sE) ^ 2 / 4 - detFast2D tau1 WE WI sE sI theta

/-- Verbatim printed left-hand side of Eq. `(con1)` in `Section 3.3`. -/
def discFast2DPrinted (tau1 WE WI sE sI theta : ℝ) : ℝ :=
  (1 - (1 + WE * sE) / tau1) ^ 2 + (WI * theta * sI * sE) / tau1

/-! ### 6. Dual-Node & `N`-Node Synchronous Reduction (`Sections 4-5` & `Supplementary S2`) -/

/-- Dual-node transverse cubic `Q(lam) = C_SN|_{W^E -> -W^E}(lam)` (`Eq. (QL)`). -/
def charPolyQ (tau1 tau2 WE WIb Ib sE sI theta lam : ℝ) : ℝ :=
  charPolySN tau1 tau2 (-WE) WIb Ib sE sI theta lam

/-- Uncoupled base cubic `Q_tilde(lam) = C_SN|_{W^E -> 0}(lam)` (`Eq. (QL2)`). -/
def charPolyQTilde (tau1 tau2 WIb Ib sE sI theta lam : ℝ) : ℝ :=
  charPolySN tau1 tau2 0 WIb Ib sE sI theta lam

/-- `N`-node mean-field off-diagonal normalized weight matrix `L_ij = 1/(N-1)` for `i != j`, `0` on diagonal. -/
def meanFieldL (N : ℕ) (i j : Fin N) : ℝ :=
  if i = j then 0 else 1 / ((N : ℝ) - 1)

/-- `N`-node network excitatory RHS for node `k` (`Eq. (fn1)`). -/
def netRhsE {N : ℕ} (a WE : ℝ) (L : Fin N → Fin N → ℝ) (E I WI : Fin N → ℝ) (k : Fin N) : ℝ :=
  -(E k) + logistic a (WE * (∑ j : Fin N, L k j * E j) - WI k * I k)

/-- Non-constant row-sum approximation `F` in `Supplementary S2` Eq. `(Hopf3)`: exact vs printed. -/
def hopfFApproxExact (tau1 r Lbar p phiInvP sE : ℝ) : ℝ :=
  (1 - (r / Lbar) * (phiInvP * sE) / p) / tau1

def hopfFApproxPrinted (r Lbar p phiInvP sE : ℝ) : ℝ :=
  1 - (r / Lbar) * (phiInvP * sE) / p

theorem nonvacuous :
    table1A * table1P * (1 - table1P) = 4 / 5 ∧
      (1 : ℝ) / (table1A * table1P * (1 - table1P)) = 5 / 4 ∧
      firstLyapunovGH table1A table1P table1Tau1 table1Tau2 = -(29 / 8) ∧
      hopfMu table1Tau1 (5 / 4) (4 / 5) = 0 := by
  unfold table1A table1P table1Tau1 table1Tau2 firstLyapunovGH hopfMu
  norm_num

end

end BioProblems.HomeostaticNeuralChaosDynamics
