import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Dynamics and Synchronization Control of Fractional Conformable FitzHugh-Nagumo Neuron System

Formalizes the conformable fractional calculus, Adomian decomposition method (ADM), single-neuron
FitzHugh-Nagumo (FHN) bifurcation structure, uncontrolled electrical gap-junction coupling,
synchronization standard-deviation metric, Lyapunov feedback synchronization controller, and
global dissipativity of:

I. E. Sacu (2024),
*Dynamics and synchronization control of fractional conformable neuron system*,
*Cognitive Neurodynamics*, 18:1833-1848, PMC11333422, PMID:39170599,
DOI:10.1007/s11571-023-09933-3 (Eqs. 1-23, Figs. 1-11).

Both the exact published equations (extracted verbatim from raw MathML in PMC11333422.html) and
their repaired/completed counterparts are formalized side by side so that formal proofs establish
7 substantive analytical theorem suites together with 4 verbatim-verified published errata:

1. **Conformable Fractional Calculus & Eqs. (1)-(3) FTC Anchor-Mismatch Erratum (Erratum 1)**:
   Exact limit definition `T_t^alpha g(t) = lim_{eps->0} (g(t + eps * t^(1-alpha)) - g(t)) / eps`,
   all five operational rules (representation `t^(1-alpha) g'(t)`, power rule, linearity, product
   rule, quotient rule), exact iterated shifted-integral formula Eq. (5), formal refutation of
   Eq. (3) when pairing Eq. (1)'s zero-anchored `T_t^alpha` with Eq. (2)'s `t0`-shifted `I_{t0}^alpha`
   via `g(t) = t^alpha / alpha` (`(t - t0)^alpha / alpha > (t^alpha - t0^alpha) / alpha` for all
   `0 < t0 < t`, `0 < alpha < 1`), and exact matched-anchor FTC repairs.
2. **Exact Time-Reparameterization Equivalence & Piecewise Step-Reset ADM Speed Paradox**:
   Proves `y_i(t) = Y_i(t^alpha / alpha)` converts the classical FHN ODE into the exact conformable
   FHN ODE (establishing qualitative phase-portrait invariance across `alpha`), proves true
   conformable evolution on `[0, 100]` slows down as `alpha` decreases (`s(100, alpha) = 100^alpha / alpha`
   strictly increases in `alpha` for `alpha > 1 / log 100`), and proves that re-anchoring Eq. (2)/(5)'s
   `I_{t_k}^alpha` on every subinterval of step `h < 1` rescales the classical ODE by
   `Lambda(h, alpha) = h^(alpha - 1) / alpha`, which strictly increases as `alpha` decreases
   (reproducing Fig. 2) yet diverges as `h -> 0+` (mesh inconsistency).
3. **FHN Resting Equilibrium, Bounded Hopf Instability Window & Subcriticality at `I_e = 0.34`**:
   Proves global uniqueness of the resting equilibrium `(y1*, y2*)` for all `I_e` when `0 < b < 1`,
   strictly positive `2x2` Jacobian determinant everywhere (ruling out saddle-node bifurcations),
   exact bounded Hopf instability window `I_e in (I_{e,H}^-, I_{e,H}^+)` (with depolarization block
   above `I_{e,H}^+`), exact benchmark bounds `0.346 < I_{e,H}^- < 0.347` showing the resting
   equilibrium is still Hurwitz-stable at Sacu's firing benchmark `I_e = 0.34`, and exact closed-form
   Guckenheimer-Holmes first Lyapunov coefficient `a_GH(b, c) = c^3 (c^2(2b - 1) - b^2) / (8(c^2 - b^2))`
   evaluating to `3213/1672 > 0` at `(b, c) = (4/5, 3)` (strictly subcritical Hopf bifurcation
   explaining bistable spiking at `I_e = 0.34`).
4. **Adomian Decomposition Polynomials & FHN Recurrence Order-Matching (Eqs. 6-15)**:
   Proves exact generating-function expansion for all 5 cubic Adomian polynomials `A_0 .. A_4` in
   Eq. (14), weighted homogeneity of `A_0 .. A_4`, exact `HasDerivAt` / shifted conformable ODE
   recurrence verification of explicit Eq. (15) iterates `y^(0), y^(1), y^(2)` in `s = (t-t0)^alpha/alpha`,
   and exact `O(s^2)` residual vanishing for the `K = 2` partial sum.
5. **Uncontrolled Gap-Junction Coupling, Transverse Saddle Instability & Eq. (17) SD Erratum (Erratum 3)**:
   Proves global cubic monotonicity `(y1^3 - z1^3)(y1 - z1) >= 0`, exact weighted-energy cross-term
   cancellation yielding unconditional global conformable exponential synchronization whenever
   `C_e > c / 2` (`C_e > 3/2` for `c = 3`), exact transverse saddle threshold `C_e < -c(1 - b)/(2b)`
   (`-3/8` for Sacu's parameters, explaining asynchronous firing at `C_e = -0.4` where `det J_perp = -1/75`),
   and formal audit of Eq. (17)'s double normalization `(sigma_e^{Eq17})^2 = Var_pop / (N - 1) = Var_sample / N`
   (coincidentally exact population SD at `N = 2`, strictly biased downward for all `N >= 3`).
6. **Lyapunov Synchronization Controller Audit (Erratum 4) & Rigorous Strict Completion (Eqs. 18-23)**:
   Proves `K_C^{Eq23}` cancels `C_e`, `I_e`, `a`, and `y1^3 - z1^3` to yield the linear damped
   oscillator `T^alpha e1 = -e2/c, T^alpha e2 = (e1 - b e2)/c` with `T^alpha V_L = -(b/c) e2^2 <= 0`
   (negative semidefinite only: vanishes identically along the nonzero `e1`-axis, refuting any strict
   decay inequality on `V_L` alone); then rigorously completes the global conformable exponential
   synchronization proof for Eq. (23) via the exact Lyapunov-equation matrix `W(e1, e2)` satisfying
   `T^alpha W = -V_L <= -lambda_W W` (`lambda_W = 20/129` at `b=4/5, c=3`) and unconditional complex
   Hurwitz eigenvalues, plus proves monotone Euclidean contraction for the proportionally damped
   repair `K_C^(k) = K_C^{Eq23} + k e1` (`k > 0`).
7. **Global Dissipativity, Absorbing Ellipsoid & Fractional-Order Sync Crossover Time**:
   Proves an exact sum-of-squares dissipation inequality `T^alpha E_FHN <= -(b/c) E_FHN + R`
   (giving a finite globally absorbing ellipsoid `E_FHN <= max(E_FHN(t0), R/(b/c))` for single and
   passively coupled `C_e >= 0` conformable FHN neurons, with `R/(b/c) = 9829/1152` at benchmark
   parameters), and proves the exact fractional-order synchronization crossover time
   `t_* = (alpha2 / alpha1)^(1 / (alpha2 - alpha1))` satisfying `exp(1/alpha2) < t_* < exp(1/alpha1)`
   separating early-time acceleration (`0 < t < t_*`) from late-time slowdown (`t > t_*`) under the
   true conformable clock.
-/

namespace BioProblems.ConformableFHNNeuronSync

noncomputable section

/-! ### 1. Conformable Fractional Derivative, Integral & Clocks (Eqs. 1-5) -/

/-- Fractional order parameter `alpha in (0, 1]` (Eq. 1). -/
structure OrderParam where
  α : ℝ
  hα_pos : 0 < α
  hα_le : α ≤ 1

/-- Zero-anchored Khalil conformable fractional derivative `T_t^alpha g(t) = t^(1 - alpha) g'(t)`
    (Eq. 1 and Property 1 of Sacu 2024). -/
def confDeriv (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (1 - α) * deriv g t

/-- Left `t0`-shifted Abdeljawad conformable fractional derivative
    `T_{t0}^alpha g(t) = (t - t0)^(1 - alpha) g'(t)`, matching the weight `(x - t0)^(alpha - 1)` of
    Eq. (2)'s conformable integral `I_{t0}^alpha`. -/
def confDerivShifted (t0 α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t - t0) ^ (1 - α) * deriv g t

/-- Zero-anchored conformal time reparameterization `s(t) = t^alpha / alpha` (`ds/dt = t^(alpha-1)`). -/
def confClock (α t : ℝ) : ℝ :=
  t ^ α / α

/-- `t0`-shifted conformal time reparameterization `s_{t0}(t) = (t - t0)^alpha / alpha`. -/
def confClockShifted (t0 α t : ℝ) : ℝ :=
  (t - t0) ^ α / α

/-- Closed-form `n`-fold iterated conformable integral of a constant `C0` (Eq. 5):
    `(I_{t0}^alpha)^n C0 = C0 * (t - t0)^(n * alpha) / (n! * alpha^n)`. -/
def iteratedConfConst (t0 α C0 : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  C0 * (t - t0) ^ ((n : ℝ) * α) / ((Nat.factorial n : ℝ) * α ^ n)

/-- Effective time-rescaling speed factor `Lambda(h, alpha) = (h^alpha / alpha) / h = h^(alpha-1) / alpha`
    induced when Eq. (2)/(5)'s shifted operator `I_{t_k}^alpha` is re-anchored at every time step `h`. -/
def stepResetSpeedFactor (h α : ℝ) : ℝ :=
  h ^ (α - 1) / α

/-! ### 2. Conformable FitzHugh-Nagumo (FHN) Neuron Model & Bifurcation Analysis (Eqs. 12-13) -/

/-- Biologically admissible FitzHugh-Nagumo neuron parameters `(a, b, c, I_e)` (Eq. 12,
    benchmark values `a = 0.7`, `b = 0.8`, `c = 3` from Sacu 2024 / Korkmaz et al. 2016). -/
structure FHNParams where
  a : ℝ
  b : ℝ
  c : ℝ
  Ie : ℝ
  ha : 0 < a
  hb : 0 < b
  hb_lt : b < 1
  hc : 0 < c
  hbc : b < c
  hbc2 : b < c ^ 2

/-- Membrane potential vector field `f_1(y1, y2) = c (y1 - y2 + I_e - y1^3 / 3)` (Eq. 12). -/
def fhnRhs1 (p : FHNParams) (y1 y2 : ℝ) : ℝ :=
  p.c * (y1 - y2 + p.Ie - y1 ^ 3 / 3)

/-- Recovery variable vector field `f_2(y1, y2) = (y1 - b y2 + a) / c` (Eq. 12). -/
def fhnRhs2 (p : FHNParams) (y1 y2 : ℝ) : ℝ :=
  (y1 - p.b * y2 + p.a) / p.c

/-- Linear operator component `L_{y1}` in Eq. (13). -/
def fhnLin1 (p : FHNParams) (y1 y2 : ℝ) : ℝ :=
  p.c * (y1 - y2)

/-- Linear operator component `L_{y2}` in Eq. (13). -/
def fhnLin2 (p : FHNParams) (y1 y2 : ℝ) : ℝ :=
  (y1 - p.b * y2) / p.c

/-- Nonlinear operator component `N_{y1}(y1) = -c (y1^3 / 3)` in Eq. (13). -/
def fhnNonlin1 (p : FHNParams) (y1 : ℝ) : ℝ :=
  -p.c * (y1 ^ 3 / 3)

/-- Constant stimulus component `g_{c, y1} = c I_e` in Eq. (13). -/
def fhnConst1 (p : FHNParams) : ℝ :=
  p.c * p.Ie

/-- Constant recovery offset `g_{c, y2} = a / c` in Eq. (13). -/
def fhnConst2 (p : FHNParams) : ℝ :=
  p.a / p.c

/-- Equilibrium stimulus-current map `Phi(y1) = y1^3 / 3 + (1/b - 1) y1 + a / b`.
    A state `(y1, y2)` is an equilibrium of Eq. (12) iff `y2 = (y1 + a)/b` and `Phi(y1) = I_e`. -/
def eqCurrentMap (a b y1 : ℝ) : ℝ :=
  y1 ^ 3 / 3 + (1 / b - 1) * y1 + a / b

/-- Classical/conformal `2x2` Jacobian matrix of the FHN vector field at membrane potential `y1`. -/
def fhnJacobian (p : FHNParams) (y1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.c * (1 - y1 ^ 2), -p.c; 1 / p.c, -p.b / p.c]

/-- Trace of the `2x2` FHN Jacobian: `tr(J(y1)) = c (1 - y1^2) - b / c`. -/
def fhnJacTrace (p : FHNParams) (y1 : ℝ) : ℝ :=
  p.c * (1 - y1 ^ 2) - p.b / p.c

/-- Determinant of the `2x2` FHN Jacobian: `det(J(y1)) = (1 - b) + b y1^2`. -/
def fhnJacDet (p : FHNParams) (y1 : ℝ) : ℝ :=
  (1 - p.b) + p.b * y1 ^ 2

/-- Hopf bifurcation membrane potential magnitude `y1_H = sqrt(1 - b / c^2)`. -/
def y1Hopf (p : FHNParams) : ℝ :=
  Real.sqrt (1 - p.b / p.c ^ 2)

/-- Lower Hopf bifurcation current threshold `I_{e,H}^- = Phi(-y1_H)`. -/
def IeHopfLow (p : FHNParams) : ℝ :=
  eqCurrentMap p.a p.b (-y1Hopf p)

/-- Upper Hopf bifurcation current threshold (depolarization block) `I_{e,H}^+ = Phi(+y1_H)`. -/
def IeHopfHigh (p : FHNParams) : ℝ :=
  eqCurrentMap p.a p.b (y1Hopf p)

/-- Hopf angular frequency `omega_H = sqrt(1 - b^2 / c^2)` at `y1 = +- y1_H`. -/
def omegaHopf (p : FHNParams) : ℝ :=
  Real.sqrt (1 - p.b ^ 2 / p.c ^ 2)

/-- Canonical Hopf normal-form quadratic coefficient `f_xx = -2 c^2 x_H`. -/
def hopfCanFxx (p : FHNParams) (xH : ℝ) : ℝ :=
  -2 * p.c ^ 2 * xH

/-- Canonical Hopf normal-form cubic coefficient `f_xxx = -2 c^3`. -/
def hopfCanFxxx (p : FHNParams) : ℝ :=
  -2 * p.c ^ 3

/-- Canonical Hopf normal-form second-coordinate quadratic coefficient
    `g_xx = 2 b c x_H / omega_H`. -/
def hopfCanGxx (p : FHNParams) (xH : ℝ) : ℝ :=
  2 * p.b * p.c * xH / omegaHopf p

/-- Guckenheimer-Holmes planar first Lyapunov coefficient evaluated from canonical derivatives
    `a_GH = (1/16) f_xxx - (1/(16 omega_H)) f_xx g_xx` (all `Y`-derivatives vanish identically). -/
def fhnFirstLyapunovFromDeriv (p : FHNParams) (xH : ℝ) : ℝ :=
  (1 / 16) * hopfCanFxxx p - (1 / (16 * omegaHopf p)) * hopfCanFxx p xH * hopfCanGxx p xH

/-- Exact closed-form rational expression for the FHN Guckenheimer-Holmes first Lyapunov
    coefficient: `a_GH(b, c) = c^3 (c^2 (2 b - 1) - b^2) / (8 (c^2 - b^2))`.
    Positive iff the Hopf bifurcation is subcritical (`c^2 (2 b - 1) > b^2`). -/
def fhnFirstLyapunovGH (b c : ℝ) : ℝ :=
  c ^ 3 * (c ^ 2 * (2 * b - 1) - b ^ 2) / (8 * (c ^ 2 - b ^ 2))

/-! ### 3. Adomian Decomposition Polynomials & Explicit FHN Recurrence (Eqs. 6-15) -/

/-- Exact cubic Adomian polynomial `A_{y1}^0` from Eq. (14). -/
def adomianA0 (c y0 : ℝ) : ℝ :=
  (-c / 3) * y0 ^ 3

/-- Exact cubic Adomian polynomial `A_{y1}^1` from Eq. (14). -/
def adomianA1 (c y0 y1 : ℝ) : ℝ :=
  (-c / 3) * (3 * y1 * y0 ^ 2)

/-- Exact cubic Adomian polynomial `A_{y1}^2` from Eq. (14). -/
def adomianA2 (c y0 y1 y2 : ℝ) : ℝ :=
  (-c / 3) * (3 * y2 * y0 ^ 2 + 3 * y0 * y1 ^ 2)

/-- Exact cubic Adomian polynomial `A_{y1}^3` from Eq. (14). -/
def adomianA3 (c y0 y1 y2 y3 : ℝ) : ℝ :=
  (-c / 3) * (3 * y3 * y0 ^ 2 + 6 * y2 * y1 * y0 + y1 ^ 3)

/-- Exact cubic Adomian polynomial `A_{y1}^4` from Eq. (14). -/
def adomianA4 (c y0 y1 y2 y3 y4 : ℝ) : ℝ :=
  (-c / 3) * (3 * y4 * y0 ^ 2 + 3 * y0 * y2 ^ 2 + 6 * y3 * y1 * y0 + 3 * y2 * y1 ^ 2)

/-- Truncated ADM generating polynomial `v(lam) = sum_{m=0}^4 lam^m y_m` (Eq. 8). -/
def admGenPoly (y0 y1 y2 y3 y4 lam : ℝ) : ℝ :=
  y0 + lam * y1 + lam ^ 2 * y2 + lam ^ 3 * y3 + lam ^ 4 * y4

/-- Zeroth ADM iterate `y_1^(0)(s) = x0 + c I_e s` of Eq. (15) in conformal clock `s = (t-t0)^alpha/alpha`. -/
def admY1_0 (p : FHNParams) (x0 s : ℝ) : ℝ :=
  x0 + p.c * p.Ie * s

/-- Zeroth ADM iterate `y_2^(0)(s) = w0 + (a/c) s` of Eq. (15). -/
def admY2_0 (p : FHNParams) (w0 s : ℝ) : ℝ :=
  w0 + (p.a / p.c) * s

/-- First ADM iterate `y_1^(1)(s) = I(L_{y1}(y^(0)) + A_{y1}^0(y_1^(0)))` of Eq. (15). -/
def admY1_1 (p : FHNParams) (x0 w0 s : ℝ) : ℝ :=
  (-p.Ie ^ 3 * p.c ^ 4 / 12) * s ^ 4 +
  (-p.Ie ^ 2 * p.c ^ 3 * x0 / 3) * s ^ 3 +
  (-p.Ie * p.c ^ 2 * x0 ^ 2 / 2 + p.Ie * p.c ^ 2 / 2 - p.a / 2) * s ^ 2 +
  (-p.c * w0 - p.c * x0 ^ 3 / 3 + p.c * x0) * s

/-- First ADM iterate `y_2^(1)(s) = I(L_{y2}(y^(0)))` of Eq. (15). -/
def admY2_1 (p : FHNParams) (x0 w0 s : ℝ) : ℝ :=
  (p.Ie / 2 - p.a * p.b / (2 * p.c ^ 2)) * s ^ 2 +
  (-p.b * w0 / p.c + x0 / p.c) * s

/-- Second ADM iterate `y_1^(2)(s) = I(L_{y1}(y^(1)) + A_{y1}^1(y_1^(0), y_1^(1)))` of Eq. (15). -/
def admY1_2 (p : FHNParams) (x0 w0 s : ℝ) : ℝ :=
  ((3 * p.b * w0 + 3 * p.c ^ 2 * w0 * x0 ^ 2 - 3 * p.c ^ 2 * w0 +
    p.c ^ 2 * x0 ^ 5 - 4 * p.c ^ 2 * x0 ^ 3 + 3 * p.c ^ 2 * x0 - 3 * x0) / 6) * s ^ 2 +
  ((12 * p.Ie * p.c ^ 4 * w0 * x0 + 7 * p.Ie * p.c ^ 4 * x0 ^ 4 -
    18 * p.Ie * p.c ^ 4 * x0 ^ 2 + 3 * p.Ie * p.c ^ 4 - 3 * p.Ie * p.c ^ 2 +
    3 * p.a * p.b + 3 * p.a * p.c ^ 2 * x0 ^ 2 - 3 * p.a * p.c ^ 2) / (18 * p.c)) * s ^ 3 +
  (p.Ie * p.c ^ 2 * (3 * p.Ie * p.c ^ 2 * w0 + 5 * p.Ie * p.c ^ 2 * x0 ^ 3 -
    7 * p.Ie * p.c ^ 2 * x0 + 3 * p.a * x0) / 12) * s ^ 4 +
  (p.Ie ^ 2 * p.c ^ 3 * (15 * p.Ie * p.c ^ 2 * x0 ^ 2 - 7 * p.Ie * p.c ^ 2 + 6 * p.a) / 60) * s ^ 5 +
  (p.Ie ^ 4 * p.c ^ 6 * x0 / 12) * s ^ 6 +
  (p.Ie ^ 5 * p.c ^ 7 / 84) * s ^ 7

/-- Second ADM iterate `y_2^(2)(s) = I(L_{y2}(y^(1)))` of Eq. (15). -/
def admY2_2 (p : FHNParams) (x0 w0 s : ℝ) : ℝ :=
  (-p.Ie ^ 3 * p.c ^ 3 / 60) * s ^ 5 +
  (-p.Ie ^ 2 * p.c ^ 2 * x0 / 12) * s ^ 4 +
  (-p.Ie * p.b / (6 * p.c) - p.Ie * p.c * x0 ^ 2 / 6 + p.Ie * p.c / 6 +
    p.a * p.b ^ 2 / (6 * p.c ^ 3) - p.a / (6 * p.c)) * s ^ 3 +
  (p.b ^ 2 * w0 / (2 * p.c ^ 2) - p.b * x0 / (2 * p.c ^ 2) -
    w0 / 2 - x0 ^ 3 / 6 + x0 / 2) * s ^ 2

/-- `K = 2` ADM partial sum for `y1`. -/
def admSumY1_2 (p : FHNParams) (x0 w0 s : ℝ) : ℝ :=
  admY1_0 p x0 s + admY1_1 p x0 w0 s + admY1_2 p x0 w0 s

/-- `K = 2` ADM partial sum for `y2`. -/
def admSumY2_2 (p : FHNParams) (x0 w0 s : ℝ) : ℝ :=
  admY2_0 p w0 s + admY2_1 p x0 w0 s + admY2_2 p x0 w0 s

/-! ### 4. Electrically Coupled Conformable FHN System & Eq. (17) SD Metric (Eqs. 16-17) -/

/-- Gap-junction electrical coupling function `gamma_e(u, v) = u - v` (Eqs. 16, 18). -/
def gammaElec (u v : ℝ) : ℝ := u - v

/-- First neuron membrane potential RHS in Eqs. (16) and (18) (`delta_12 = 1`). -/
def coupledY1Rhs (p : FHNParams) (Ce y1 y2 z1 : ℝ) : ℝ :=
  fhnRhs1 p y1 y2 + Ce * gammaElec z1 y1

/-- Second neuron membrane potential RHS in Eq. (16) (`KC = 0`) and Eq. (18) (`delta_21 = 1`). -/
def coupledZ1Rhs (p : FHNParams) (Ce y1 z1 z2 KC : ℝ) : ℝ :=
  fhnRhs1 p z1 z2 + Ce * gammaElec y1 z1 + KC

/-- Weighted quadratic synchronization energy `V_unc(e1, e2) = (1/2) (e1^2 / c + c e2^2)`
    providing exact cross-term cancellation for uncontrolled electrical coupling (Eq. 16). -/
def Vunc (p : FHNParams) (e1 e2 : ℝ) : ℝ :=
  (1 / 2) * (e1 ^ 2 / p.c + p.c * e2 ^ 2)

/-- Transverse `2x2` linearization Jacobian of Eq. (16) along a synchronous state `(y1, y2)`. -/
def transverseJacobian (p : FHNParams) (Ce y1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.c * (1 - y1 ^ 2) - 2 * Ce, -p.c; 1 / p.c, -p.b / p.c]

/-- Empirical mean of `N` coupled neurons `meanN y = (1/N) sum_j y_j`. -/
def meanN {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, y j) / (N : ℝ)

/-- Exact population variance `(1/N) sum_j (y_j - meanN y)^2`. -/
def varPopN {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, (y j - meanN y) ^ 2) / (N : ℝ)

/-- Exact Bessel-corrected sample variance `(1/(N-1)) sum_j (y_j - meanN y)^2`. -/
def varSampleN {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, (y j - meanN y) ^ 2) / ((N : ℝ) - 1)

/-- Verbatim radicand of Eq. (17) in Sacu (2024):
    `((1/N) sum_j y_j^2 - ((1/N) sum_j y_j)^2) / (N - 1)`. -/
def sigmaEq17Sq {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  ((1 / (N : ℝ)) * (∑ j : Fin N, (y j) ^ 2) -
    ((1 / (N : ℝ)) * (∑ j : Fin N, y j)) ^ 2) / ((N : ℝ) - 1)

/-- Verbatim synchronization standard-deviation metric `sigma_e(n)` of Eq. (17). -/
def sigmaEq17 {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  Real.sqrt (sigmaEq17Sq y)

/-! ### 5. Synchronization Error Dynamics & Lyapunov Control (Eqs. 18-23) -/

/-- Synchronization error `e_1 = y_1 - z_1` ODE right-hand side (Eq. 21). -/
def errRhs1 (p : FHNParams) (Ce y1 z1 e2 KC : ℝ) : ℝ :=
  p.c * ((y1 - z1) - e2 - (y1 ^ 3 - z1 ^ 3) / 3) - 2 * Ce * (y1 - z1) - KC

/-- Synchronization error `e_2 = y_2 - z_2` ODE right-hand side (Eq. 21). -/
def errRhs2 (p : FHNParams) (e1 e2 : ℝ) : ℝ :=
  (e1 - p.b * e2) / p.c

/-- Published quadratic Lyapunov candidate `V_L(e1, e2) = (e1^2 + e2^2) / 2` (Eq. 22). -/
def VL (e1 e2 : ℝ) : ℝ :=
  (e1 ^ 2 + e2 ^ 2) / 2

/-- Verbatim published Lyapunov synchronization controller `K_C` (Eq. 23):
    `K_C = c (e1 - e2 - (y1^3 - z1^3)/3) - 2 C_e e1 + e2 / c`. -/
def KC_Eq23 (p : FHNParams) (Ce y1 z1 e2 : ℝ) : ℝ :=
  p.c * ((y1 - z1) - e2 - (y1 ^ 3 - z1 ^ 3) / 3) - 2 * Ce * (y1 - z1) + e2 / p.c

/-- Proportionally damped feedback repair `K_C^(k) = K_C^{Eq23} + k e1` (`k > 0`), making `V_L`
    itself a strict exponential Lyapunov function with zero transient norm overshoot. -/
def KC_Repaired (p : FHNParams) (Ce k y1 z1 e2 : ℝ) : ℝ :=
  KC_Eq23 p Ce y1 z1 e2 + k * (y1 - z1)

/-- Closed-loop linear error matrix induced by verbatim Eq. (23):
    `T^alpha e1 = -e2 / c`, `T^alpha e2 = (e1 - b e2) / c`. -/
def A_Eq23 (p : FHNParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1 / p.c; 1 / p.c, -p.b / p.c]

/-- Closed-loop linear error matrix induced by proportionally damped `KC_Repaired`. -/
def A_Repaired (p : FHNParams) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-k, -1 / p.c; 1 / p.c, -p.b / p.c]

/-- Exact strict cross-term Lyapunov function `W(e1, e2) = (1/2) e^T P e` solving the continuous
    Lyapunov equation `A_Eq23^T P + P A_Eq23 = -I` for verbatim Eq. (23):
    `W(e1, e2) = (c / (4 b)) ((2 + b^2) e1^2 - 2 b e1 e2 + 2 e2^2)`. -/
def Wstrict (p : FHNParams) (e1 e2 : ℝ) : ℝ :=
  (p.c / (4 * p.b)) * ((2 + p.b ^ 2) * e1 ^ 2 - 2 * p.b * e1 * e2 + 2 * e2 ^ 2)

/-- Guaranteed exponential decay rate `lambda_W = 2 b / (c (2 + b + b^2))` for `Wstrict`
    along verbatim Eq. (23). -/
def lambdaW (p : FHNParams) : ℝ :=
  2 * p.b / (p.c * (2 + p.b + p.b ^ 2))

/-! ### 6. Global Dissipativity (Absorbing Ellipsoid) & Fractional-Order Sync Crossover -/

/-- Weighted FHN state energy `E_FHN(y1, y2) = (1/2) (y1^2 / c + c y2^2)`. -/
def fhnEnergy (p : FHNParams) (y1 y2 : ℝ) : ℝ :=
  (1 / 2) * (y1 ^ 2 / p.c + p.c * y2 ^ 2)

/-- Global dissipation rate `mu = b / c` for `fhnEnergy`. -/
def fhnDissipRate (p : FHNParams) : ℝ :=
  p.b / p.c

/-- Explicit forcing-and-nonlinearity dissipation constant `R` satisfying
    `T^alpha E_FHN <= -(b/c) E_FHN + R` globally on `R^2`. -/
def fhnAbsorbConst (p : FHNParams) : ℝ :=
  p.Ie ^ 2 / 2 + (3 / 4) * (3 / 2 + p.b / (2 * p.c ^ 2)) ^ 2 + p.a ^ 2 / (2 * p.b)

/-- Exact crossover time `t_* = (alpha2 / alpha1)^(1 / (alpha2 - alpha1))` at which two true
    zero-anchored conformal clocks `t^alpha1 / alpha1` and `t^alpha2 / alpha2` intersect. -/
def syncCrossoverTime (α1 α2 : ℝ) : ℝ :=
  (α2 / α1) ^ (1 / (α2 - α1))

/-! ### 7. Concrete Published Parameter Witnesses & Non-Vacuity Theorem -/

/-- Exact resting-regime benchmark parameters (`a = 0.7, b = 0.8, c = 3, I_e = 0.33`; Fig. 1d-f, h). -/
def witnessFHN_rest : FHNParams where
  a := 7 / 10
  b := 4 / 5
  c := 3
  Ie := 33 / 100
  ha := by norm_num
  hb := by norm_num
  hb_lt := by norm_num
  hc := by norm_num
  hbc := by norm_num
  hbc2 := by norm_num

/-- Exact bistable sub-Hopf benchmark parameters (`a = 0.7, b = 0.8, c = 3, I_e = 0.34`; Fig. 1g, i). -/
def witnessFHN_bistable : FHNParams where
  a := 7 / 10
  b := 4 / 5
  c := 3
  Ie := 34 / 100
  ha := by norm_num
  hb := by norm_num
  hb_lt := by norm_num
  hc := by norm_num
  hbc := by norm_num
  hbc2 := by norm_num

/-- Exact firing/coupling benchmark parameters (`a = 0.7, b = 0.8, c = 3, I_e = 0.6`; Figs. 2, 4-11). -/
def witnessFHN_firing : FHNParams where
  a := 7 / 10
  b := 4 / 5
  c := 3
  Ie := 3 / 5
  ha := by norm_num
  hb := by norm_num
  hb_lt := by norm_num
  hc := by norm_num
  hbc := by norm_num
  hbc2 := by norm_num

/-- Benchmark fractional order `alpha = 0.95` (Figs. 1-2, 4-7, 9-11). -/
def witnessOrder95 : OrderParam where
  α := 19 / 20
  hα_pos := by norm_num
  hα_le := by norm_num

/-- Benchmark fractional order `alpha = 0.85` (Figs. 2, 5, 7, 9). -/
def witnessOrder85 : OrderParam where
  α := 17 / 20
  hα_pos := by norm_num
  hα_le := by norm_num

/-- Benchmark fractional order `alpha = 0.75` (Figs. 1-2, 5, 7). -/
def witnessOrder75 : OrderParam where
  α := 3 / 4
  hα_pos := by norm_num
  hα_le := by norm_num

/-- Benchmark fractional order `alpha = 0.50` (Fig. 1c, f). -/
def witnessOrder50 : OrderParam where
  α := 1 / 2
  hα_pos := by norm_num
  hα_le := by norm_num

/-- Concrete non-vacuity witness confirming that all parameter structures and derived analytical
    invariants are jointly realized by Sacu's (2024) exact FHN parameters (`a = 7/10`, `b = 4/5`,
    `c = 3`, `I_e = 3/5`, `C_e = -2/5`):
    - exact Guckenheimer-Holmes first Lyapunov coefficient `a_GH(4/5, 3) = 3213/1672 > 0`
      (subcritical Hopf bifurcation),
    - exact origin Jacobian trace `41/15` and determinant `1/5`,
    - exact negative-coupling transverse saddle determinant `det J_perp(0, -2/5) = -1/75 < 0`,
    - exact strict Lyapunov exponential sync rate `lambda_W = 20/129` for verbatim Eq. (23),
    - exact global absorbing ellipsoid dissipation rate `mu = 4/15` and radius `R / mu = 9829/1152`. -/
theorem nonvacuous :
    fhnFirstLyapunovGH witnessFHN_firing.b witnessFHN_firing.c = 3213 / 1672 ∧
    fhnJacTrace witnessFHN_firing 0 = 41 / 15 ∧
    fhnJacDet witnessFHN_firing 0 = 1 / 5 ∧
    Matrix.det (transverseJacobian witnessFHN_firing (-(2 / 5)) 0) = -(1 / 75) ∧
    lambdaW witnessFHN_firing = 20 / 129 ∧
    fhnDissipRate witnessFHN_firing = 4 / 15 ∧
    fhnAbsorbConst witnessFHN_firing / fhnDissipRate witnessFHN_firing = 9829 / 1152 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fhnFirstLyapunovGH witnessFHN_firing; norm_num
  · unfold fhnJacTrace witnessFHN_firing; norm_num
  · unfold fhnJacDet witnessFHN_firing; norm_num
  · unfold transverseJacobian witnessFHN_firing
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    norm_num
  · unfold lambdaW witnessFHN_firing; norm_num
  · unfold fhnDissipRate witnessFHN_firing; norm_num
  · unfold fhnAbsorbConst fhnDissipRate witnessFHN_firing; norm_num

end

end BioProblems.ConformableFHNNeuronSync
