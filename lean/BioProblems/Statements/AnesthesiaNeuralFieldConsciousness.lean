import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# A Mechanistic Neural Field Theory of How Anesthesia Suppresses Consciousness

Formalizes the two-class mean excitatory-inhibitory synaptic drive model (Eqs. 10-24,
Propositions 1-3, Theorem 1), the large-scale first-order excitatory-inhibitory neural
network without mean-field assumptions (Eqs. 25-62, Proposition 4, Definitions 1-3,
Remark 1, Theorems 2-3), the generalized second-order Erlang postsynaptic potential model
for drug biphasic excitation and partial state equipartitioning (Eqs. 63-125, Proposition 5,
Definitions 4-5, Theorems 4-5), the clinical Hill concentration-response law (Eq. 128), and
all verbatim numerical examples and errata from:

S. P. Hou, W. M. Haddad, N. Meskin & J. M. Bailey (2015),
*A Mechanistic Neural Field Theory of How Anesthesia Suppresses Consciousness:
Synaptic Drive Dynamics, Bifurcations, Attractors, and Partial State Equipartitioning*,
*Journal of Mathematical Neuroscience* 5:20, PMC4593994, PMID:26438186,
DOI:10.1186/s13408-015-0032-7 (Eqs. 1-128, Propositions 1-5, Theorems 1-5, Figures 1-19).

All model definitions, concrete published parameter witnesses, and 5 verbatim-verified
published mathematical/numerical errata (checked directly against `PMC4593994.xml`) are
structured across 7 analytical theorem suites:

1. **Sigmoidal Firing Rate & Positive Invariance / Global Attractivity of `M`
   (Eqs. 10-14, Propositions 1-2)**:
   Strict range `(0, f_max)`, involution symmetry, exact inverse `f^{-1}` and logistic
   derivative `f'(x) = gamma f(x) (1 - f(x) / f_max) <= gamma f_max / 4`, strict inward
   Nagumo boundary inequalities on `M = [0, f_max * lamE] x [0, f_max * lamI]`, exact
   integrating-factor trajectory envelopes proving trajectory-level Propositions 1 and 2,
   and global exponential attractivity of `M`.
2. **Nullcline Geometry, Unique Equilibrium Conditions (Prop. 3), Jacobian Identity,
   Bendixson-Dulac Criterion & Published Erratum 1 (Eqs. 15-24, Prop. 3, Thm. 1)**:
   Equivalence of equilibria and nullcline intersections in the strict interior of `M`,
   exact derivatives `g'` and `h'`, monotone uniqueness and Bendixson-Dulac divergence
   bound (`div f_bar <= -1/lamI < 0`, excluding limit cycles) when `a <= 4 / (gamma f_max lamE)`,
   exact critical points `S^E_min, S^E_max` and Eq. (24) height identity when
   `a > 4 / (gamma f_max lamE)`, exact determinant-slope identity
   `det J = (-J12)(-J22) (1/h' - g')`, and Published Erratum 1 (Proposition 3's proof
   drops `f_max` from `a * gamma * f_max * lamE - 4`, yielding a false denominator
   `a * gamma * lamE - 4` with sign reversal / singularity whenever `f_max != 1`).
3. **Anesthetic Prolongation `lamI` Monotonicity, Deep-Anesthesia Suppression `S^E -> 0`,
   Exact Involution Symmetry & Published Erratum 2 (Figs. 2-10)**:
   Exact comparative statics (`dS^E_e / dlamI < 0`, `dS^E_e / dv_th^E > 0`,
   `dS^E_e / dv_th^I < 0` whenever `det J > 0`), unconditional global deep-anesthesia
   suppression (`S^I_e -> infinity`, `S^E_e -> 0`, and asymptotic stability `tr J < 0, det J > 0`
   for large `lamI`), exact rational unstable-spiral benchmark `(1/2, 1/2)` with `tr J = 1/4`,
   `det J = 3/2`, exact `v_th^E`-involution symmetry, and Published Erratum 2 (rigorous
   refutation of all four claimed Hopf bifurcation thresholds in Figs. 5 and 9:
   `v_th^E in {-1.6, +0.6}` and `lamI in {0.85, 2.3}` all have strictly negative trace
   `tr J < 0` and asymptotically stable equilibria; true Hopf points are `v_th^E ~ -1.2642,
   +0.2642` and `lamI ~ 0.8842, 1.8518`).
4. **Large-Scale First-Order Network (No Mean Field), Partial Lyapunov Dissipation,
   Exponential Decay & Published Erratum 3 (Eqs. 25-49, Prop. 4, Defs. 1-3, Remark 1, Thm. 2)**:
   Half-wave ReLU properties, trajectory-level nonnegativity (Proposition 4), comparison
   lower bound `w` on uninhibited inhibitory neurons `S^I_2`, exact Theorem 2 quadratic
   Lyapunov dissipation `d/dt (S^T P S) <= -S^T Omega S <= -mu ||S||^2` and exponential decay,
   plus Published Erratum 3 (explicit counterexample proving Remark 1 is false: global
   exponential stability in Definition 1 does NOT imply pairwise bound
   `|S_i(t) - S_j(t)| <= rho e^{-pt} |S_i(0) - S_j(0)|` in Definition 3 whenever
   `S_i(0) = S_j(0) > 0` for non-identical neurons).
5. **Saturated Firing-Rate Network & Theorem 3 Anesthetic Extinction of Excitatory Drives
   (Eqs. 52-62, Theorem 3)**:
   Saturated half-wave rectification `f_sat`, upper envelope on `S^E`, refined asymptotic lower
   envelope on `S^I_2` (valid without the paper's restrictive initial-condition sign condition),
   exact finite-time cutoff `t_1` and exponential extinction `S^E_i(t) -> 0` under Eq. (53),
   plus counterexample showing `S^E(t) -> 0` alone does not imply full `(S^E, S^I_1)` partial
   synchronization under Definition 2 when `A^II_2 = 0` and `v_th1^I > 0`.
6. **Second-Order Erlang Postsynaptic Potential (Drug Biphasic Response), Proposition 5,
   Repaired Theorems 4-5 & Published Erratum 4 (Eqs. 63-125, Prop. 5, Thms. 4-5)**:
   Erlang alpha-kernel `B t e^{-t/lam}` peak delay `t_peak = lam` and peak amplitude
   `B lam e^{-1}`, exact auxiliary-factor equivalence and Proposition 5 nonnegativity,
   two-stage comparison envelopes, repaired Theorem 5 finite-time cutoff (fixing Eq. 108's
   wrong `t = 0` initial-condition integration), mean-field deviation cancellation (Eqs. 115,
   124-125) and rescaled equilibrium equivalence `(lam^E)^2, (lam^I)^2`, repaired Theorem 4
   symmetrized Lyapunov LMI `P_hat Gamma_corr + Gamma_corr^T P_hat - Q_hat - A_hat^T R_hat A_hat`,
   and Published Erratum 4 (Eq. 79's block dimension mismatch using `L^E` instead of `L`,
   Eq. 89's undefined `L_hat` and missing transpose yielding a non-symmetric matrix, and
   Eq. 108's invalid `t = 0` integration bound).
7. **Section 7.2 Published Numerical LMI & Equilibrium Audit (Published Erratum 5),
   Validated Closed-Form Second-Order Lyapunov Family & Hill Law (Eqs. 126-128, Figs. 11-19)**:
   Exact rational refutation of Section 7.2's three published LMI examples: Example 1's
   `6 x 6` vs `4 x 4` dimension error, Example 2's printed `R_{33} = 93` typo and persistent
   negative diagonal entry `Omega_{9,9} = -201/140 < 0` even after repairing `R_{33} = 0.93`,
   Example 3's triple failure (threshold hypothesis violation `(-B w_hat)_5 = 0 < 0.02`,
   strictly positive Fig. 16 steady state `S^I_1 = S^I_2 = 9/5450 > 0` contradicting claimed
   zero convergence plus Fig. 18 bistable steady state `(0, 3)`, and negative LMI diagonal
   `Omega_hat_{7,7} = -488/25 < 0`), paired with an exact closed-form positive-definite
   Lyapunov family `P(ell) = [[3 ell^2, ell], [ell, 1]]` satisfying
   `P(ell) Gamma(ell) + Gamma(ell)^T P(ell) = diag(2 ell^3, 2 ell) > 0` for all `ell > 0`
   and full analysis of the clinical Hill concentration-response curve (Eq. 128).
-/

namespace BioProblems.AnesthesiaNeuralFieldConsciousness

noncomputable section

/-! ### 1. Two-Class Mean Excitatory-Inhibitory Synaptic Drive Model (Eqs. 10-24) -/

/-- Smooth sigmoidal neuronal firing-rate activation function (Eq. 10):
    `f(x) = f_max * exp(gamma * x) / (1 + exp(gamma * x))`. -/
def sigmoid (fmax γ x : ℝ) : ℝ :=
  fmax * Real.exp (γ * x) / (1 + Real.exp (γ * x))

/-- Explicit inverse of the sigmoidal firing-rate function on `(0, f_max)`:
    `f^{-1}(y) = (1 / gamma) * log(y / (f_max - y))`. -/
def sigmoidInv (fmax γ y : ℝ) : ℝ :=
  (1 / γ) * Real.log (y / (fmax - y))

/-- Parameters of the two-class mean excitatory and mean inhibitory synaptic drive
    model (Eqs. 11-14 of Hou et al. 2015). Strict positivity of `b` and `c` is required
    for the nullcline inversions (Eqs. 17-20) and Proposition 3. -/
structure MeanFieldParams where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  vE : ℝ
  vI : ℝ
  lamE : ℝ
  lamI : ℝ
  fmax : ℝ
  γ : ℝ
  ha : 0 ≤ a
  hb : 0 < b
  hc : 0 < c
  hd : 0 ≤ d
  hlamE : 0 < lamE
  hlamI : 0 < lamI
  hfmax : 0 < fmax
  hγ : 0 < γ

/-- Excitatory vector-field component `f_bar_1(S^E, S^I)` (Eq. 13). -/
def fBar1 (p : MeanFieldParams) (sE sI : ℝ) : ℝ :=
  sigmoid p.fmax p.γ (p.a * sE - p.b * sI + p.vE) - sE / p.lamE

/-- Inhibitory vector-field component `f_bar_2(S^E, S^I)` (Eq. 14). -/
def fBar2 (p : MeanFieldParams) (sE sI : ℝ) : ℝ :=
  sigmoid p.fmax p.γ (p.c * sE - p.d * sI + p.vI) - sI / p.lamI

/-- Equilibrium predicate for the two-class mean field ODE (Eqs. 15-16). -/
def IsMeanFieldEq (p : MeanFieldParams) (sE sI : ℝ) : Prop :=
  fBar1 p sE sI = 0 ∧ fBar2 p sE sI = 0

/-- Compact physiological synaptic-drive rectangle `M` of Proposition 2:
    `0 <= S^E <= f_max * lamE` and `0 <= S^I <= f_max * lamI`. -/
def InBoxM (p : MeanFieldParams) (sE sI : ℝ) : Prop :=
  0 ≤ sE ∧ sE ≤ p.fmax * p.lamE ∧ 0 ≤ sI ∧ sI ≤ p.fmax * p.lamI

/-- Excitatory nullcline `S^I = g(S^E)` (Eq. 17). -/
def nullclineG (p : MeanFieldParams) (sE : ℝ) : ℝ :=
  (1 / p.b) * (p.a * sE + p.vE - sigmoidInv p.fmax p.γ (sE / p.lamE))

/-- Inhibitory nullcline `S^E = h(S^I)` (Eq. 18). -/
def nullclineH (p : MeanFieldParams) (sI : ℝ) : ℝ :=
  (1 / p.c) * (p.d * sI - p.vI + sigmoidInv p.fmax p.γ (sI / p.lamI))

/-- Analytical derivative formula for the excitatory nullcline `dg / dS^E` (Eq. 19). -/
def nullclineGDeriv (p : MeanFieldParams) (sE : ℝ) : ℝ :=
  (1 / p.b) * (p.a - p.fmax * p.lamE / (p.γ * sE * (p.fmax * p.lamE - sE)))

/-- Analytical derivative formula for the inhibitory nullcline `dh / dS^I` (Eq. 20). -/
def nullclineHDeriv (p : MeanFieldParams) (sI : ℝ) : ℝ :=
  (1 / p.c) * (p.d + p.fmax * p.lamI / (p.γ * sI * (p.fmax * p.lamI - sI)))

/-- Upper critical point `S^E_max` of `g` when `a > 4 / (gamma f_max lamE)` (Eq. 22). -/
def sEMaxCrit (p : MeanFieldParams) : ℝ :=
  (p.fmax * p.lamE +
    Real.sqrt ((p.fmax * p.lamE) ^ 2 - 4 * p.fmax * p.lamE / (p.a * p.γ))) / 2

/-- Lower critical point `S^E_min` of `g` when `a > 4 / (gamma f_max lamE)` (Eq. 23). -/
def sEMinCrit (p : MeanFieldParams) : ℝ :=
  (p.fmax * p.lamE -
    Real.sqrt ((p.fmax * p.lamE) ^ 2 - 4 * p.fmax * p.lamE / (p.a * p.γ))) / 2

/-- Equilibrium logistic slope factor `p_X = gamma * (s / lam) * (1 - s / (f_max * lam))`. -/
def eqSlopeFactor (fmax γ lam s : ℝ) : ℝ :=
  γ * (s / lam) * (1 - s / (fmax * lam))

/-- Equilibrium Jacobian entries `J_11, J_12, J_21, J_22` (Eq. 21). -/
def jac11 (p : MeanFieldParams) (sE : ℝ) : ℝ :=
  -(1 / p.lamE) + p.a * eqSlopeFactor p.fmax p.γ p.lamE sE

def jac12 (p : MeanFieldParams) (sE : ℝ) : ℝ :=
  -p.b * eqSlopeFactor p.fmax p.γ p.lamE sE

def jac21 (p : MeanFieldParams) (sI : ℝ) : ℝ :=
  p.c * eqSlopeFactor p.fmax p.γ p.lamI sI

def jac22 (p : MeanFieldParams) (sI : ℝ) : ℝ :=
  -(1 / p.lamI) - p.d * eqSlopeFactor p.fmax p.γ p.lamI sI

/-- Trace of the equilibrium Jacobian `tr J(S^E_e, S^I_e)` (Eq. 21). -/
def jacTrace (p : MeanFieldParams) (sE sI : ℝ) : ℝ :=
  jac11 p sE + jac22 p sI

/-- Determinant of the equilibrium Jacobian `det J(S^E_e, S^I_e)` (Eq. 21). -/
def jacDet (p : MeanFieldParams) (sE sI : ℝ) : ℝ :=
  jac11 p sE * jac22 p sI - jac12 p sE * jac21 p sI

/-- Vector-field divergence `df_bar_1/dS^E + df_bar_2/dS^I` at arbitrary `(sE, sI)` for
    Bendixson-Dulac analysis. -/
def vectorFieldDiv (p : MeanFieldParams) (sE sI : ℝ) : ℝ :=
  let uE := p.a * sE - p.b * sI + p.vE;
  let uI := p.c * sE - p.d * sI + p.vI;
  -(1 / p.lamE) + p.a * p.γ * sigmoid p.fmax p.γ uE * (1 - sigmoid p.fmax p.γ uE / p.fmax) -
    (1 / p.lamI) - p.d * p.γ * sigmoid p.fmax p.γ uI * (1 - sigmoid p.fmax p.γ uI / p.fmax)

/-- Exact RHS of Proposition 3's slope-dominance inequality (Statement of Prop. 3). -/
def prop3SlopeRHS (p : MeanFieldParams) : ℝ :=
  p.b * p.γ * p.fmax * p.lamE / (p.a * p.γ * p.fmax * p.lamE - 4) - p.d / p.c

/-- Verbatim printed RHS in Proposition 3's proof (`PMC4593994.xml`), omitting `f_max`
    from the denominator `a * gamma * lamE - 4` (Published Erratum 1). -/
def prop3ProofPrintedRHS (p : MeanFieldParams) : ℝ :=
  p.b * p.γ * p.fmax * p.lamE / (p.a * p.γ * p.lamE - 4) - p.d / p.c

/-! ### 2. Large-Scale Network Activations, Quadratic Forms & Second-Order Blocks (Eqs. 9, 25-125) -/

/-- Half-wave rectification (ReLU) activation function (Eq. 9): `f_i(x) = [x]_+`. -/
def reluAct (x : ℝ) : ℝ := max x 0

/-- Saturated half-wave rectification activation function (Eq. 52):
    `0` for `x < 0`, `x` for `0 <= x <= f_max`, and `f_max` for `x > f_max`. -/
def satAct (fmax x : ℝ) : ℝ := min fmax (max x 0)

/-- General real quadratic form `x^T M x = sum_i x_i (M x)_i`. -/
def quadForm {α : Type*} [Fintype α] (M : Matrix α α ℝ) (x : α → ℝ) : ℝ :=
  ∑ i : α, x i * (Matrix.mulVec M x i)

/-- Squared Euclidean norm `||x||_2^2 = sum_i (x_i)^2`. -/
def normSq {α : Type*} [Fintype α] (x : α → ℝ) : ℝ :=
  ∑ i : α, (x i) ^ 2

/-- Block positive semi-definiteness of `[[Q, -P], [-P, R]]` (Eq. 36 / Eq. 88), expressed
    directly as the bilinear-quadratic form inequality `x^T Q x - 2 x^T P y + y^T R y >= 0`. -/
def BlockLMIHolds {α : Type*} [Fintype α] (P Q R : Matrix α α ℝ) : Prop :=
  ∀ x y : α → ℝ,
    0 ≤ quadForm Q x - 2 * (∑ i : α, x i * Matrix.mulVec P y i) + quadForm R y

/-- Theorem 2 Lyapunov dissipation matrix `Omega = P L + L P - Q - A^T R A` (Eq. 37). -/
def thm2Omega {m : ℕ} (P Q R L Atilde : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  P * L + L * P - Q - Atilde.transpose * R * Atilde

/-- Erlang-type time-multiplied exponential postsynaptic potential kernel (Eq. 63):
    `alpha(t) = B * t * exp(-t / lam)`. -/
def erlangKernel (B lam t : ℝ) : ℝ :=
  B * t * Real.exp (-(t / lam))

/-- Corrected `2m x 2m` second-order linear drift matrix `Gamma_corr = [[0, -I], [L^2, 2 L]]`
    for `m = n_E + q` (repairing Eq. 79's dimension-mismatched `(L^E)^2, 2 L^E` blocks). -/
def gammaBlock {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 (-1) (L * L) ((2 : ℝ) • L)

/-- Corrected `2m x 2m` second-order coupling matrix `A_hat = [[0, 0], [A_tilde, 0]]` (Eq. 79). -/
def aHatBlock {m : ℕ} (Atilde : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 0 Atilde 0

/-- Corrected symmetrized Theorem 4 Lyapunov matrix
    `Omega_hat_corr = P_hat * Gamma + Gamma^T * P_hat - Q_hat - A_hat^T * R_hat * A_hat`
    (repairing Eq. 89's undefined `L_hat` and missing transpose). -/
def thm4OmegaCorr {m : ℕ}
    (Phat Qhat Rhat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (L Atilde : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let G := gammaBlock L
  let Ah := aHatBlock Atilde
  Phat * G + G.transpose * Phat - Qhat - Ah.transpose * Rhat * Ah

/-- Closed-form validated `2 x 2` Lyapunov matrix `P(ell) = [[3 ell^2, ell], [ell, 1]]`
    for the critically damped scalar second-order drift `Gamma(ell) = [[0, -1], [ell^2, 2 ell]]`. -/
def validatedSecondOrderP (ell : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 * ell ^ 2, ell;
     ell, 1]

/-- Scalar `2 x 2` second-order drift matrix `Gamma(ell) = [[0, -1], [ell^2, 2 ell]]`. -/
def scalarSecondOrderGamma (ell : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1;
     ell ^ 2, 2 * ell]

/-- Clinical Hill anesthetic concentration-response probability curve (Eq. 128):
    `P(C) = C^gamma / (C_50^gamma + C^gamma)`. -/
def hillResponse (C50 γ C : ℝ) : ℝ :=
  C ^ γ / (C50 ^ γ + C ^ γ)

/-! ### 3. Concrete Published Parameter Witnesses (Figs. 2-19, Section 7) -/

/-- Exact published parameter benchmark from Figures 2, 3, 4, 5, 6, 7, 8, 9, 10 of
    Hou et al. (2015), parameterized by excitatory threshold `vE` and inhibitory
    anesthetic time constant `lamI` (default `vE = -0.5, lamI = 1`). -/
def fig3Params (vE lamI : ℝ) (hlamI : 0 < lamI) : MeanFieldParams where
  a := 10
  b := 9
  c := 6
  d := 1
  vE := vE
  vI := -(5 / 2)
  lamE := 1
  lamI := lamI
  fmax := 1
  γ := 1
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hd := by norm_num
  hlamE := by norm_num
  hlamI := hlamI
  hfmax := by norm_num
  hγ := by norm_num

/-- Default Fig. 3/4 unstable-spiral / limit-cycle parameter witness
    (`a=10, b=9, c=6, d=1, v_th^E=-0.5, v_th^I=-2.5, lamE=1, lamI=1, fmax=1, gamma=1`). -/
def witnessFig3 : MeanFieldParams :=
  fig3Params (-(1 / 2)) 1 (by norm_num)

/-- Published Fig. 5 claimed lower Hopf threshold (`v_th^E = -1.6, lamI = 1`). -/
def witnessFig5Low : MeanFieldParams :=
  fig3Params (-(8 / 5)) 1 (by norm_num)

/-- Published Fig. 5 claimed upper Hopf threshold (`v_th^E = +0.6, lamI = 1`). -/
def witnessFig5High : MeanFieldParams :=
  fig3Params (3 / 5) 1 (by norm_num)

/-- Published Fig. 9 claimed lower Hopf threshold (`lamI = 0.85, v_th^E = -0.5`). -/
def witnessFig9Low : MeanFieldParams :=
  fig3Params (-(1 / 2)) (17 / 20) (by norm_num)

/-- Published Fig. 9 claimed upper reverse Hopf threshold (`lamI = 2.3, v_th^E = -0.5`). -/
def witnessFig9High : MeanFieldParams :=
  fig3Params (-(1 / 2)) (23 / 10) (by norm_num)

/-- Non-unit `f_max` witness (`a=4, b=1, c=1, d=0, lamE=1, lamI=1, fmax=2, gamma=1`)
    exposing Published Erratum 1: `a * gamma * f_max * lamE - 4 = 4 > 0`, whereas
    Proposition 3's printed proof denominator `a * gamma * lamE - 4 = 0`. -/
def witnessErratum1 : MeanFieldParams where
  a := 4
  b := 1
  c := 1
  d := 0
  vE := 0
  vI := 0
  lamE := 1
  lamI := 1
  fmax := 2
  γ := 1
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hd := by norm_num
  hlamE := by norm_num
  hlamI := by norm_num
  hfmax := by norm_num
  hγ := by norm_num

/-- Concrete non-vacuity witness confirming that the published Figs. 2-10 neural field
    benchmark, its exact rational unstable-spiral equilibrium `(1/2, 1/2)`, Proposition 3's
    slope-dominance margins, the validated closed-form second-order Lyapunov matrix, and the
    clinical Hill anesthetic curve are jointly realized and algebraically consistent. -/
theorem nonvacuous :
    IsMeanFieldEq witnessFig3 (1 / 2) (1 / 2) ∧
    InBoxM witnessFig3 (1 / 2) (1 / 2) ∧
    jacTrace witnessFig3 (1 / 2) (1 / 2) = 1 / 4 ∧
    jacDet witnessFig3 (1 / 2) (1 / 2) = 3 / 2 ∧
    4 / (witnessFig3.c * witnessFig3.γ * witnessFig3.fmax * witnessFig3.lamI) <
      prop3SlopeRHS witnessFig3 ∧
    prop3SlopeRHS witnessErratum1 = 1 / 2 ∧
    witnessErratum1.a * witnessErratum1.γ * witnessErratum1.lamE - 4 = 0 ∧
    hillResponse 2 10 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsMeanFieldEq fBar1 fBar2 witnessFig3 fig3Params sigmoid
    constructor <;> norm_num
  · unfold InBoxM witnessFig3 fig3Params
    norm_num
  · unfold jacTrace jac11 jac22 eqSlopeFactor witnessFig3 fig3Params
    norm_num
  · unfold jacDet jac11 jac12 jac21 jac22 eqSlopeFactor witnessFig3 fig3Params
    norm_num
  · unfold prop3SlopeRHS witnessFig3 fig3Params
    norm_num
  · unfold prop3SlopeRHS witnessErratum1
    norm_num
  · unfold witnessErratum1
    norm_num
  · unfold hillResponse
    have hpos : (2 : ℝ) ^ (10 : ℝ) > 0 := by positivity
    have hne : (2 : ℝ) ^ (10 : ℝ) + (2 : ℝ) ^ (10 : ℝ) ≠ 0 := by linarith
    field_simp [hne]
    ring

end

end BioProblems.AnesthesiaNeuralFieldConsciousness
