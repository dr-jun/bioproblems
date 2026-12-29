import Mathlib

/-!
# Lyapunov Function PDEs Method to the Stability of Some Chemical Reaction Networks

Formal specification for Lu and Gao (2020), arXiv:2005.01146 (math.DS).
Encodes the Lyapunov PDE dissipation theorem (Property 1, L214-L235), complex-balanced-
producing (CBP) diagonal scaling conjugacy of the pseudo-Helmholtz Lyapunov function
(Definition df:CBP-CRNs and Proposition CBP-CRNstability, L314-L327, L418), local stability
of the 1D CBP example 2 S_1 -> S_1, 0 -> S_1 and root characterization of h_1(x, u)
(L432-L437, L690-L692), compound CBP-l additive Lyapunov separability (Lemma lemmaGao,
L630), and formal verification of the two published errata in L436-L437 (inverted k_1/k_2
ratio) and L163 (omitted rate constant k_i).
-/

namespace BioProblems.LyapunovPDEChemicalReactionStability

/-- Scalar pseudo-Helmholtz summand psi(a, b) = a - b - b * log(a / b) for a, b > 0. -/
noncomputable def pseudoHelmholtzTerm (a b : ℝ) : ℝ :=
  a - b - b * Real.log (a / b)

/-- Scaled CBP pseudo-Helmholtz Lyapunov function G_tilde(x_tilde) = G(D x_tilde) (L418). -/
noncomputable def scaledLyapunov {n : ℕ} (xStar D xTilde : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, pseudoHelmholtzTerm (xStar j) (D j * xTilde j)

/-- 1D CBP example ODE drift dx/dt = k2 - 4 * k1 * x^2 (L432-L435). -/
def cbp1DDrift (k1 k2 x : ℝ) : ℝ :=
  k2 - 4 * k1 * x ^ 2

/-- Rational function h1(x1, x2, u) = x1^2 * (1 + u) - 2 * x2 / u (L690). -/
noncomputable def h1Func (x1 x2 u : ℝ) : ℝ :=
  x1 ^ 2 * (1 + u) - 2 * x2 / u

/-- Statement 1: Lyapunov PDE dissipation theorem (Property 1, L214-L235):
    if R_i > 0 and sum_i R_i (1 - exp(d_i)) = 0, then f_dot = sum_i R_i d_i <= 0,
    with strict inequality f_dot < 0 whenever some d_i != 0. -/
def StatementLyapunovPDEDissipation : Prop :=
  ∀ {r : ℕ} (R d : Fin r → ℝ),
    (∀ i, 0 < R i) →
    (∑ i : Fin r, R i * (1 - Real.exp (d i))) = 0 →
    (∑ i : Fin r, R i * d i) ≤ 0 ∧
    ((∃ i, d i ≠ 0) → (∑ i : Fin r, R i * d i) < 0)

/-- Statement 2: CBP scaling conjugacy (Proposition CBP-CRNstability, L418):
    G_tilde(x_tilde) >= 0 on R^n_{>0}, and G_tilde(x_tilde) = 0 iff x_tilde_j = x^*_j / D_j. -/
def StatementCBPScalingConjugacy : Prop :=
  ∀ {n : ℕ} (xStar D xTilde : Fin n → ℝ),
    (∀ j, 0 < xStar j) →
    (∀ j, 0 < D j) →
    (∀ j, 0 < xTilde j) →
    0 ≤ scaledLyapunov xStar D xTilde ∧
    (scaledLyapunov xStar D xTilde = 0 ↔ ∀ j, xTilde j = xStar j / D j)

/-- Statement 3: 1D CBP equilibrium x* = sqrt(k2/(4 k1)) uniqueness, negative Jacobian
    eigenvalue -4 sqrt(k1 k2) < 0, and exact positive root of h1(x1, x2, u) = 0 (L690). -/
def StatementExample1DAndH1Root : Prop :=
  (∀ k1 k2 : ℝ, 0 < k1 → 0 < k2 →
    let xStar := Real.sqrt (k2 / (4 * k1))
    0 < xStar ∧
    cbp1DDrift k1 k2 xStar = 0 ∧
    deriv (cbp1DDrift k1 k2) xStar = -4 * Real.sqrt (k1 * k2) ∧
    deriv (cbp1DDrift k1 k2) xStar < 0) ∧
  (∀ x1 x2 : ℝ, 0 < x1 → 0 < x2 →
    let uStar := (-1 + Real.sqrt (1 + 8 * x2 / x1 ^ 2)) / 2
    0 < uStar ∧ h1Func x1 x2 uStar = 0)

/-- Statement 4: Compound CBP-l additive Lyapunov PDE separability (Lemma lemmaGao, L630). -/
def StatementCompoundCBPAdditivity : Prop :=
  ∀ {m r : ℕ} (R d : Fin m → Fin r → ℝ),
    (∀ s i, 0 < R s i) →
    (∀ s, (∑ i : Fin r, R s i * (1 - Real.exp (d s i))) = 0) →
    (∑ s : Fin m, ∑ i : Fin r, R s i * (1 - Real.exp (d s i))) = 0 ∧
    (∑ s : Fin m, ∑ i : Fin r, R s i * d s i) ≤ 0

/-- Statement 5: Published errata in L436-L437 (inverted k1/k2 in equilibrium) and
    L163 (missing rate constant k_i in mass-action rate R_i(x)). -/
def StatementPublishedErrataL436AndL163 : Prop :=
  (∀ k1 k2 : ℝ, 0 < k1 → 0 < k2 → k1 ≠ k2 →
    let xErr := Real.sqrt (k1 / (4 * k2))
    cbp1DDrift k1 k2 xErr = (k2 ^ 2 - k1 ^ 2) / k2 ∧
    cbp1DDrift k1 k2 xErr ≠ 0) ∧
  (∀ k mono : ℝ, 0 < mono → k ≠ 1 → k * mono ≠ mono)

theorem nonvacuous :
    ∃ k1 k2 : ℝ, 0 < k1 ∧ 0 < k2 ∧ cbp1DDrift k1 k2 (Real.sqrt (k2 / (4 * k1))) = 0 := by
  refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
  unfold cbp1DDrift
  norm_num

end BioProblems.LyapunovPDEChemicalReactionStability
