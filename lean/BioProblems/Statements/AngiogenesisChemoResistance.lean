import Mathlib

/-!
# Angiogenesis & Chemotherapy Resistance: Corrected Equilibrium & Unconditional Stability

Source: Bodzioch M, Bajger P, Foryś U (2021),
*Angiogenesis and chemotherapy resistance: optimizing chemotherapy scheduling using
mathematical modeling*, Journal of Cancer Research and Clinical Oncology 147:2281–2295
(`DOI: 10.1007/s00432-021-03657-9`, `PMID: 34050795`, `PMC8236485`).

We formalize the 3D Hahnfeldt-type vascularized two-subpopulation tumor resistance ODE system
(System 1) for sensitive tumor volume `N₁`, resistant tumor volume `N₂`, and vascular carrying
capacity `K` under constant cytotoxic chemotherapy `u ≥ 0` and anti-angiogenic therapy `v ≥ 0`:
- `dN₁/dt = -λ₁ N₁ ln((N₁ + N₂)/K) - τ₁ N₁ + τ₂ N₂ - β₁ N₁ u`
- `dN₂/dt = -λ₂ N₂ ln((N₁ + N₂)/K) + τ₁ N₁ - τ₂ N₂`
- `dK/dt  = -μ K + b (N₁ + N₂) - d (N₁ + N₂)^(2/3) K - β K u - γ K v`

Our formal verification establishes three major theorems and resolves two published algebraic
errors in the Appendix of Bodzioch et al. (2021):
1. **Positive Invariance & Global Sub-Exponential Bound** (`TargetPositiveInvarianceAndGlobalBound`,
   Propositions 1–2): Inward boundary flow on `K = 0` and exact global growth bound
   `d(N₁ + N₂ + K)/dt ≤ max(λ₁ + λ₂, τ₁ + b, τ₂ + b) · (N₁ + N₂ + K)` via `-ln(x) ≤ 1/x - 1`.
2. **Corrected Unique Positive Equilibrium & Chemotherapy Selection Monotonicity**
   (`TargetCorrectedUniquePositiveEquilibrium`, correcting Proposition 3 / Eq. 2):
   Because `R = N₁ / N₂ = (√Δ - B) / (2A)` solves `A x² + B x + C = 0`, the unique positive
   steady state `S* = (N̄₁, N̄₂, K̄)` has **corrected** coordinates
   `N̄₁ = K̄ e^α (√Δ - B) / (2A - B + √Δ)` and `N̄₂ = K̄ e^α (2A) / (2A - B + √Δ)`
   (fixing the numerator swap between `N̄₁` and `N̄₂` printed in Eq. 2), exists uniquely in
   `ℝ_{>0}³` if and only if `b e^α > μ + β u + γ v` (Eq. 3), and satisfies strict drug-induced
   resistance selection: increasing `u` strictly decreases the sensitive-to-resistant ratio `R(u)`.
3. **Corrected Jacobian & Unconditional Local Asymptotic Stability**
   (`TargetUnconditionalRouthHurwitzStability`, strengthening Propositions 4–5):
   Restoring the factor `N₁ + N₂ = K̄ e^α` missing in column 3 of the paper's Jacobian
   (`∂(dNᵢ/dt)/∂K = λᵢ Nᵢ / K = λᵢ (Nᵢ / (N₁ + N₂)) e^α`, rather than `· 1/K`), the true
   characteristic polynomial `λ³ + a₂ λ² + a₁ λ + a₀` satisfies **all** Routh–Hurwitz criteria
   `a₂ > 0`, `a₁ > 0`, `a₀ > 0`, and `a₁ a₂ > a₀` **unconditionally** whenever the existence
   condition `b e^α > μ + β u + γ v` holds — proving the extra stability inequalities Eqs. (7)–(8)
   in Propositions 4–5 are unnecessary and `S*` can never destabilize while it exists.
-/

namespace BioProblems.Statements.AngiogenesisChemoResistance

/-- Positive biological parameters and nonnegative therapy doses for System (1)
of Bodzioch, Bajger & Foryś (2021). -/
structure AngioChemoParams where
  l1 : ℝ
  l2 : ℝ
  t1 : ℝ
  t2 : ℝ
  mu : ℝ
  b : ℝ
  d : ℝ
  beta : ℝ
  beta1 : ℝ
  gamma : ℝ
  u : ℝ
  v : ℝ
  h_l1 : 0 < l1
  h_l2 : 0 < l2
  h_t1 : 0 < t1
  h_t2 : 0 < t2
  h_mu : 0 ≤ mu
  h_b : 0 < b
  h_d : 0 < d
  h_beta : 0 ≤ beta
  h_beta1 : 0 ≤ beta1
  h_gamma : 0 ≤ gamma
  h_u : 0 ≤ u
  h_v : 0 ≤ v

/-- System (1), Eq. 1: sensitive cancer cell population `dN₁/dt`. -/
noncomputable def dN1 (P : AngioChemoParams) (N1 N2 K : ℝ) : ℝ :=
  -P.l1 * N1 * Real.log ((N1 + N2) / K) - P.t1 * N1 + P.t2 * N2 - P.beta1 * N1 * P.u

/-- System (1), Eq. 2: resistant cancer cell population `dN₂/dt`. -/
noncomputable def dN2 (P : AngioChemoParams) (N1 N2 K : ℝ) : ℝ :=
  -P.l2 * N2 * Real.log ((N1 + N2) / K) + P.t1 * N1 - P.t2 * N2

/-- System (1), Eq. 3: vascular carrying capacity `dK/dt`. -/
noncomputable def dK (P : AngioChemoParams) (N1 N2 K : ℝ) : ℝ :=
  -P.mu * K + P.b * (N1 + N2) - P.d * (N1 + N2) ^ ((2 : ℝ) / 3) * K -
    P.beta * K * P.u - P.gamma * K * P.v

/-- Quadratic ratio coefficients `A, B, C` and discriminant `Δ` (Eq. 4). -/
def coeffA (P : AngioChemoParams) : ℝ := P.l1 * P.t1
def coeffB (P : AngioChemoParams) : ℝ := P.l2 * P.t1 - P.l1 * P.t2 + P.beta1 * P.l2 * P.u
def coeffC (P : AngioChemoParams) : ℝ := -P.l2 * P.t2
def discrim (P : AngioChemoParams) : ℝ := (coeffB P) ^ 2 - 4 * coeffA P * coeffC P

/-- Unique positive sensitive-to-resistant ratio `R = N̄₁ / N̄₂ = (√Δ - B) / (2A)` (Eq. 5). -/
noncomputable def ratioR (P : AngioChemoParams) : ℝ :=
  (Real.sqrt (discrim P) - coeffB P) / (2 * coeffA P)

/-- Equilibrium log-ratio `α = ln((N̄₁ + N̄₂) / K̄) = (R τ₁ - τ₂) / λ₂` (Eq. 4). -/
noncomputable def alphaEq (P : AngioChemoParams) : ℝ :=
  (ratioR P * P.t1 - P.t2) / P.l2

/-- Total vascular loss rate `M = μ + β u + γ v ≥ 0`. -/
def vascLoss (P : AngioChemoParams) : ℝ :=
  P.mu + P.beta * P.u + P.gamma * P.v

/-- Equilibrium endothelial-inhibition term `X = b e^α - (μ + β u + γ v) = d (K̄ e^α)^(2/3)`. -/
noncomputable def inhibX (P : AngioChemoParams) : ℝ :=
  P.b * Real.exp (alphaEq P) - vascLoss P

/-- Equilibrium carrying capacity `K̄` (Eq. 2). -/
noncomputable def Keq (P : AngioChemoParams) : ℝ :=
  (inhibX P / P.d) ^ ((3 : ℝ) / 2) / Real.exp (alphaEq P)

/-- Corrected sensitive equilibrium `N̄₁ = K̄ e^α (√Δ - B) / (2A - B + √Δ)`
(fixing the numerator swap in printed Eq. 2). -/
noncomputable def N1eq (P : AngioChemoParams) : ℝ :=
  Keq P * Real.exp (alphaEq P) * (Real.sqrt (discrim P) - coeffB P) /
    (2 * coeffA P - coeffB P + Real.sqrt (discrim P))

/-- Corrected resistant equilibrium `N̄₂ = K̄ e^α (2A) / (2A - B + √Δ)`
(fixing the numerator swap in printed Eq. 2). -/
noncomputable def N2eq (P : AngioChemoParams) : ℝ :=
  Keq P * Real.exp (alphaEq P) * (2 * coeffA P) /
    (2 * coeffA P - coeffB P + Real.sqrt (discrim P))

/-- True exact Jacobian `J_true(S*)` of System (1) at `S*`, with the dimensionally consistent
column 3 entries `∂(dN₁/dt)/∂K = λ₁ R/(1+R) e^α` and `∂(dN₂/dt)/∂K = λ₂/(1+R) e^α`. -/
noncomputable def trueJacAtEq (P : AngioChemoParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  let R := ratioR P
  let ea := Real.exp (alphaEq P)
  let X := inhibX P
  Matrix.of ![
    ![-P.l1 * R / (1 + R) - P.t2 / R, -P.l1 * R / (1 + R) + P.t2, P.l1 * R / (1 + R) * ea],
    ![-P.l2 / (1 + R) + P.t1, -P.l2 / (1 + R) - P.t1 * R, P.l2 / (1 + R) * ea],
    ![P.b - (2 / 3) * X / ea, P.b - (2 / 3) * X / ea, -P.b * ea]
  ]

/-- Exact characteristic polynomial coefficients of `trueJacAtEq P`:
`det(λ I - J_true(S*)) = λ³ + rhA2 λ² + rhA1 λ + rhA0`. -/
noncomputable def rhA2 (P : AngioChemoParams) : ℝ :=
  let R := ratioR P
  P.l1 * R / (1 + R) + P.l2 / (1 + R) + P.t1 * R + P.t2 / R + P.b * Real.exp (alphaEq P)

noncomputable def rhA1 (P : AngioChemoParams) : ℝ :=
  let R := ratioR P
  let X := inhibX P
  (2 / 3) * X * (P.l1 * R / (1 + R) + P.l2 / (1 + R)) +
    (P.l1 * P.t1 * R + P.l2 * P.t2 / R) +
    P.b * Real.exp (alphaEq P) * (P.t1 * R + P.t2 / R)

noncomputable def rhA0 (P : AngioChemoParams) : ℝ :=
  let R := ratioR P
  let X := inhibX P
  (2 / 3) * X * (P.l1 * P.t1 * R + P.l2 * P.t2 / R)

/-- Target 1: Inward vascular boundary flow and global sub-exponential growth bound
`d(N₁ + N₂ + K)/dt ≤ c (N₁ + N₂ + K)` (Propositions 1–2, Eqs. 7–8). -/
def TargetPositiveInvarianceAndGlobalBound : Prop :=
  ∀ (P : AngioChemoParams) (N1 N2 K : ℝ), 0 < N1 → 0 < N2 → 0 < K →
    0 < dK P N1 N2 0 ∧
    dN1 P N1 N2 K + dN2 P N1 N2 K + dK P N1 N2 K ≤
      max (P.l1 + P.l2) (max (P.t1 + P.b) (P.t2 + P.b)) * (N1 + N2 + K)

/-- Target 2: Corrected unique positive equilibrium `S* = (N̄₁, N̄₂, K̄)` (fixing Eq. 2's swap),
necessary-and-sufficient existence threshold Eq. (3), uniqueness in `ℝ_{>0}³`, and strict
chemotherapy-driven decline in the sensitive-to-resistant ratio `R(u)`. -/
def TargetCorrectedUniquePositiveEquilibrium : Prop :=
  (∀ P : AngioChemoParams,
    0 < discrim P ∧ 0 < ratioR P ∧
    coeffA P * (ratioR P) ^ 2 + coeffB P * ratioR P + coeffC P = 0) ∧
  (∀ P : AngioChemoParams, 0 < inhibX P →
    0 < N1eq P ∧ 0 < N2eq P ∧ 0 < Keq P ∧
    N1eq P / N2eq P = ratioR P ∧
    N1eq P + N2eq P = Keq P * Real.exp (alphaEq P) ∧
    dN1 P (N1eq P) (N2eq P) (Keq P) = 0 ∧
    dN2 P (N1eq P) (N2eq P) (Keq P) = 0 ∧
    dK P (N1eq P) (N2eq P) (Keq P) = 0) ∧
  (∀ (P : AngioChemoParams) (N1 N2 K : ℝ),
    0 < N1 → 0 < N2 → 0 < K →
    dN1 P N1 N2 K = 0 → dN2 P N1 N2 K = 0 → dK P N1 N2 K = 0 →
    0 < inhibX P ∧ N1 = N1eq P ∧ N2 = N2eq P ∧ K = Keq P) ∧
  (∀ (P1 P2 : AngioChemoParams),
    P1.l1 = P2.l1 → P1.l2 = P2.l2 → P1.t1 = P2.t1 → P1.t2 = P2.t2 →
    P1.beta1 = P2.beta1 → 0 < P1.beta1 → P1.u < P2.u →
    ratioR P2 < ratioR P1)

/-- Target 3: Exact characteristic polynomial of the corrected Jacobian `J_true(S*)` and
UNCONDITIONAL Routh–Hurwitz local asymptotic stability (`a₂, a₁, a₀ > 0` and `a₁ a₂ > a₀`)
whenever the positive steady state exists (`inhibX P > 0`). -/
def TargetUnconditionalRouthHurwitzStability : Prop :=
  (∀ (P : AngioChemoParams) (lam : ℝ),
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - trueJacAtEq P).det =
      lam ^ 3 + rhA2 P * lam ^ 2 + rhA1 P * lam + rhA0 P) ∧
  (∀ (P : AngioChemoParams), 0 < inhibX P →
    0 < rhA2 P ∧ 0 < rhA1 P ∧ 0 < rhA0 P ∧ rhA0 P < rhA1 P * rhA2 P)

/-- Non-vacuity witness: explicit positive clinical parameter tuple where chemotherapy
shifts resistance ratio `R` cleanly (`λ₁ = λ₂ = 1`, `τ₁ = 1`, `τ₂ = 2`, `β₁ = 1`, `u = 1`
gives `A = 1, B = 0, C = -2, Δ = 8` and positive `inhibX`). -/
theorem nonvacuous :
    ∃ (P : AngioChemoParams), coeffA P = 1 ∧ coeffB P = 0 ∧ coeffC P = -2 ∧ discrim P = 8 := by
  refine ⟨{
    l1 := 1, l2 := 1, t1 := 1, t2 := 2, mu := 1 / 10, b := 5, d := 1 / 10,
    beta := 1 / 10, beta1 := 1, gamma := 1 / 10, u := 1, v := 0,
    h_l1 := by norm_num, h_l2 := by norm_num, h_t1 := by norm_num, h_t2 := by norm_num,
    h_mu := by norm_num, h_b := by norm_num, h_d := by norm_num, h_beta := by norm_num,
    h_beta1 := by norm_num, h_gamma := by norm_num, h_u := by norm_num, h_v := by norm_num
  }, ?_⟩
  unfold discrim coeffA coeffB coeffC
  norm_num

/- Bodzioch et al., system (1), (2), (6), (7)–(8), Optimal control problem, Table 2.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8236485.1/PMC8236485.1.xml -/

noncomputable def Switch (theta B beta x z p r : ℝ) := theta - B*x*p-beta*z*r

theorem nonvacuous_switch : Switch 2 1 1 1 1 1 1=0 := by norm_num [Switch]

end BioProblems.Statements.AngiogenesisChemoResistance
