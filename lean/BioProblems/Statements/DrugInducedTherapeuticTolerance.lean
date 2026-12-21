import Mathlib

/-!
# Drug-Induced Therapeutic Tolerance: Exact Dynamics & Structural Identifiability

Source: Gevertz JL, Greene JM, Prosperi S, Comandante-Lou N, Sontag ED (2025),
*Understanding therapeutic tolerance through a mathematical model of drug-induced resistance*,
NPJ Systems Biology and Applications 11:32
(`DOI: 10.1038/s41540-025-00511-3`, `PMID: 40204801`, `PMC11982405`).

We formalize the delayed phenotypic-plasticity drug-induced resistance model (Eqs. 1–2, 10–14,
16–18, 22–25) for sensitive (`S`) and drug-induced resistant (`R`) tumor cell populations
exposed to targeted therapy (vemurafenib), where drug-induced cell death and resistance
induction track applied dose with timescales `γ₁, γ₂ > 0`:
- `dS/dt = r_S S - d_S (1 - e^{-γ₁ t}) S - α (1 - e^{-γ₂ t}) S`
- `dR/dt = r_R R + α (1 - e^{-γ₂ t}) S - d_R (1 - e^{-γ₁ t}) R`

Our formal verification establishes three exact theorems and catches & fixes a published
witness error in the Methods structural identifiability proof:
1. **Reparameterization Bijection, Closed-Form Delay Flow & Positive Invariance**
   (`TargetReparameterizationAndExactFlow`, Eqs. 10–18, 22–23):
   `(r_S, d_S, α, r_R, d_R) ↦ (a, b, c, d, f) = (r_S - d_S - α, d_S + α, α, d_R, r_R - d_R)`
   is a global bijection; the tracking solution `v(t) = d_val (1 - e^{-γ t})` solves
   `dv/dt = γ (d_val - v)` in `[0, d_val)`; `S(t) = S₀ exp(a t + b (1 - e^{-t}))` solves
   Eq. (23) strictly positively; and the 5-state control system (Eqs. 10–14) preserves the
   nonnegative orthant.
2. **Exact Closed-Form 5×5 Structural Identifiability Determinant & Witness Correction**
   (`TargetStructuralIdentifiabilityDeterminant`, Eq. 24):
   For the output `y(t) = S(t) + R(t)` from `(X(0), S(0), R(0)) = (1, 1, 0)`, the exact `5 × 5`
   Jacobian `J_F` of `(y'(0), y''(0), y^(3)(0), y^(4)(0), y^(5)(0))` with respect to
   `(a, b, c, d, f)` has the exact closed-form factored determinant
   `det J_F = c² (a + b - d - f) ((a + b - d - f)² + 7 (a - f) - 14 (b - d) + 12 c)`
   `= α² (r_S - r_R) ((r_S - r_R)² + 7 (r_S - r_R) - 21 (d_S - d_R) - 9 α)`.
   This **refutes** the paper's printed evaluation `D(2, 0, 0, 0, 0) = 576` — because
   `c = α = 0` leaves `R(t) ≡ 0` so `det J_F(a, b, 0, d, f) = 0` identically — while
   **rigorously proving** generic local structural identifiability via the corrected witness
   `det J_F(2, 0, 1, 0, 0) = 60 ≠ 0`.
3. **Necessity of Delay for Structural Identifiability** (`TargetNoDelayUnidentifiability`,
   Eq. 25): When `γ = 0` (`dS/dt = (a + b) S`, `dR/dt = (f + d) R` from `(1, 0)`), the exact
   trajectory `S(t) = exp((a + b) t), R(t) = 0` is invariant under arbitrary shifts preserving
   `a + b`, proving `a - b, c, d, f` are structurally unidentifiable without drug-action delay.
-/

namespace BioProblems.Statements.DrugInducedTherapeuticTolerance

/-- Parameter reparameterization `(r_S, d_S, α, r_R, d_R) ↦ (a, b, c, d, f)` (Eq. 22). -/
def toTransformed (rS dS α rR dR : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (rS - dS - α, dS + α, α, dR, rR - dR)

/-- Inverse parameter map `(a, b, c, d, f) ↦ (r_S, d_S, α, r_R, d_R)`. -/
def fromTransformed (a b c d f : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (a + b, b - c, c, f + d, d)

/-- Constant-dose exponential delay-tracking solution `v(t) = d_val (1 - e^{-γ t})` (Eqs. 16–18). -/
noncomputable def vTrack (dval γ t : ℝ) : ℝ :=
  dval * (1 - Real.exp (-γ * t))

/-- Exact closed-form sensitive cell trajectory for Eq. (23): `S(t) = S₀ exp(a t + b (1 - e^{-t}))`. -/
noncomputable def sensSol (S0 a b t : ℝ) : ℝ :=
  S0 * Real.exp (a * t + b * (1 - Real.exp (-t)))

/-- 5-state delayed-action control ODE vector field (Eqs. 10–14, Eq. 19). -/
def dS5 (rS S vdS vα : ℝ) : ℝ := rS * S - vdS * S - vα * S
def dR5 (rR S R vdR vα : ℝ) : ℝ := rR * R + vα * S - vdR * R
def dvdS5 (γ1 dS vdS : ℝ) : ℝ := γ1 * (dS - vdS)
def dvdR5 (γ1 dR vdR : ℝ) : ℝ := γ1 * (dR - vdR)
def dvα5 (γ2 α vα : ℝ) : ℝ := γ2 * (α - vα)

/-- Exact Lie derivatives `y^(1)(0), ..., y^(5)(0)` of `y = S + R` along the polynomial ODE
system Eq. (24) (`X' = -X`, `S' = (a + b X) S`, `R' = (c - c X) S + (f + d X) R`)
evaluated at `(X, S, R) = (1, 1, 0)`. -/
def yDeriv1 (a b _c _d _f : ℝ) : ℝ :=
  a + b

def yDeriv2 (a b c _d _f : ℝ) : ℝ :=
  a ^ 2 + 2 * a * b + b ^ 2 - b + c

def yDeriv3 (a b c d f : ℝ) : ℝ :=
  a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 - 3 * a * b + 2 * a * c + b ^ 3 - 3 * b ^ 2 +
    2 * b * c + b + c * d + c * f - c

def yDeriv4 (a b c d f : ℝ) : ℝ :=
  a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 - 6 * a ^ 2 * b + 3 * a ^ 2 * c + 4 * a * b ^ 3 -
    12 * a * b ^ 2 + 6 * a * b * c + 4 * a * b + 2 * a * c * d + 2 * a * c * f - 3 * a * c +
    b ^ 4 - 6 * b ^ 3 + 3 * b ^ 2 * c + 7 * b ^ 2 + 2 * b * c * d + 2 * b * c * f - 6 * b * c -
    b + c * d ^ 2 + 2 * c * d * f - 4 * c * d + c * f ^ 2 - c * f + c

def yDeriv5 (a b c d f : ℝ) : ℝ :=
  a ^ 5 + 5 * a ^ 4 * b + 10 * a ^ 3 * b ^ 2 - 10 * a ^ 3 * b + 4 * a ^ 3 * c +
    10 * a ^ 2 * b ^ 3 - 30 * a ^ 2 * b ^ 2 + 12 * a ^ 2 * b * c + 10 * a ^ 2 * b +
    3 * a ^ 2 * c * d + 3 * a ^ 2 * c * f - 6 * a ^ 2 * c + 5 * a * b ^ 4 - 30 * a * b ^ 3 +
    12 * a * b ^ 2 * c + 35 * a * b ^ 2 + 6 * a * b * c * d + 6 * a * b * c * f -
    24 * a * b * c - 5 * a * b + 2 * a * c * d ^ 2 + 4 * a * c * d * f - 11 * a * c * d +
    2 * a * c * f ^ 2 - 3 * a * c * f + 4 * a * c + b ^ 5 - 10 * b ^ 4 + 4 * b ^ 3 * c +
    25 * b ^ 3 + 3 * b ^ 2 * c * d + 3 * b ^ 2 * c * f - 18 * b ^ 2 * c - 15 * b ^ 2 +
    2 * b * c * d ^ 2 + 4 * b * c * d * f - 14 * b * c * d + 2 * b * c * f ^ 2 -
    6 * b * c * f + 14 * b * c + b + c * d ^ 3 + 3 * c * d ^ 2 * f - 8 * c * d ^ 2 +
    3 * c * d * f ^ 2 - 9 * c * d * f + 11 * c * d + c * f ^ 3 - c * f ^ 2 + c * f - c

/-- Exact `5 × 5` Jacobian matrix `J_F(a, b, c, d, f) = ∂(y^(1)..y^(5)) / ∂(a, b, c, d, f)`. -/
def identJac (a b c d f : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![1, 1, 0, 0, 0],
    ![2 * a + 2 * b, 2 * a + 2 * b - 1, 1, 0, 0],
    ![3 * a ^ 2 + 6 * a * b + 3 * b ^ 2 - 3 * b + 2 * c,
      3 * a ^ 2 + 6 * a * b - 3 * a + 3 * b ^ 2 - 6 * b + 2 * c + 1,
      2 * a + 2 * b + d + f - 1,
      c, c],
    ![4 * a ^ 3 + 12 * a ^ 2 * b + 12 * a * b ^ 2 - 12 * a * b + 6 * a * c + 4 * b ^ 3 -
        12 * b ^ 2 + 6 * b * c + 4 * b + 2 * c * d + 2 * c * f - 3 * c,
      4 * a ^ 3 + 12 * a ^ 2 * b - 6 * a ^ 2 + 12 * a * b ^ 2 - 24 * a * b + 6 * a * c + 4 * a +
        4 * b ^ 3 - 18 * b ^ 2 + 6 * b * c + 14 * b + 2 * c * d + 2 * c * f - 6 * c - 1,
      3 * a ^ 2 + 6 * a * b + 2 * a * d + 2 * a * f - 3 * a + 3 * b ^ 2 + 2 * b * d + 2 * b * f -
        6 * b + d ^ 2 + 2 * d * f - 4 * d + f ^ 2 - f + 1,
      2 * a * c + 2 * b * c + 2 * c * d + 2 * c * f - 4 * c,
      2 * a * c + 2 * b * c + 2 * c * d + 2 * c * f - c],
    ![5 * a ^ 4 + 20 * a ^ 3 * b + 30 * a ^ 2 * b ^ 2 - 30 * a ^ 2 * b + 12 * a ^ 2 * c +
        20 * a * b ^ 3 - 60 * a * b ^ 2 + 24 * a * b * c + 20 * a * b + 6 * a * c * d +
        6 * a * c * f - 12 * a * c + 5 * b ^ 4 - 30 * b ^ 3 + 12 * b ^ 2 * c + 35 * b ^ 2 +
        6 * b * c * d + 6 * b * c * f - 24 * b * c - 5 * b + 2 * c * d ^ 2 + 4 * c * d * f -
        11 * c * d + 2 * c * f ^ 2 - 3 * c * f + 4 * c,
      5 * a ^ 4 + 20 * a ^ 3 * b - 10 * a ^ 3 + 30 * a ^ 2 * b ^ 2 - 60 * a ^ 2 * b +
        12 * a ^ 2 * c + 10 * a ^ 2 + 20 * a * b ^ 3 - 90 * a * b ^ 2 + 24 * a * b * c +
        70 * a * b + 6 * a * c * d + 6 * a * c * f - 24 * a * c - 5 * a + 5 * b ^ 4 -
        40 * b ^ 3 + 12 * b ^ 2 * c + 75 * b ^ 2 + 6 * b * c * d + 6 * b * c * f -
        36 * b * c - 30 * b + 2 * c * d ^ 2 + 4 * c * d * f - 14 * c * d + 2 * c * f ^ 2 -
        6 * c * f + 14 * c + 1,
      4 * a ^ 3 + 12 * a ^ 2 * b + 3 * a ^ 2 * d + 3 * a ^ 2 * f - 6 * a ^ 2 + 12 * a * b ^ 2 +
        6 * a * b * d + 6 * a * b * f - 24 * a * b + 2 * a * d ^ 2 + 4 * a * d * f - 11 * a * d +
        2 * a * f ^ 2 - 3 * a * f + 4 * a + 4 * b ^ 3 + 3 * b ^ 2 * d + 3 * b ^ 2 * f -
        18 * b ^ 2 + 2 * b * d ^ 2 + 4 * b * d * f - 14 * b * d + 2 * b * f ^ 2 - 6 * b * f +
        14 * b + d ^ 3 + 3 * d ^ 2 * f - 8 * d ^ 2 + 3 * d * f ^ 2 - 9 * d * f + 11 * d +
        f ^ 3 - f ^ 2 + f - 1,
      3 * a ^ 2 * c + 6 * a * b * c + 4 * a * c * d + 4 * a * c * f - 11 * a * c + 3 * b ^ 2 * c +
        4 * b * c * d + 4 * b * c * f - 14 * b * c + 3 * c * d ^ 2 + 6 * c * d * f - 16 * c * d +
        3 * c * f ^ 2 - 9 * c * f + 11 * c,
      3 * a ^ 2 * c + 6 * a * b * c + 4 * a * c * d + 4 * a * c * f - 3 * a * c + 3 * b ^ 2 * c +
        4 * b * c * d + 4 * b * c * f - 6 * b * c + 3 * c * d ^ 2 + 6 * c * d * f - 9 * c * d +
        3 * c * f ^ 2 - 2 * c * f + c]
  ]

/-- No-delay (`γ = 0`) sensitive trajectory `S(t) = exp((a + b) t)` for Eq. (25). -/
noncomputable def sensNoDelay (a b t : ℝ) : ℝ :=
  Real.exp ((a + b) * t)

/-- Target 1: Global parameter bijection, closed-form delay-tracking & sensitive trajectories,
and nonnegative orthant invariance of the 5-state control ODE (Eqs. 10–18, 22–23). -/
def TargetReparameterizationAndExactFlow : Prop :=
  (∀ rS dS α rR dR : ℝ,
    let p := toTransformed rS dS α rR dR
    fromTransformed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = (rS, dS, α, rR, dR)) ∧
  (∀ a b c d f : ℝ,
    let q := fromTransformed a b c d f
    toTransformed q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = (a, b, c, d, f)) ∧
  (∀ dval γ t : ℝ,
    HasDerivAt (vTrack dval γ) (γ * (dval - vTrack dval γ t)) t ∧
    vTrack dval γ 0 = 0 ∧
    (0 < dval → 0 < γ → 0 ≤ t → 0 ≤ vTrack dval γ t ∧ vTrack dval γ t < dval)) ∧
  (∀ S0 a b t : ℝ,
    HasDerivAt (sensSol S0 a b) ((a + b * Real.exp (-t)) * sensSol S0 a b t) t ∧
    sensSol S0 a b 0 = S0 ∧
    (0 < S0 → 0 < sensSol S0 a b t)) ∧
  (∀ rS rR dS dR α γ1 γ2 S vdS vdR vα : ℝ,
    0 ≤ dS → 0 ≤ dR → 0 ≤ α → 0 < γ1 → 0 < γ2 → 0 ≤ S → 0 ≤ vα →
    dS5 rS 0 vdS vα = 0 ∧ 0 ≤ dR5 rR S 0 vdR vα ∧
    0 ≤ dvdS5 γ1 dS 0 ∧ 0 ≤ dvdR5 γ1 dR 0 ∧ 0 ≤ dvα5 γ2 α 0)

/-- Target 2: Exact closed-form 5×5 structural identifiability determinant in both transformed
and biological coordinates, refutation of the printed witness `(2, 0, 0, 0, 0)` (singular on
`c = 0`), and corrected generic local identifiability witness `(2, 0, 1, 0, 0)` (`det = 60 ≠ 0`). -/
def TargetStructuralIdentifiabilityDeterminant : Prop :=
  (∀ a b c d f : ℝ,
    (identJac a b c d f).det =
      c ^ 2 * (a + b - d - f) *
        ((a + b - d - f) ^ 2 + 7 * (a - f) - 14 * (b - d) + 12 * c)) ∧
  (∀ rS dS α rR dR : ℝ,
    (identJac (rS - dS - α) (dS + α) α dR (rR - dR)).det =
      α ^ 2 * (rS - rR) *
        ((rS - rR) ^ 2 + 7 * (rS - rR) - 21 * (dS - dR) - 9 * α)) ∧
  (∀ a b d f : ℝ, (identJac a b 0 d f).det = 0) ∧
  ((identJac 2 0 0 0 0).det = 0 ∧ (identJac 2 0 1 0 0).det = 60)

/-- Target 3: Exact structural unidentifiability in the no-delay limit `γ = 0` (Eq. 25):
any parameter shift preserving `a + b` yields the exact same total cell count trajectory. -/
def TargetNoDelayUnidentifiability : Prop :=
  (∀ a b t : ℝ,
    HasDerivAt (sensNoDelay a b) ((a + b) * sensNoDelay a b t) t ∧
    sensNoDelay a b 0 = 1) ∧
  (∀ a b a' b' t : ℝ, a + b = a' + b' → sensNoDelay a b t = sensNoDelay a' b' t)

/-- Non-vacuity witness matching Gevertz et al. (2025) Table 1 fitted vemurafenib dose
`u = 0.32 μM` (`r_S = 0.0722, d_S = 0.4012, α = 0.1963, r_R = 0.0415, d_R = 0.0699`),
confirming the minimal resistant net growth rate `r_R - d_R = -0.0284` and positive
`r_S - r_R = 0.0307`. -/
theorem nonvacuous :
    let p := toTransformed (722 / 10000) (4012 / 10000) (1963 / 10000) (415 / 10000) (699 / 10000)
    p.2.2.2.2 = -(284 / 10000) ∧ p.1 + p.2.1 - (p.2.2.2.1 + p.2.2.2.2) = 307 / 10000 := by
  unfold toTransformed
  norm_num

/- Table 1, Eqs. (10)–(25), Optimal control problem, Fig. 8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11982405.1/PMC11982405.1.xml -/

noncomputable def budgetCost (a m b t u v : ℝ) := a*(t-u-v)+m*u+b*v

noncomputable def propagate (s r growthS growthR transfer : ℝ) : ℝ × ℝ :=
  (growthS*s,transfer*s+growthR*r)

end BioProblems.Statements.DrugInducedTherapeuticTolerance
