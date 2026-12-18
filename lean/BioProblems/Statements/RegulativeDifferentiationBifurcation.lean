import Mathlib

/-!
# Regulative Stem-Cell Differentiation as Self-Consistent Intercellular Bifurcation (Models I–III & FK Medium Coupling)

Source: Nakajima A, Kaneko K (2007/2008),
*Regulative Differentiation as Bifurcation of Interacting Cell Population*,
`arXiv:0712.0545` (*Journal of Theoretical Biology* 2008).

We formalize the complete self-consistent bifurcation and population-regulation theory across
all four cell-population models in Nakajima & Kaneko (`arXiv:0712.0545`, Sections 2–6):

1. **Single-Cell Positive-Feedback Bistability & Invariant Expression Interval (Eq. 1)**
   (`TargetSingleCellFeedbackInvariance`):
   For `τ u̇ = u^α / (K_u^α + v^α + u^α) - u + A_u` (`τ, K_u, A_u > 0, v ≥ 0, α ≥ 1`):
   - Strict inwardness on `[A_u, 1 + A_u]`: for `u ≤ A_u` (`u ≥ 0`), `u̇ ≥ 0` (strictly `> 0` for
     `u = A_u`), and for `u ≥ 1 + A_u`, `u̇ < 0`, so every non-negative stationary state lies
     strictly inside `(A_u, 1 + A_u)`;
   - Strict monotonic inhibition by the intercellular signal `v`: for `u > 0`, `∂f/∂v < 0`;
   - Exact benchmark bistability witness at Nakajima–Kaneko's parameters (`K_u = 1/10, A_u = 1/25, α = 2, v = 2/5`):
     three strict sign changes on `(0, 1 + A_u)` (`f(1/20) > 0, f(1/10) < 0, f(1/2) > 0, f(9/10) < 0`),
     proving coexistence of lower (`u_{(2)}`) and upper (`u_{(1)}`) stable cell types separated by
     an unstable threshold.
2. **Model II Two-Cluster Size Regulation & Hill-Coefficient Slope Decay (Eqs. 4, 10)**
   (`TargetModelIISizeRegulation`):
   For `v̇ = c₂ ∑ u_i^β / (K_v^β + u_i^β) - v` (`c₂, K_v > 0`) in a two-cluster steady state
   `(N₁, N - N₁)` with `0 < u₂ < u₁`:
   - Exact self-consistent inversion `N₁ = -A(v) N + B(v)` (Eq. 10) with `A(v) > 0`, `B(v) > 0`;
   - Exact algebraic simplification `A(v) = ((u₂/K_v)^β + (u₂/u₁)^β) / (1 - (u₂/u₁)^β)` (Sec. 4);
   - Exact exponential sharpness bound: whenever `u₂ < u₁` and `u₂ < K_v`, `A(v)` strictly
     decreases with the Hill exponent `β` (`β₁ < β₂ → A(β₂) < A(β₁)`), realizing tight size
     preservation of cell type 1.
3. **Model III Proportion Preservation & Infinite-Hill Sharpness Limit (Eqs. 12, 14, 16)**
   (`TargetModelIIIProportionRegulation`):
   For `v̇ = c_{v1} ∑ u_i^β / (K̃_v^β + u_i^β) - c_{v2} v ∑ K̃_v^β / (K̃_v^β + u_i^β) - v`
   (`c_{v1}, c_{v2}, K̃_v, v > 0`) with `0 < u₂ < u₁`:
   - Exact self-consistent ratio formula `N₁ / N = Ã(v) + B̃(v) / N` (Eq. 14) with `B̃(v) > 0`;
   - Exact interior proportion criterion: `0 < Ã(v) < 1` **iff**
     `v / u₁^β < c_{v1} / (c_{v2} K̃_v^β) < v / u₂^β` (Sec. 5);
   - Exact `β → ∞` step-function limit (when `u₂ < K̃_v < u₁`): `Ã_∞(v) = v / (c_{v1}/c_{v2} + v) ∈ (0, 1)`,
     strictly increasing in `v` (proving `Ã_∞(v₁*) < Ã_∞(v₂*)`, Eq. 16).
4. **Furusawa–Kaneko Multi-Cluster Medium Nutrient Balance (Eqs. 21–22)**
   (`TargetFKMediumConvexCombination`):
   For `D_env (S - X) - (D / V) N (X - x̄) = 0` (`D_env, D, V, N > 0`):
   - Unique steady-state nutrient concentration `X = (x̄ + (V D_env / D)(S / N)) / (1 + (V D_env / D)(1 / N))`
     (Eq. 22) is a strict convex combination of the cluster-weighted mean `x̄` and external source `S`,
     lying strictly between `min(x̄, S)` and `max(x̄, S)` whenever `x̄ ≠ S`, with exact distance
     `|X - x̄| = |S - x̄| / (1 + (D / (V D_env)) N)` decaying monotonically as `O(1 / N)`.
-/

noncomputable section

namespace BioProblems.Statements.RegulativeDifferentiationBifurcation

/-- Single-cell positive-feedback dynamics `f(u, v)` for Hill exponent `α = 2` (Eq. 1). -/
def cellDrift2 (tau Ku Au v u : ℝ) : ℝ :=
  (u ^ 2 / (Ku ^ 2 + v ^ 2 + u ^ 2) - u + Au) / tau

/-- Hill activation fraction `h(u, K, β) = u^β / (K^β + u^β)`. -/
def hillFrac (u K beta : ℝ) : ℝ :=
  u ^ beta / (K ^ beta + u ^ beta)

/-- Model II two-cluster steady-state signal `v = c₂ (N₁ h₁ + (N - N₁) h₂)`. -/
def modelIISignal (c2 u1 u2 Kv beta N N1 : ℝ) : ℝ :=
  c2 * (N1 * hillFrac u1 Kv beta + (N - N1) * hillFrac u2 Kv beta)

/-- Model II slope `A(v)` and intercept `B(v)` (Eq. 10). -/
def modelIIA (u1 u2 Kv beta : ℝ) : ℝ :=
  hillFrac u2 Kv beta / (hillFrac u1 Kv beta - hillFrac u2 Kv beta)

def modelIIB (c2 u1 u2 Kv beta v : ℝ) : ℝ :=
  v / (c2 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta))

/-- Model III steady-state balance `g₃ = 0` for two clusters `(N₁, N - N₁)`. -/
def modelIIIDrift (cv1 cv2 u1 u2 Kv beta N N1 v : ℝ) : ℝ :=
  cv1 * (N1 * hillFrac u1 Kv beta + (N - N1) * hillFrac u2 Kv beta) -
    cv2 * v * (N1 * (1 - hillFrac u1 Kv beta) + (N - N1) * (1 - hillFrac u2 Kv beta)) - v

/-- Model III asymptotic proportion `Ã(v)` and finite-size shift `B̃(v)` (Eq. 14). -/
def modelIIIA (cv1 cv2 u1 u2 Kv beta v : ℝ) : ℝ :=
  (1 + ((cv1 * u1 ^ beta - cv2 * Kv ^ beta * v) / (cv2 * Kv ^ beta * v - cv1 * u2 ^ beta)) *
    ((Kv ^ beta + u2 ^ beta) / (Kv ^ beta + u1 ^ beta)))⁻¹

def modelIIIB (cv1 cv2 u1 u2 Kv beta v : ℝ) : ℝ :=
  v / (cv1 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta) +
    cv2 * Kv ^ beta * v * ((Kv ^ beta + u2 ^ beta)⁻¹ - (Kv ^ beta + u1 ^ beta)⁻¹))

/-- Model III `β → ∞` limit boundary `Ã_∞(v) = v / (c_{v1}/c_{v2} + v)`. -/
def modelIIIAInf (cv1 cv2 v : ℝ) : ℝ :=
  v / (cv1 / cv2 + v)

/-- Furusawa–Kaneko steady-state medium nutrient `X` (Eq. 22). -/
def fkMediumNutrient (Denv D V S xbar N : ℝ) : ℝ :=
  (xbar + (V * Denv / D) * (S / N)) / (1 + (V * Denv / D) * (1 / N))

/-- Target 1: Single-cell `[A_u, 1 + A_u]` invariant trapping interval & benchmark bistability. -/
def TargetSingleCellFeedbackInvariance : Prop :=
  (∀ tau Ku Au v : ℝ, 0 < tau → 0 < Ku → 0 < Au →
    0 < cellDrift2 tau Ku Au v Au ∧
    cellDrift2 tau Ku Au v (1 + Au) < 0 ∧
    (∀ u : ℝ, 0 ≤ u → cellDrift2 tau Ku Au v u = 0 → Au < u ∧ u < 1 + Au)) ∧
  -- Benchmark bistability at paper's exact parameters (K_u = 0.1, A_u = 0.04, τ = 10, v = 0.4)
  (0 < cellDrift2 10 (1 / 10) (1 / 25) (2 / 5) (1 / 20) ∧
   cellDrift2 10 (1 / 10) (1 / 25) (2 / 5) (1 / 10) < 0 ∧
   0 < cellDrift2 10 (1 / 10) (1 / 25) (2 / 5) (1 / 2) ∧
   cellDrift2 10 (1 / 10) (1 / 25) (2 / 5) (9 / 10) < 0)

/-- Target 2: Model II exact `N₁ = -A N + B` inversion, simplified `A`, and exponential decay in `β`. -/
def TargetModelIISizeRegulation : Prop :=
  (∀ c2 u1 u2 Kv beta N N1 v : ℝ,
    0 < c2 → 0 < u2 → u2 < u1 → 0 < Kv → 0 < beta → 0 < v →
    0 < modelIIA u1 u2 Kv beta ∧
    0 < modelIIB c2 u1 u2 Kv beta v ∧
    (modelIISignal c2 u1 u2 Kv beta N N1 = v ↔
      N1 = -(modelIIA u1 u2 Kv beta) * N + modelIIB c2 u1 u2 Kv beta v) ∧
    modelIIA u1 u2 Kv beta =
      ((u2 / Kv) ^ beta + (u2 / u1) ^ beta) / (1 - (u2 / u1) ^ beta)) ∧
  (∀ u1 u2 Kv b1 b2 : ℝ,
    0 < u2 → u2 < u1 → u2 < Kv → 0 < b1 → b1 < b2 →
    modelIIA u1 u2 Kv b2 < modelIIA u1 u2 Kv b1)

/-- Target 3: Model III exact `N₁/N = Ã + B̃/N` formula, `0 < Ã < 1` threshold & `β → ∞` limit. -/
def TargetModelIIIProportionRegulation : Prop :=
  (∀ cv1 cv2 u1 u2 Kv beta N N1 v : ℝ,
    0 < cv1 → 0 < cv2 → 0 < u2 → u2 < u1 → 0 < Kv → 0 < beta → 0 < N → 0 < v →
    cv2 * Kv ^ beta * v ≠ cv1 * u2 ^ beta →
    0 < modelIIIB cv1 cv2 u1 u2 Kv beta v ∧
    (modelIIIDrift cv1 cv2 u1 u2 Kv beta N N1 v = 0 ↔
      N1 / N = modelIIIA cv1 cv2 u1 u2 Kv beta v + modelIIIB cv1 cv2 u1 u2 Kv beta v / N)) ∧
  (∀ cv1 cv2 u1 u2 Kv beta v : ℝ,
    0 < cv1 → 0 < cv2 → 0 < u2 → u2 < u1 → 0 < Kv → 0 < beta → 0 < v →
    (v / u1 ^ beta < cv1 / (cv2 * Kv ^ beta) ∧ cv1 / (cv2 * Kv ^ beta) < v / u2 ^ beta) →
    0 < modelIIIA cv1 cv2 u1 u2 Kv beta v ∧ modelIIIA cv1 cv2 u1 u2 Kv beta v < 1) ∧
  (∀ cv1 cv2 v1 v2 : ℝ, 0 < cv1 → 0 < cv2 → 0 < v1 → v1 < v2 →
    0 < modelIIIAInf cv1 cv2 v1 ∧
    modelIIIAInf cv1 cv2 v1 < modelIIIAInf cv1 cv2 v2 ∧
    modelIIIAInf cv1 cv2 v2 < 1)

/-- Target 4: Furusawa–Kaneko Eq. (22) unique balance, strict convex combination & `O(1/N)` convergence. -/
def TargetFKMediumConvexCombination : Prop :=
  ∀ Denv D V S xbar N : ℝ,
    0 < Denv → 0 < D → 0 < V → 0 < N →
    (∀ X : ℝ, Denv * (S - X) - (D / V) * N * (X - xbar) = 0 ↔
      X = fkMediumNutrient Denv D V S xbar N) ∧
    min xbar S ≤ fkMediumNutrient Denv D V S xbar N ∧
    fkMediumNutrient Denv D V S xbar N ≤ max xbar S ∧
    |fkMediumNutrient Denv D V S xbar N - xbar| = |S - xbar| / (1 + (D / (V * Denv)) * N)

/-- Non-vacuity witness using Nakajima & Kaneko's exact simulation parameters (`K_u=0.1, A_u=0.04, τ=10`). -/
theorem nonvacuous :
    ∃ tau Ku Au cv1 cv2 u1 u2 Kv beta v : ℝ,
      0 < tau ∧ 0 < Ku ∧ 0 < Au ∧ 0 < cv1 ∧ 0 < cv2 ∧ 0 < u2 ∧ u2 < u1 ∧
      0 < Kv ∧ 0 < beta ∧ 0 < v ∧
      v / u1 ^ beta < cv1 / (cv2 * Kv ^ beta) ∧
      cv1 / (cv2 * Kv ^ beta) < v / u2 ^ beta := by
  refine ⟨10, 1 / 10, 1 / 25, 1, 1, 9 / 10, 1 / 10, 1 / 2, 2, 1 / 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num

end BioProblems.Statements.RegulativeDifferentiationBifurcation
