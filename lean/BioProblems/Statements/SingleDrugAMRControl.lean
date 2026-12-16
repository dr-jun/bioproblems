import Mathlib

/-!
# Failure and Success in Single-Drug Control of Antimicrobial Resistance

Source: Anderson A, Katz R, Calà Campana F, Giordano G (2025),
*Failure and Success in Single-Drug Control of Antimicrobial Resistance*,
*IEEE Control Systems Letters* (DOI `10.1109/LCSYS.2025.3576308`) / `arXiv:2504.09616`.

We formalize the PK/PD antimicrobial resistance (AMR) host–bacteria ODE model (Eqs. 2–6) and prove
its core viability, equilibrium trichotomy, domain invariance, and success/failure barrier theorems:

1. **Proposition 1: Viable Periodic Impulsive PK Therapy** (`TargetPeriodicImpulsiveViability`):
   For clearance rate `δ > 0`, MIC `u_M > 0`, maximum tolerable concentration `u_max > u_M`,
   normalized dose `0 < ℓ ≤ u_max/u_M - 1`, `w = ℓ u_M`, and period `Δτ = δ⁻¹ ln(ℓ + 1)`, the
   impulsive exponential decay `u(t) = (w + u_M) e^{-δ t}` on `[0, Δτ]` recovers exact endpoint
   `u(Δτ⁻) = u_M` and stays strictly within the viable therapeutic window `[u_M, u_max]` for all
   `t ∈ [0, Δτ]` (as well as during any initial test phase `t ∈ [0, τ₀]` with `0 ≤ τ₀ ≤ Δτ`).
2. **Proposition 2 & Assumption 1: Immune-Only Bacterial Equilibria Trichotomy & Sign Partition**
   (`TargetImmuneOnlyEquilibriaTrichotomy`):
   For `q = N / K > 1`, `n = β / α > 1`, and discriminant `𝒟 = (q - 1)² - 4 q (n - 1)`, the
   antibiotic-free bacterial load ODE `ḃ = α b (1 - b/N) - β K b / (K + b)` admits:
   - exact algebraic factorization `ḃ = (α b / (N (K + b))) (-b² + K (q - 1) b - K N (n - 1))`;
   - `𝒟 < 0 ⇒ ḃ < 0` for all `b > 0` (unique infection-free equilibrium `b₀* = 0`, global clearance);
   - `𝒟 = 0 ⇒` unique nonzero equilibrium `b* = K (q - 1) / 2 ∈ (0, N)` with `ḃ < 0` for all `b > 0, b ≠ b*`;
   - `𝒟 > 0 ⇔ n < 1 + (q - 1)² / (4 q) ⇒` exactly two nonzero equilibria
     `0 < b₁* < b₂* < N` given by `b₁,₂* = (K / 2)((q - 1) ∓ √𝒟)`, satisfying Vieta identities
     `b₁* + b₂* = K (q - 1)` and `b₁* b₂* = K N (n - 1)`, with exact sign partition `ḃ < 0` on
     `(0, b₁*) ∪ (b₂*, ∞)` and `ḃ > 0` on `(b₁*, b₂*)` (yielding Theorem 1's immune clearance
     threshold `b₀ < b₁*`).
3. **Hill PD Monotonicity, Domain `𝔻` Invariance, and Success/Failure Barriers `Ω̄₀, Ω̄_∞`**
   (`TargetDomainInvarianceAndSuccessFailureBarriers`):
   - Hill death rate `D(u) = E_max (u/EC₅₀)^k / (1 + (u/EC₅₀)^k)` satisfies `D(EC₅₀) = E_max / 2`,
     `0 ≤ D(u) < E_max`, and monotonicity `0 ≤ u₁ ≤ u₂ ⇒ D(u₁) ≤ D(u₂)`.
   - The biologically invariant triangle `𝔻 = {(b, s) : 0 ≤ b ≤ N, 0 ≤ s ≤ b}` has inward-pointing
     vector field on all three boundaries (`ṡ|_{s=0} = 0`, `ḃ|_{b=N} < 0`, and `ṡ < ḃ` on
     `0 < s = b ≤ N` under `u ≥ u_M` since `ṡ - ḃ = -μ b < 0`), while `D(u) ≥ α` enforces
     strictly exponential susceptible decay `ṡ < -μ s` for all `s > 0`.
   - Under `𝒟 > 0`, every point in the success subset `Ω̄₀ = {0 < b < b₁*}` satisfies `ḃ < 0` for
     every viable therapy, while every point in the failure subset
     `Ω̄_∞ = {b₁* < b < b₂*, 0 ≤ s < ψ(b)}` satisfies `ḃ > 0` even at maximal dose `u ≤ u_max`.
-/

noncomputable section

namespace BioProblems.Statements.SingleDrugAMRControl

/-- PK/PD host–bacteria antimicrobial resistance parameters from Anderson et al. (2025). -/
structure Params where
  alpha : ℝ   -- net bacterial growth rate (> 0)
  beta : ℝ    -- maximum host immune killing rate (> alpha)
  N : ℝ       -- bacterial carrying capacity (> K)
  K : ℝ       -- half-maximal immune-response bacterial load (> 0)
  delta : ℝ   -- antibiotic PK clearance rate (> 0)
  uM : ℝ      -- MIC for susceptible bacteria (> 0)
  umax : ℝ    -- maximum tolerable antibiotic concentration (> uM)
  Emax : ℝ    -- maximum drug-mediated killing rate (> 0)
  EC50 : ℝ    -- half-maximal drug concentration (> 0)
  mu : ℝ      -- resistance mutation rate under u ≥ uM (> 0)
  k : ℕ       -- Hill coefficient (≥ 1)

def Params.Valid (p : Params) : Prop :=
  0 < p.alpha ∧ p.alpha < p.beta ∧
  0 < p.K ∧ p.K < p.N ∧
  0 < p.delta ∧ 0 < p.uM ∧ p.uM < p.umax ∧
  0 < p.Emax ∧ 0 < p.EC50 ∧ 0 < p.mu ∧ 1 ≤ p.k

/-- Dimensionless carrying-capacity ratio `q = N / K > 1` and immune-to-growth ratio `n = β / α > 1`. -/
def qRatio (p : Params) : ℝ := p.N / p.K
def nRatio (p : Params) : ℝ := p.beta / p.alpha

/-- Discriminant `𝒟 = (q - 1)² - 4 q (n - 1)` from Proposition 2. -/
def disc (p : Params) : ℝ := (qRatio p - 1) ^ 2 - 4 * qRatio p * (nRatio p - 1)

/-- Host immune killing rate `I(b) = β K / (K + b)` (Eq. 5). -/
def I_resp (p : Params) (b : ℝ) : ℝ := p.beta * p.K / (p.K + b)

/-- Hill pharmacodynamic killing rate `D(u) = E_max (u/EC₅₀)^k / (1 + (u/EC₅₀)^k)` (Eq. 3). -/
def D_hill (p : Params) (u : ℝ) : ℝ :=
  p.Emax * (u / p.EC50) ^ p.k / (1 + (u / p.EC50) ^ p.k)

/-- Immune-only bacterial load dynamics `ḃ` for `u ≡ 0` (Eq. 8). -/
def bdot_immune (p : Params) (b : ℝ) : ℝ :=
  p.alpha * b * (1 - b / p.N) - I_resp p b * b

/-- Total bacterial load rate `ḃ` under antibiotic concentration `u` (Eq. 4a). -/
def bdot (p : Params) (u b s : ℝ) : ℝ :=
  bdot_immune p b - D_hill p u * s

/-- Susceptible bacterial load rate `ṡ` under active therapy `u ≥ u_M` where `M(u) = μ` (Eq. 4b). -/
def sdot (p : Params) (u b s : ℝ) : ℝ :=
  p.alpha * s * (1 - b / p.N) - I_resp p b * s - D_hill p u * s - p.mu * s

/-- Unstable threshold equilibrium `b₁*` and stable pathogenic equilibrium `b₂*` (Eq. 9). -/
def b1Star (p : Params) : ℝ := p.K / 2 * ((qRatio p - 1) - Real.sqrt (disc p))
def b2Star (p : Params) : ℝ := p.K / 2 * ((qRatio p - 1) + Real.sqrt (disc p))

/-- Failure-subset upper boundary `ψ(b) = (α b (1 - b/N) - I(b) b) / D(u_max)`. -/
def psiBound (p : Params) (b : ℝ) : ℝ := bdot_immune p b / D_hill p p.umax

/-- Target 1 (Proposition 1): Periodic impulsive therapy viability `[u_M, u_max]` with exact period
    `Δτ = δ⁻¹ ln(ℓ + 1)`. -/
def TargetPeriodicImpulsiveViability : Prop :=
  ∀ p : Params, p.Valid →
    ∀ l : ℝ, 0 < l → l ≤ p.umax / p.uM - 1 →
      let w := l * p.uM
      let dtau := Real.log (l + 1) / p.delta
      0 < dtau ∧
      (w + p.uM) * Real.exp (-p.delta * dtau) = p.uM ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ dtau →
        p.uM ≤ (w + p.uM) * Real.exp (-p.delta * t) ∧
        (w + p.uM) * Real.exp (-p.delta * t) ≤ p.umax) ∧
      (∀ tau0 t : ℝ, 0 ≤ tau0 → tau0 ≤ dtau → 0 ≤ t → t ≤ tau0 →
        p.uM ≤ p.uM * Real.exp (-p.delta * (t - tau0)) ∧
        p.uM * Real.exp (-p.delta * (t - tau0)) ≤ p.umax)

/-- Target 2 (Proposition 2 & Assumption 1): Complete equilibria trichotomy, Vieta relations,
    and exact sign partition for immune-only dynamics. -/
def TargetImmuneOnlyEquilibriaTrichotomy : Prop :=
  ∀ p : Params, p.Valid →
    (∀ b : ℝ, 0 ≤ b →
      bdot_immune p b =
        (p.alpha * b / (p.N * (p.K + b))) *
          (-(b ^ 2) + p.K * (qRatio p - 1) * b - p.K * p.N * (nRatio p - 1))) ∧
    (disc p < 0 → ∀ b : ℝ, 0 < b → bdot_immune p b < 0) ∧
    (disc p = 0 →
      let bStar := p.K * (qRatio p - 1) / 2
      0 < bStar ∧ bStar < p.N ∧ bdot_immune p bStar = 0 ∧
      ∀ b : ℝ, 0 < b → b ≠ bStar → bdot_immune p b < 0) ∧
    (0 < disc p ↔ nRatio p < 1 + (qRatio p - 1) ^ 2 / (4 * qRatio p)) ∧
    (0 < disc p →
      0 < b1Star p ∧ b1Star p < b2Star p ∧ b2Star p < p.N ∧
      b1Star p + b2Star p = p.K * (qRatio p - 1) ∧
      b1Star p * b2Star p = p.K * p.N * (nRatio p - 1) ∧
      bdot_immune p (b1Star p) = 0 ∧
      bdot_immune p (b2Star p) = 0 ∧
      (∀ b : ℝ, 0 < b → b < b1Star p → bdot_immune p b < 0) ∧
      (∀ b : ℝ, b1Star p < b → b < b2Star p → 0 < bdot_immune p b) ∧
      (∀ b : ℝ, b2Star p < b → bdot_immune p b < 0))

/-- Target 3: Hill PD properties, boundary invariance of `𝔻`, susceptible exponential decay, and
    strict vector-field barriers on `Ω̄₀` and `Ω̄_∞`. -/
def TargetDomainInvarianceAndSuccessFailureBarriers : Prop :=
  ∀ p : Params, p.Valid →
    (D_hill p p.EC50 = p.Emax / 2 ∧
     (∀ u : ℝ, 0 ≤ u → 0 ≤ D_hill p u ∧ D_hill p u < p.Emax) ∧
     (∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → D_hill p u₁ ≤ D_hill p u₂)) ∧
    (∀ u b s : ℝ, 0 ≤ u →
      sdot p u b 0 = 0 ∧
      (0 ≤ s → bdot p u p.N s < 0) ∧
      (0 < b → sdot p u b b < bdot p u b b) ∧
      (0 ≤ b → 0 < s → p.alpha ≤ D_hill p u → sdot p u b s < -p.mu * s)) ∧
    (0 < disc p →
      (∀ u b s : ℝ, 0 ≤ u → 0 < b → b < b1Star p → 0 ≤ s → bdot p u b s < 0) ∧
      (∀ u b s : ℝ, 0 ≤ u → u ≤ p.umax → b1Star p < b → b < b2Star p →
        0 ≤ s → s < psiBound p b → 0 < bdot p u b s))

/-- Concrete witness from Anderson et al. (2025) Fig. 1 caption (`N = 10⁸, K = 10⁴, α = 0.88, β = 100`). -/
def fig1Params : Params :=
  { alpha := 88 / 100
    beta := 100
    N := 100000000
    K := 10000
    delta := 1 / 5
    uM := 1
    umax := 4
    Emax := 3
    EC50 := 1
    mu := 1 / 1000000
    k := 2 }

theorem nonvacuous :
    fig1Params.Valid ∧ 0 < disc fig1Params ∧ fig1Params.alpha ≤ D_hill fig1Params fig1Params.uM := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Params.Valid fig1Params; norm_num
  · unfold disc qRatio nRatio fig1Params; norm_num
  · unfold D_hill fig1Params; norm_num

end BioProblems.Statements.SingleDrugAMRControl
