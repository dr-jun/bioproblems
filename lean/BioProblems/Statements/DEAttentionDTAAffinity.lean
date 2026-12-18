import Mathlib

/-!
# DEAttentionDTA: Dynamic Embedding & Self-Attention Protein–Ligand Binding Affinity Model — Architectural Collapse, AdamW & Eq. (22) SD Errata Audit

Source: Chen X, Huang J, Shen T, Zhang H, Xu L (2024),
*DEAttentionDTA: protein–ligand binding affinity prediction based on dynamic embedding and
self-attention*, *Bioinformatics* 40(6), btae319 (DOI: `10.1093/bioinformatics/btae319`,
PMID: `38897656`).

We formalize the core mathematical operators, optimization dynamics, and evaluation metrics of
DEAttentionDTA (Section 2.3–2.5, Eqs. 1–22), establishing four theorem groups including two
direct refutations and corrections of published mathematical errata:

1. **Dynamic-Embedding Highway Gate, PReLU Activation & Softmax Attention Operators**
   (`TargetHighwayPReLUAndAttentionOperators`):
   - **Highway gate (Eqs. 1–2)**: `x_t = σ(z) f_t + (1 - σ(z)) ReLU(u)` with `σ(z) = (1 + e^{-z})⁻¹`
     satisfies `σ(z) ∈ (0, 1)`, exact derivative `σ'(z) = σ(z)(1 - σ(z)) ≤ 1/4` (strict max at `0`),
     convex-envelope bounds `min(f_t, ReLU(u)) ≤ x_t ≤ max(f_t, ReLU(u))`, and non-negativity
     preservation (`f_t ≥ 0 → x_t ≥ 0`);
   - **PReLU (Eq. 10)**: `f_α(x) = max(0, x) + α min(0, x)` satisfies
     `f_α(x) = ((1 + α)/2) x + ((1 - α)/2) |x|`, positive homogeneity, global Lipschitz bound
     `|f_α(x) - f_α(y)| ≤ max(1, |α|) |x - y|`, strict monotonicity & exact inverse
     `f_{1/α}(f_α(x)) = x` for `α > 0` (preventing dead-ReLU collapse `f_0(x) = 0` on `x ≤ 0`),
     and exact convexity **iff** `α ≤ 1`;
   - **Scaled dot-product softmax attention (Eq. 6)**: row-stochasticity (`w_j > 0`, `∑ w_j = 1`),
     exact shift-invariance `softmax(z + c 1) = softmax(z)`, and exact `ℓ_∞` contraction
     `|∑ w_j v_j| ≤ M` whenever `∀ j, |v_j| ≤ M`.

2. **Exact Rank-1 Algebraic Collapse of the Cross-Attention + AdaptiveAvgPool1d Block (Eqs. 8–9)**
   (`TargetCrossAttentionRankOneCollapse`):
   Because Eq. (8) `α = P Sᵀ ∈ ℝ^{L_P × L_S}` has no intervening nonlinearity before Eq. (9)
   `β = AdaptiveAvgPool1d(α) ∈ ℝ^{L_P}`:
   - Exact factorization `β_i = ∑_e P_{i,e} s̄_e`, where `s̄_e = (1 / L_S) ∑_j S_{j,e}` is the global
     mean ligand embedding;
   - Exact ligand token-order permutation invariance (`β(P, S ∘ σ) = β(P, S)` for all `σ ∈ S_{L_S}`);
   - Exact mean-equivalence non-identifiability with explicit `2 × 2` witness `S₁ ≠ S₂` having
     `P S₁ᵀ ≠ P S₂ᵀ` yet `β(P, S₁) = β(P, S₂)` for ALL protein matrices `P`;
   - Exact operation-count speedup `(L_P L_S E) / ((L_P + L_S) E) = 1024 / 5 = 204.8×` at
     DEAttentionDTA's architecture (`L_P = 1024, L_S = 256, E = 128`).

3. **Published Erratum #1 (Eqs. 11 & 16): AdamW Double Weight-Decay Contradiction & Misplaced `ε`
   Inside `√(ŝ_t + ε)`** (`TargetPublishedAdamWDoubleDecayAndEpsAudit`):
   Section 2.4 claims to implement decoupled AdamW to eliminate Adam+L2's large-weight
   under-penalization, yet prints BOTH coupled L2 decay `g_t = ∇f_t(x_{t-1}) + w x_{t-1}` (Eq. 11)
   AND decoupled decay `+ λ x_{t-1}` (Eq. 16), plus `√(ŝ_t + ε)` instead of `√ŝ_t + ε`:
   - Exact EMA bias-correction unbiasedness (Eqs. 12–15): for constant `g` and `v₀ = s₀ = 0`,
     `v̂_t = g` and `ŝ_t = g²` for all `t ≥ 1`;
   - At zero data gradient (`g₀ = 0`, `x₀ > 0`), true decoupled AdamW (`w = 0`) yields exact
     scale-invariant contraction `x₁ = (1 - η₁ λ) x₀`, whereas printed Eqs. (11)+(16) (`w > 0`)
     incur a strictly larger update distortion `η₁ α w x₀ / √(w² x₀² + ε) > 0` whose relative decay
     rate strictly decreases in `x₀ > 0` (reintroducing Adam+L2 distortion!), verified on an
     explicit rational witness (`9/10` vs `179/200`);
   - Exact denominator crossover for `0 < ε < 1` and `s ≥ 0`:
     `√(s + ε) > √s + ε ↔ √s < (1 - ε)/2`, giving an exact `10,000×` denominator inflation at
     `s = 0` with standard `ε = 10⁻⁸`.

4. **Published Erratum #2 (Eq. 22): Missing Square in `SD` Collapses Identically to Zero Under OLS,
   Plus Exact Corrected `SD = s_y √(1 - R²)` & Metric Inequalities (Eqs. 17–22)**
   (`TargetMetricsAndPublishedEq22SDAudit`):
   Section 2.5 prints Eq. (22) as `SD(y, ŷ) = √((1/(N-1)) ∑ [y_i - (a ŷ_i + b)])` without squaring
   the residuals:
   - Exact MAE–RMSE sandwich `0 ≤ MAE ≤ RMSE ≤ √N · MAE` (Eqs. 17–18);
   - Exact Consistency Index (Eqs. 19–20) laws: `0 ≤ CI ≤ 1`, constant-predictor `CI = 1/2`,
     strict monotone-transform invariance `CI(y, φ ∘ ŷ) = CI(y, ŷ)`, and reversal complement
     `CI(y, -ŷ) = 1 - CI(y, ŷ)`;
   - **Refutation of printed Eq. (22)**: for EVERY dataset (`N ≥ 2`) and EVERY OLS intercept
     `b = ȳ - a ŷ̄`, the radicand of printed Eq. (22) is **identically `0`** (collapsing printed
     `SD` to `0` regardless of residual error), while non-OLS parameters yield strictly negative
     radicands (explicit witness `-2 < 0`);
   - **Corrected Eq. (22) & Pearson `R` (Eq. 21)**: restoring `^2` and global sample means yields
     `|R| ≤ 1`, the exact OLS variance-reduction identity `SD_corr² = s_y² (1 - R²)` (so
     `SD_corr / √(1 - R²) = s_y` is strictly invariant across models on the same test set), and
     `SD_corr ≤ √(N / (N - 1)) · RMSE`.
-/

noncomputable section

namespace BioProblems.Statements.DEAttentionDTAAffinity

/-- Logistic sigmoid activation `σ(z) = (1 + exp(-z))⁻¹` (Eq. 2). -/
def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

/-- Single-coordinate Highway network layer `x = σ(z) f + (1 - σ(z)) ReLU(u)` (Eqs. 1–2). -/
def highwayStep (f u z : ℝ) : ℝ :=
  sigmoid z * f + (1 - sigmoid z) * max 0 u

/-- Parametric ReLU activation `f_α(x) = max(0, x) + α min(0, x)` (Eq. 10). -/
def prelu (a x : ℝ) : ℝ :=
  max 0 x + a * min 0 x

/-- Softmax attention weight on `Fin n` (Eq. 6). -/
def softmaxWeight {n : ℕ} (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  Real.exp (z j) / ∑ k : Fin n, Real.exp (z k)

/-- Cross-attention dot-product matrix `α = P Sᵀ` (Eq. 8). -/
def crossAlpha {LP LS E : ℕ} (P : Fin LP → Fin E → ℝ) (S : Fin LS → Fin E → ℝ)
    (i : Fin LP) (j : Fin LS) : ℝ :=
  ∑ e : Fin E, P i e * S j e

/-- 1D adaptive average pooling across ligand length `β = AdaptiveAvgPool1d(α)` (Eq. 9). -/
def crossBeta {LP LS E : ℕ} (P : Fin LP → Fin E → ℝ) (S : Fin LS → Fin E → ℝ)
    (i : Fin LP) : ℝ :=
  (1 / (LS : ℝ)) * ∑ j : Fin LS, crossAlpha P S i j

/-- Mean ligand embedding across all `LS` SMILES positions. -/
def ligandMean {LS E : ℕ} (S : Fin LS → Fin E → ℝ) (e : Fin E) : ℝ :=
  (1 / (LS : ℝ)) * ∑ j : Fin LS, S j e

/-- Exponential moving average recursion with zero initialization `v₀ = 0` (Eqs. 12–13). -/
def emaRec (β : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β * emaRec β g t + (1 - β) * g (t + 1)

/-- Bias-corrected EMA estimate `v̂_t = v_t / (1 - β^t)` (Eqs. 14–15). -/
def emaHat (β : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  emaRec β g t / (1 - β ^ t)

/-- First-step update under DEAttentionDTA's printed Eqs. (11)+(16) (with `v₀ = s₀ = 0` so
    `v̂₁ = g₁` and `ŝ₁ = g₁²`, where `g₁ = g₀ + w x₀` and `ε` lies inside `√`). -/
def adamwPrintedStep1 (x0 g0 w lam eta alpha eps : ℝ) : ℝ :=
  let g1 := g0 + w * x0
  x0 - eta * (alpha * g1 / Real.sqrt (g1 ^ 2 + eps) + lam * x0)

/-- First-step update under standard decoupled AdamW (`w = 0`, `√ŝ₁ + ε`). -/
def adamwTrueStep1 (x0 g0 lam eta alpha eps : ℝ) : ℝ :=
  x0 - eta * (alpha * g0 / (Real.sqrt (g0 ^ 2) + eps) + lam * x0)

/-- Sample mean on `Fin N`. -/
def sampleMean {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, v i

/-- Root Mean Square Error (Eq. 17). -/
def rmse {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - yhat i) ^ 2)

/-- Mean Absolute Error (Eq. 18). -/
def mae {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|

/-- Pairwise concordance kernel `f(ŷ_i, ŷ_j)` (Eq. 20). -/
def ciKernel (u v : ℝ) : ℝ :=
  if v < u then 1 else if u = v then 1 / 2 else 0

/-- Finset of strictly ordered ground-truth affinity pairs `{(i, j) | y_i > y_j}`. -/
def orderedPairs {N : ℕ} (y : Fin N → ℝ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => y p.2 < y p.1)

/-- Consistency / Concordance Index `CI` (Eq. 19). -/
def concordanceIndex {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (1 / ((orderedPairs y).card : ℝ)) * ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2)

/-- Corrected Pearson correlation coefficient `R(y, ŷ)` (Eq. 21 with global sample means). -/
def pearsonR {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  let my := sampleMean y
  let mh := sampleMean yhat
  (∑ i : Fin N, (y i - my) * (yhat i - mh)) /
    (Real.sqrt (∑ i : Fin N, (y i - my) ^ 2) * Real.sqrt (∑ i : Fin N, (yhat i - mh) ^ 2))

/-- Radicand of DEAttentionDTA's printed Eq. (22) (missing the square on `[y_i - (a ŷ_i + b)]`). -/
def sdPrintedRadicand {N : ℕ} (y yhat : Fin N → ℝ) (a b : ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (y i - (a * yhat i + b))

/-- Corrected regression standard deviation `SD` (Eq. 22 with missing square restored). -/
def sdCorrected {N : ℕ} (y yhat : Fin N → ℝ) (a b : ℝ) : ℝ :=
  Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (y i - (a * yhat i + b)) ^ 2)

/-- Target 1: Highway gate (Eqs. 1–2), PReLU activation (Eq. 10), and softmax attention (Eq. 6). -/
def TargetHighwayPReLUAndAttentionOperators : Prop :=
  -- (a) Highway sigmoid gate bounds, exact derivative & convex-envelope preservation
  (∀ f u z : ℝ,
    0 < sigmoid z ∧ sigmoid z < 1 ∧
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z ∧
    sigmoid z * (1 - sigmoid z) ≤ 1 / 4 ∧
    sigmoid 0 * (1 - sigmoid 0) = 1 / 4 ∧
    min f (max 0 u) ≤ highwayStep f u z ∧
    highwayStep f u z ≤ max f (max 0 u) ∧
    (0 ≤ f → 0 ≤ highwayStep f u z)) ∧
  -- (b) PReLU decomposition, positive homogeneity, Lipschitz bound, inverse & convexity iff `a ≤ 1`
  (∀ a x y c : ℝ,
    prelu a x = ((1 + a) / 2) * x + ((1 - a) / 2) * |x| ∧
    (0 ≤ c → prelu a (c * x) = c * prelu a x) ∧
    |prelu a x - prelu a y| ≤ max 1 |a| * |x - y| ∧
    (0 < a → prelu (1 / a) (prelu a x) = x) ∧
    (x ≤ 0 → prelu 0 x = 0)) ∧
  (∀ a : ℝ, 0 < a → StrictMono (prelu a)) ∧
  (∀ a : ℝ,
    (∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
      prelu a (t * x + (1 - t) * y) ≤ t * prelu a x + (1 - t) * prelu a y) ↔ a ≤ 1) ∧
  -- (c) Softmax row-stochasticity, shift-invariance & `ℓ_∞` contraction
  (∀ (n : ℕ), 0 < n → ∀ (z v : Fin n → ℝ) (c M : ℝ),
    (∀ j : Fin n, 0 < softmaxWeight z j) ∧
    (∑ j : Fin n, softmaxWeight z j = 1) ∧
    (∀ j : Fin n, softmaxWeight (fun k => z k + c) j = softmaxWeight z j) ∧
    (0 ≤ M → (∀ j : Fin n, |v j| ≤ M) → |∑ j : Fin n, softmaxWeight z j * v j| ≤ M))

/-- Target 2: Exact rank-1 collapse, permutation invariance, non-identifiability & FLOPs ratio
    of the cross-attention + `AdaptiveAvgPool1d` block (Eqs. 8–9). -/
def TargetCrossAttentionRankOneCollapse : Prop :=
  -- (a) Exact rank-1 factorization `β_i = ∑_e P_{i,e} s̄_e`
  (∀ (LP LS E : ℕ) (P : Fin LP → Fin E → ℝ) (S : Fin LS → Fin E → ℝ) (i : Fin LP),
    crossBeta P S i = ∑ e : Fin E, P i e * ligandMean S e) ∧
  -- (b) Exact ligand token-order permutation invariance
  (∀ (LP LS E : ℕ) (P : Fin LP → Fin E → ℝ) (S : Fin LS → Fin E → ℝ) (σ : Equiv.Perm (Fin LS)),
    crossBeta P (fun j => S (σ j)) = crossBeta P S) ∧
  -- (c) Mean-equivalence non-identifiability + explicit 2x2 witness
  (∀ (LP LS E : ℕ) (P : Fin LP → Fin E → ℝ) (S S' : Fin LS → Fin E → ℝ),
    ligandMean S = ligandMean S' → crossBeta P S = crossBeta P S') ∧
  (∃ (S S' : Fin 2 → Fin 2 → ℝ),
    S ≠ S' ∧
    (∃ P : Fin 2 → Fin 2 → ℝ, crossAlpha P S ≠ crossAlpha P S') ∧
    (∀ (LP : ℕ) (P : Fin LP → Fin 2 → ℝ), crossBeta P S = crossBeta P S')) ∧
  -- (d) Exact DEAttentionDTA FLOPs speedup ratio at `LP = 1024, LS = 256, E = 128`
  (((1024 : ℝ) * 256 * 128) / ((1024 + 256) * 128) = 1024 / 5)

/-- Target 3: Published Erratum #1 audit of AdamW Eqs. (11)–(16) (EMA unbiasedness, double
    weight-decay distortion & `√(s + ε)` vs `√s + ε` crossover). -/
def TargetPublishedAdamWDoubleDecayAndEpsAudit : Prop :=
  -- (a) Exact EMA bias-correction unbiasedness (Eqs. 12–15)
  (∀ (β g : ℝ) (t : ℕ),
    emaRec β (fun _ => g) t = (1 - β ^ t) * g ∧
    (0 ≤ β → β < 1 → 1 ≤ t → emaHat β (fun _ => g) t = g)) ∧
  -- (b) Double weight-decay distortion in printed Eqs. (11)+(16) vs true decoupled AdamW
  (∀ x0 w lam eta alpha eps : ℝ,
    0 < x0 → 0 < w → 0 < eta → 0 < alpha → 0 < eps →
    adamwTrueStep1 x0 0 lam eta alpha eps = (1 - eta * lam) * x0 ∧
    adamwPrintedStep1 x0 0 w lam eta alpha eps =
      (1 - eta * lam) * x0 - eta * alpha * w * x0 / Real.sqrt (w ^ 2 * x0 ^ 2 + eps) ∧
    adamwPrintedStep1 x0 0 w lam eta alpha eps < adamwTrueStep1 x0 0 lam eta alpha eps) ∧
  -- Spurious relative decay distortion is strictly decreasing in weight magnitude `x0 > 0`
  (∀ x0 x0' w eta alpha eps : ℝ,
    0 < x0 → x0 < x0' → 0 < w → 0 < eta → 0 < alpha → 0 < eps →
    eta * alpha * w / Real.sqrt (w ^ 2 * x0' ^ 2 + eps) <
      eta * alpha * w / Real.sqrt (w ^ 2 * x0 ^ 2 + eps)) ∧
  -- Concrete rational counterexample
  (adamwTrueStep1 1 0 (1 / 10) 1 (1 / 100) 3 = 9 / 10 ∧
   adamwPrintedStep1 1 0 1 (1 / 10) 1 (1 / 100) 3 = 179 / 200 ∧
   (179 / 200 : ℝ) < 9 / 10) ∧
  -- (c) Exact denominator crossover `√(s + ε)` vs `√s + ε` for `0 < ε < 1`
  (∀ s eps : ℝ, 0 ≤ s → 0 < eps → eps < 1 →
    (Real.sqrt s + eps < Real.sqrt (s + eps) ↔ Real.sqrt s < (1 - eps) / 2) ∧
    (Real.sqrt (s + eps) = Real.sqrt s + eps ↔ Real.sqrt s = (1 - eps) / 2) ∧
    (Real.sqrt (s + eps) < Real.sqrt s + eps ↔ (1 - eps) / 2 < Real.sqrt s)) ∧
  -- Standard `ε = 10⁻⁸` at `s = 0` produces exact `10,000×` denominator inflation
  (let eps : ℝ := (10 : ℝ) ^ (-(8 : ℤ))
   Real.sqrt (0 + eps) / (Real.sqrt 0 + eps) = 10000)

/-- Target 4: Evaluation metric inequalities (Eqs. 17–21), refutation of printed Eq. (22) `SD`,
    and exact corrected OLS identity `SD_corr² = s_y² (1 - R²)`. -/
def TargetMetricsAndPublishedEq22SDAudit : Prop :=
  -- (a) Exact MAE–RMSE sandwich inequality (Eqs. 17–18)
  (∀ (N : ℕ), 1 ≤ N → ∀ (y yhat : Fin N → ℝ),
    0 ≤ mae y yhat ∧
    mae y yhat ≤ rmse y yhat ∧
    rmse y yhat ≤ Real.sqrt (N : ℝ) * mae y yhat) ∧
  -- (b) Consistency Index (CI) bounds, constant baseline, monotone invariance & complement (Eqs. 19–20)
  (∀ (N : ℕ) (y yhat : Fin N → ℝ),
    (orderedPairs y).Nonempty →
    0 ≤ concordanceIndex y yhat ∧
    concordanceIndex y yhat ≤ 1 ∧
    (∀ c : ℝ, concordanceIndex y (fun _ => c) = 1 / 2) ∧
    (∀ φ : ℝ → ℝ, StrictMono φ → concordanceIndex y (φ ∘ yhat) = concordanceIndex y yhat) ∧
    concordanceIndex y (fun i => -yhat i) = 1 - concordanceIndex y yhat) ∧
  -- (c) Refutation of printed Eq. (22): identically 0 under ANY OLS intercept, negative witness otherwise
  (∀ (N : ℕ), 2 ≤ N → ∀ (y yhat : Fin N → ℝ) (a : ℝ),
    sdPrintedRadicand y yhat a (sampleMean y - a * sampleMean yhat) = 0) ∧
  (let y : Fin 2 → ℝ := fun _ => 0
   let yhat : Fin 2 → ℝ := fun _ => 1
   sdPrintedRadicand y yhat 1 0 = -2 ∧
   sdPrintedRadicand y yhat 1 0 < 0 ∧
   sdCorrected y yhat 1 0 = Real.sqrt 2 ∧
   0 < sdCorrected y yhat 1 0) ∧
  -- (d) Corrected Eq. (22) & Pearson R: `|R| ≤ 1`, `SD_corr² = s_y² (1 - R²)`, and RMSE bound
  (∀ (N : ℕ), 2 ≤ N → ∀ (y yhat : Fin N → ℝ),
    let my := sampleMean y
    let mh := sampleMean yhat
    let Syy := ∑ i : Fin N, (y i - my) ^ 2
    let Sxx := ∑ i : Fin N, (yhat i - mh) ^ 2
    let Sxy := ∑ i : Fin N, (y i - my) * (yhat i - mh)
    0 < Syy → 0 < Sxx →
    let aStar := Sxy / Sxx
    let bStar := my - aStar * mh
    |pearsonR y yhat| ≤ 1 ∧
    sdCorrected y yhat aStar bStar ^ 2 = (Syy / ((N : ℝ) - 1)) * (1 - pearsonR y yhat ^ 2) ∧
    sdCorrected y yhat aStar bStar ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) * rmse y yhat)

/-- Non-vacuity witness using DEAttentionDTA's exact architecture and optimizer hyperparameters
    (`L_P = 1024, L_S = 256, E = 128`, 8 attention heads × `d_k = 16`, `β₁ = 0.9, β₂ = 0.999`,
    learning rate `α = 10⁻⁴`, PReLU `a = 1/4`). -/
theorem nonvacuous :
    ∃ (LP LS E nHeads dk : ℕ) (β1 β2 lr preluA : ℝ),
      LP = 1024 ∧ LS = 256 ∧ E = 128 ∧ nHeads = 8 ∧ dk = 16 ∧ nHeads * dk = E ∧
      β1 = 9 / 10 ∧ β2 = 999 / 1000 ∧ 0 ≤ β1 ∧ β1 < 1 ∧ 0 ≤ β2 ∧ β2 < 1 ∧
      lr = 1 / 10000 ∧ 0 < lr ∧ 0 < preluA ∧ preluA ≤ 1 := by
  refine ⟨1024, 256, 128, 8, 16, 9 / 10, 999 / 1000, 1 / 10000, 1 / 4, ?_⟩
  norm_num

end BioProblems.Statements.DEAttentionDTAAffinity
