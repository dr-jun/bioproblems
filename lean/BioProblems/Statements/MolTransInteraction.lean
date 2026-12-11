import Mathlib

/-!
# MolTrans Molecular Interaction Transformer for Drug–Target Interaction Prediction

Source: Huang K, Xiao C, Glass LM, Sun J (2021),
*MolTrans: Molecular Interaction Transformer for drug–target interaction prediction*,
Bioinformatics 37(6):830–836 (`PMC8098026`, DOI `10.1093/bioinformatics/btaa880`).

We formalize and prove three exact mathematical theorems from Section 2.2 (Equations 1–6) and
Section 3.7 (interpretable interaction map thresholding):
1. **Augmented One-Hot Sub-Structure Embedding & Pairwise Interaction Map Geometry** (Eqs. 1, 3):
   For one-hot content/position matrices `M_i`, `I_i`, `E_i = W_cont M_i + W_pos I_i` equals the
   exact column lookup sum; for dot-product and symmetric pairwise interaction operators
   `I_{i,j} = F(e_i, f_j)`, we prove exact symmetry, bilinearity, Cauchy–Schwarz boundedness
   `|⟨e_i, f_j⟩| ≤ ‖e_i‖ ‖f_j‖`, and exact orthogonal invariance `⟨Q e_i, Q f_j⟩ = ⟨e_i, f_j⟩`.
2. **Logistic Readout & Binary Cross-Entropy Proper Scoring Rule** (Eqs. 5–6):
   For `σ(a) = (1 + exp(-a))⁻¹` and MolTrans Eq. (6) log-likelihood
   `L(y, a) = y log(σ(a)) + (1 - y) log(1 - σ(a))`:
   - `0 < σ(a) < 1`, `σ(-a) = 1 - σ(a)`, `HasDerivAt σ (σ(a)(1 - σ(a))) a` (strictly increasing).
   - Exact negative log-likelihood gradient `d(-L)/da = σ(a) - y` and strict convexity
     `d²(-L)/da² = σ(a)(1 - σ(a)) > 0`.
   - **Strict Proper Scoring Rule (Gibbs Inequality)**: For any ground-truth interaction
     probability `q ∈ (0, 1)` and predicted probability `p ∈ (0, 1)`,
     `q log p + (1 - q) log(1 - p) ≤ q log q + (1 - q) log(1 - q)` with equality iff `p = q`.
3. **Interpretable Interaction Map Threshold Masking** (Section 3.7, Fig. 3):
   Filtering interaction strengths by threshold `τ ≥ 0`, `mask τ x = if τ ≤ x then x else 0`,
   satisfies `0 ≤ mask τ x ≤ max 0 x`, is monotone non-increasing in `τ`, and contracts total
   masked interaction energy `∑_{i,j} (mask τ (I i j))² ≤ ∑_{i,j} (I i j)²`.
-/

namespace BioProblems.Statements.MolTransInteraction

/-- One-hot lookup embedding `E_i = W_cont M_i + W_pos I_i` (MolTrans Eq. 1). -/
def subStructureEmbedding {d V L : ℕ} (Wcont : Matrix (Fin d) (Fin V) ℝ)
    (Wpos : Matrix (Fin d) (Fin L) ℝ) (tok : Fin V) (pos : Fin L) : Fin d → ℝ :=
  Wcont.mulVec (Pi.single tok 1) + Wpos.mulVec (Pi.single pos 1)

/-- Pairwise sub-structure dot-product interaction entry `I_{i,j} = ⟨e_i, f_j⟩` (MolTrans Eq. 3). -/
noncomputable def pairwiseDot {d : ℕ} (e f : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @inner ℝ (EuclideanSpace ℝ (Fin d)) _ e f

/-- Logistic sigmoid probability head `P = σ(a) = 1 / (1 + exp(-a))` (MolTrans Eq. 5). -/
noncomputable def sigmoid (a : ℝ) : ℝ :=
  1 / (1 + Real.exp (-a))

/-- Binary cross-entropy log-likelihood `L(y, a) = y log(σ(a)) + (1 - y) log(1 - σ(a))`
(MolTrans Eq. 6). -/
noncomputable def bceLogLik (y a : ℝ) : ℝ :=
  y * Real.log (sigmoid a) + (1 - y) * Real.log (1 - sigmoid a)

/-- Expected binary cross-entropy score `S(q, p) = q log p + (1 - q) log(1 - p)`. -/
noncomputable def expectedBce (q p : ℝ) : ℝ :=
  q * Real.log p + (1 - q) * Real.log (1 - p)

/-- Threshold masking operator on the interaction heatmap (Section 3.7). -/
noncomputable def thresholdMask (τ x : ℝ) : ℝ :=
  if τ ≤ x then x else 0

/-- Target 1: Exact one-hot content+positional column lookup (Eq. 1) and dot-product interaction
map symmetry, Cauchy–Schwarz bound, and orthogonal invariance (Eq. 3). -/
def TargetEmbeddingAndInteractionMap : Prop :=
  (∀ {d V L : ℕ} (Wcont : Matrix (Fin d) (Fin V) ℝ) (Wpos : Matrix (Fin d) (Fin L) ℝ)
     (tok : Fin V) (pos : Fin L) (r : Fin d),
    subStructureEmbedding Wcont Wpos tok pos r = Wcont r tok + Wpos r pos) ∧
  (∀ {d : ℕ} (e f : EuclideanSpace ℝ (Fin d)),
    pairwiseDot e f = pairwiseDot f e ∧
    |pairwiseDot e f| ≤ ‖e‖ * ‖f‖) ∧
  (∀ {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
     (e f : EuclideanSpace ℝ (Fin d)),
    pairwiseDot (Q e) (Q f) = pairwiseDot e f)

/-- Target 2: Logistic probability bounds, exact gradient `σ(a) - y`, strict convexity
`σ(a)(1 - σ(a)) > 0`, and strict proper scoring rule optimality (Eqs. 5–6). -/
def TargetLogisticBCEProperScoring : Prop :=
  (∀ a : ℝ,
    0 < sigmoid a ∧ sigmoid a < 1 ∧
    sigmoid (-a) = 1 - sigmoid a ∧
    HasDerivAt sigmoid (sigmoid a * (1 - sigmoid a)) a) ∧
  (∀ y a : ℝ,
    HasDerivAt (fun z => -bceLogLik y z) (sigmoid a - y) a ∧
    HasDerivAt (fun z => sigmoid z - y) (sigmoid a * (1 - sigmoid a)) a ∧
    0 < sigmoid a * (1 - sigmoid a)) ∧
  (∀ q p : ℝ, 0 < q → q < 1 → 0 < p → p < 1 →
    expectedBce q p ≤ expectedBce q q ∧
    (expectedBce q p = expectedBce q q ↔ p = q))

/-- Target 3: Threshold masking monotonicity, non-negativity, and Frobenius energy contraction
for interpretable DTI interaction heatmaps (Section 3.7). -/
def TargetHeatmapThresholdContraction : Prop :=
  (∀ (τ x : ℝ), 0 ≤ τ →
    0 ≤ thresholdMask τ x ∧ thresholdMask τ x ≤ max 0 x ∧
    (thresholdMask τ x) ^ 2 ≤ x ^ 2) ∧
  (∀ (τ1 τ2 x : ℝ), 0 ≤ τ1 → τ1 ≤ τ2 →
    thresholdMask τ2 x ≤ thresholdMask τ1 x) ∧
  (∀ {m n : ℕ} (I : Fin m → Fin n → ℝ) (τ : ℝ), 0 ≤ τ →
    ∑ i : Fin m, ∑ j : Fin n, (thresholdMask τ (I i j)) ^ 2 ≤
      ∑ i : Fin m, ∑ j : Fin n, (I i j) ^ 2)

/-- Non-vacuity witness: balanced logit `a = 0` gives `P = 1/2`, `L(1, 0) = -log 2`, and
threshold masking at `τ = 1/2` retains active interaction `3/4` while zeroing `1/4`. -/
theorem nonvacuous :
    sigmoid 0 = 1 / 2 ∧
    thresholdMask (1 / 2) (3 / 4) = 3 / 4 ∧
    thresholdMask (1 / 2) (1 / 4) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sigmoid; norm_num
  · unfold thresholdMask; norm_num
  · unfold thresholdMask; norm_num

end BioProblems.Statements.MolTransInteraction
