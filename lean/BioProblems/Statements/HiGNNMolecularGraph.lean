import Mathlib

/-!
# HiGNN: Hierarchical Informative Graph Neural Network with Feature-Wise Attention

Source: Zhu W, Zhang Y, Zhao D, Xu J, Wang L (2023),
*HiGNN: A Hierarchical Informative Graph Neural Network for Molecular Property Prediction
Equipped with Feature-Wise Attention*,
Journal of Chemical Information and Modeling, DOI `10.1021/acs.jcim.2c01099` (`PMID:36519623`).

We formalize the core mathematical architecture from Methods ("Interactive GNN Encoder",
"Feature-wise Attention Mechanism", "Dual-path Combiner", "Training Protocol") and
Results & Discussion ("Analysis of featurization and convolution on GNN",
"The interpretation of HiGNN"):

1. **Interactive Message Passing (NTNConv) & Eq. (7) Gating Erratum** (Methods Eqs. 4–7):
   - Multi-slice bilinear + bond-aware edge interaction scores
     `α_{i,j} = tanh(h_iᵀ W1^[1:a] h_j + W2 [h_i, e_{ji}, h_j] + b) ∈ (-1, 1)^a` (Eqs. 4, 6),
     enabling signed excitatory/inhibitory interactions unlike GATConv's `(0, 1)` weights
     (Results, Fig. 3d).
   - Multi-subspace ReLU message aggregation `m_i = ReLU(∑_{j ∈ N(i)} Reshape(α_{i,j} h_j, d))`
     (Eq. 5): non-negativity, strict neighbor-magnitude domination, and neighbor-permutation
     invariance.
   - **Erratum in Methods Eq. (7) (p. 5)**: As printed, `β = W3ᵀ [h_i, m_i, h_i - m_i]` omits
     a sigmoid activation `σ` before `h'_i = β ⊙ h_i + (1 - β) ⊙ m_i`, allowing unbounded
     `β ∉ [0, 1]` that violates both convex-hull interpolation and non-negativity preservation
     (we give explicit counterexamples). Moreover, the difference block `h_i - m_i` is linearly
     redundant inside `W3ᵀ [h_i, m_i, h_i - m_i]`. We formalize the corrected sigmoid-gated
     update `β_sig = σ(W3ᵀ [h_i, m_i, h_i - m_i])` and prove strict `(0, 1)` gating, convex-hull
     enclosure, stability `|h'_{i,k}| ≤ max(|h_{i,k}|, |m_{i,k}|)`, and non-negativity.

2. **Feature-Wise Attention (FA) Block & Dual-Path Softmax Inter-Attention** (Methods Eqs. 10–12):
   - Sigmoid excitation regularity (`0 < σ(z) < 1`, symmetry `σ(-z) = 1 - σ(z)`,
     `σ'(z) = σ(z)(1 - σ(z)) ∈ (0, 1/4]`).
   - FA squeeze-and-excitation `c = σ(W5 δ(W4 f_{G-sum}) + W5 δ(W4 f_{G-max}))` and
     recalibration `h̃'_i = c ⊙ h'_i` (Eqs. 10–11): strict `(0, 1)` bounds, `c(0) = 1/2`,
     sign preservation, strict magnitude attenuation, exact atom-permutation invariance of `c`
     and equivariance of `h̃'`, and exact commutativity with both sum-pooling and max-pooling.
   - Inter-attention softmax `α_t = softmax(LeakyReLU(aᵀ [W6 h_G ‖ W6 s_t]))` (Eq. 12):
     strict simplex normalization (`0 < α_t ≤ 1`, `∑_t α_t = 1`), shift invariance, and the
     positive-regime static-attention corollary where `h_G` cancels whenever all pre-activations
     are non-negative.

3. **Dual-View Readout Invariance, Cosine Interpretability & Convex Losses**
   (Methods Eqs. 8–9, 12–13; Training Protocol pp. 7–8; Interpretability pp. 14–16, Fig. 4):
   - Joint invariance of `[h_G ‖ s_G]` under independent atom permutations `π ∈ S_N` and BRICS
     fragment permutations `σ ∈ S_T`, convex-hull & `ℓ₂`-norm bounds on `s_G`, and exact
     identity `s_G = h_G` for uncleaved molecules (`T = 1`, p. 4).
   - Molecule–fragment cosine similarity bounds `|cosSim(h_G, s_t)| ≤ 1`, positive scale
     invariance, and self-similarity `1` (Fig. 4a).
   - Strict convexity, positivity, and exact derivatives (`HasDerivAt`) of squared-error
     regression loss (ESOL, FreeSolv, Lipo) and binary cross-entropy logit loss
     (BACE, HIV, MUV, Tox21, ToxCast, BBBP, ClinTox, SIDER).
-/

namespace BioProblems.Statements.HiGNNMolecularGraph

/-- Logistic sigmoid activation `σ(z) = (1 + exp(-z))⁻¹` used in the Feature-Wise Attention
block (Methods Eq. 10), corrected Eq. (7) gate, and classification probability output. -/
noncomputable def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

/-- Rectified Linear Unit `δ(z) = max(0, z)` used in NTNConv message aggregation (Eq. 5)
and the FA excitation operator `δ` (Eq. 10). -/
def relu (z : ℝ) : ℝ :=
  max 0 z

/-- LeakyReLU activation with negative slope `negSlope` used in the dual-path inter-attention
scoring function (Methods Eq. 12). -/
noncomputable def leakyRelu (negSlope z : ℝ) : ℝ :=
  if 0 ≤ z then z else negSlope * z

/-- Multi-slice bilinear + bond-aware interaction score `α_{i,j} ∈ ℝ^a` (Methods Eq. 6;
reduces to Eq. 4 when `eji = 0` or `W2e = 0`). Each slice `s : Fin a` computes
`tanh(h_iᵀ W1_s h_j + (W2h h_i + W2e e_ji + W2n h_j)_s + b_s)`. -/
noncomputable def ntnInteractionScore {d a : ℕ}
    (W1 : Fin a → Matrix (Fin d) (Fin d) ℝ)
    (W2h W2e W2n : Matrix (Fin a) (Fin d) ℝ) (b : Fin a → ℝ)
    (hi eji hj : Fin d → ℝ) (s : Fin a) : ℝ :=
  Real.tanh (dotProduct hi (Matrix.mulVec (W1 s) hj) +
    (Matrix.mulVec W2h hi s + Matrix.mulVec W2e eji s + Matrix.mulVec W2n hj s) + b s)

/-- Subspace-weighted ReLU message aggregation `m_i = ReLU(∑_{j ∈ N(i)} Reshape(α_{i,j} h_j, d))`
(Methods Eq. 5), indexing `d = a * dbar` by `(s, r) : Fin a × Fin dbar`. -/
def ntnMessage {deg a dbar : ℕ}
    (alpha : Fin deg → Fin a → ℝ)
    (hNeigh : Fin deg → Fin a × Fin dbar → ℝ)
    (coord : Fin a × Fin dbar) : ℝ :=
  relu (∑ j : Fin deg, alpha j coord.1 * hNeigh j coord)

/-- Linear pre-gate projection `W3ᵀ [h_i, m_i, h_i - m_i]` in Methods Eq. (7), partitioned into
the three `d × d` blocks `W3h`, `W3m`, `W3diff` acting on `h_i`, `m_i`, and `h_i - m_i`. -/
def gateLinear {d : ℕ} (W3h W3m W3diff : Matrix (Fin d) (Fin d) ℝ)
    (hi mi : Fin d → ℝ) : Fin d → ℝ :=
  Matrix.mulVec W3h hi + Matrix.mulVec W3m mi + Matrix.mulVec W3diff (hi - mi)

/-- Literal Methods Eq. (7) update `h'_i = β ⊙ h_i + (1 - β) ⊙ m_i` with unactivated
`β = W3ᵀ [h_i, m_i, h_i - m_i]` as printed on p. 5 (paper erratum: omits sigmoid). -/
def literalGateUpdate {d : ℕ} (W3h W3m W3diff : Matrix (Fin d) (Fin d) ℝ)
    (hi mi : Fin d → ℝ) (k : Fin d) : ℝ :=
  let beta := gateLinear W3h W3m W3diff hi mi k
  beta * hi k + (1 - beta) * mi k

/-- Corrected sigmoid-gated Methods Eq. (7) update:
`β_sig = σ(W3ᵀ [h_i, m_i, h_i - m_i]) ∈ (0, 1)^d`,
`h'_i = β_sig ⊙ h_i + (1 - β_sig) ⊙ m_i`. -/
noncomputable def sigmoidGateUpdate {d : ℕ} (W3h W3m W3diff : Matrix (Fin d) (Fin d) ℝ)
    (hi mi : Fin d → ℝ) (k : Fin d) : ℝ :=
  let beta := sigmoid (gateLinear W3h W3m W3diff hi mi k)
  beta * hi k + (1 - beta) * mi k

/-- Global sum-pooling descriptor `f_{G-sum} = ∑_{i=1}^N h'_i` (Methods Eq. 8 & p. 7). -/
def sumPool {n d : ℕ} (H : Fin n → Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ i : Fin n, H i k

/-- Global max-pooling descriptor `f_{G-max} = Max {h'_i | v_i ∈ G}` for a nonempty graph
with `n + 1` atoms (Methods, p. 7). -/
noncomputable def maxPool {n d : ℕ} (H : Fin (n + 1) → Fin d → ℝ) (k : Fin d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => H i k)

/-- Feature-wise attention weight vector `c ∈ ℝ^d` from Methods Eq. (10):
`c = σ(W5 δ(W4 f_{G-sum}) + W5 δ(W4 f_{G-max}))`, with bottleneck dimension `m = d / r`. -/
noncomputable def faWeights {n d m : ℕ}
    (W4 : Matrix (Fin m) (Fin d) ℝ) (W5 : Matrix (Fin d) (Fin m) ℝ)
    (H : Fin (n + 1) → Fin d → ℝ) (k : Fin d) : ℝ :=
  let zSum : Fin m → ℝ := fun j => relu (Matrix.mulVec W4 (sumPool H) j)
  let zMax : Fin m → ℝ := fun j => relu (Matrix.mulVec W4 (maxPool H) j)
  sigmoid (Matrix.mulVec W5 zSum k + Matrix.mulVec W5 zMax k)

/-- Feature-wise attention recalibration `h̃'_i = c ⊙ h'_i` (Methods Eq. 11). -/
noncomputable def faRecalibrate {n d m : ℕ}
    (W4 : Matrix (Fin m) (Fin d) ℝ) (W5 : Matrix (Fin d) (Fin m) ℝ)
    (H : Fin (n + 1) → Fin d → ℝ) (i : Fin (n + 1)) (k : Fin d) : ℝ :=
  faWeights W4 W5 H k * H i k

/-- Softmax normalization over `T = t + 1 ≥ 1` real logits. -/
noncomputable def softmax {t : ℕ} (e : Fin (t + 1) → ℝ) (idx : Fin (t + 1)) : ℝ :=
  Real.exp (e idx) / ∑ u : Fin (t + 1), Real.exp (e u)

/-- Inter-attention linear pre-activation `aᵀ [W6 h_G ‖ W6 s_t] = a1ᵀ (W6 h_G) + a2ᵀ (W6 s_t)`
in Methods Eq. (12), splitting `a = [a1; a2] ∈ ℝ^{2d}`. -/
def interPreScore {d : ℕ} (W6 : Matrix (Fin d) (Fin d) ℝ)
    (a1 a2 : Fin d → ℝ) (hG st : Fin d → ℝ) : ℝ :=
  dotProduct a1 (Matrix.mulVec W6 hG) + dotProduct a2 (Matrix.mulVec W6 st)

/-- Dual-path inter-attention weights `α_t = softmax(LeakyReLU(aᵀ [W6 h_G ‖ W6 s_t]))`
over `T = t + 1 ≥ 1` BRICS fragments (Methods Eq. 12). -/
noncomputable def interAttnWeights {t d : ℕ}
    (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
    (hG : Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ) : Fin (t + 1) → ℝ :=
  softmax (fun idx => leakyRelu negSlope (interPreScore W6 a1 a2 hG (frags idx)))

/-- Hierarchical BRICS fragment readout `s_G = ∑_{idx=1}^T α_idx s_idx` (Methods Eq. 13). -/
noncomputable def fragReadout {t d : ℕ}
    (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
    (hG : Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ idx : Fin (t + 1), interAttnWeights negSlope W6 a1 a2 hG frags idx * frags idx k

/-- Dual-path concatenated representation `(h_G, s_G)` passed to predictor `ŷ = f(h_G ‖ s_G)`
(Methods Eqs. 8, 12–13, p. 7). -/
noncomputable def dualPathReadout {n t d : ℕ}
    (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
    (H : Fin n → Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  let hG := sumPool H
  (hG, fragReadout negSlope W6 a1 a2 hG frags)

/-- Molecule–fragment cosine similarity used for subgraph-level interpretability
(Results & Discussion, "The interpretation of HiGNN", pp. 14–16, Fig. 4a). -/
noncomputable def molFragCosSim {d : ℕ} (hG st : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ hG st / (‖hG‖ * ‖st‖)

/-- Per-molecule squared-error regression loss `(ŷ - y)²` for ADMET regression tasks
(ESOL, FreeSolv, Lipo; Methods & Table 1). -/
def squaredErrorLoss (yHat y : ℝ) : ℝ :=
  (yHat - y) ^ 2

/-- Per-molecule binary cross-entropy logit loss `log(1 + exp z) - y z` for classification tasks
(BACE, HIV, MUV, Tox21, ToxCast, BBBP, ClinTox, SIDER; Methods & Table 1). -/
noncomputable def bceLogitLoss (z y : ℝ) : ℝ :=
  Real.log (1 + Real.exp z) - y * z

/-- Target 1: Interactive message passing (NTNConv, Eqs. 4–6) and Eq. (7) gating erratum
with explicit counterexamples + corrected sigmoid-gated update properties. -/
def TargetInteractiveMessagePassingAndGateErratum : Prop :=
  -- (1) NTNConv interaction scores strictly lie in (-1, 1)
  (∀ {d a : ℕ} (W1 : Fin a → Matrix (Fin d) (Fin d) ℝ)
     (W2h W2e W2n : Matrix (Fin a) (Fin d) ℝ) (b : Fin a → ℝ)
     (hi eji hj : Fin d → ℝ) (s : Fin a),
     -1 < ntnInteractionScore W1 W2h W2e W2n b hi eji hj s ∧
     ntnInteractionScore W1 W2h W2e W2n b hi eji hj s < 1) ∧
  -- (2) Multi-subspace message aggregation (Eq. 5): non-negativity, strict neighbor-sum bound,
  --     and neighbor-order permutation invariance
  (∀ {deg a dbar : ℕ} (alpha : Fin deg → Fin a → ℝ)
     (hNeigh : Fin deg → Fin a × Fin dbar → ℝ) (coord : Fin a × Fin dbar),
     (∀ j s, |alpha j s| < 1) →
     0 ≤ ntnMessage alpha hNeigh coord ∧
     ntnMessage alpha hNeigh coord ≤ ∑ j : Fin deg, |hNeigh j coord| ∧
     ((∃ j : Fin deg, hNeigh j coord ≠ 0) →
       ntnMessage alpha hNeigh coord < ∑ j : Fin deg, |hNeigh j coord|)) ∧
  (∀ {deg a dbar : ℕ} (alpha : Fin deg → Fin a → ℝ)
     (hNeigh : Fin deg → Fin a × Fin dbar → ℝ) (π : Equiv.Perm (Fin deg)),
     ntnMessage (alpha ∘ π) (hNeigh ∘ π) = ntnMessage alpha hNeigh) ∧
  -- (3) Linear redundancy of `[h_i, m_i, h_i - m_i]` inside `gateLinear`
  (∀ {d : ℕ} (W3h W3m W3diff : Matrix (Fin d) (Fin d) ℝ) (hi mi : Fin d → ℝ),
     gateLinear W3h W3m W3diff hi mi =
       Matrix.mulVec (W3h + W3diff) hi + Matrix.mulVec (W3m - W3diff) mi) ∧
  -- (4) Erratum counterexamples to literal Eq. (7) without sigmoid: violates convex-hull bound
  --     and violates non-negativity preservation on positive inputs
  (∃ (W3h W3m W3diff : Matrix (Fin 1) (Fin 1) ℝ) (hi mi : Fin 1 → ℝ),
     max (hi 0) (mi 0) < literalGateUpdate W3h W3m W3diff hi mi 0) ∧
  (∃ (W3h W3m W3diff : Matrix (Fin 1) (Fin 1) ℝ) (hi mi : Fin 1 → ℝ),
     0 < hi 0 ∧ 0 < mi 0 ∧ literalGateUpdate W3h W3m W3diff hi mi 0 < 0) ∧
  -- (5) Corrected sigmoid-gated Eq. (7): strict convex hull, stability bound, and non-negativity
  (∀ {d : ℕ} (W3h W3m W3diff : Matrix (Fin d) (Fin d) ℝ) (hi mi : Fin d → ℝ) (k : Fin d),
     let y := sigmoidGateUpdate W3h W3m W3diff hi mi k
     min (hi k) (mi k) ≤ y ∧ y ≤ max (hi k) (mi k) ∧
     (hi k ≠ mi k → min (hi k) (mi k) < y ∧ y < max (hi k) (mi k)) ∧
     |y| ≤ max |hi k| |mi k| ∧
     (0 ≤ hi k → 0 ≤ mi k → 0 ≤ y))

/-- Target 2: Feature-Wise Attention (Eqs. 10–11) and Dual-Path Inter-Attention Softmax (Eq. 12)
regularity, boundedness, equivariance, pooling commutativity, and normalization properties. -/
def TargetFeatureWiseAndInterAttention : Prop :=
  -- (1) Sigmoid activation regularity, symmetry, and exact derivative in (0, 1/4]
  (∀ z : ℝ,
     0 < sigmoid z ∧ sigmoid z < 1 ∧
     sigmoid (-z) = 1 - sigmoid z ∧
     HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z ∧
     0 < sigmoid z * (1 - sigmoid z) ∧ sigmoid z * (1 - sigmoid z) ≤ 1 / 4) ∧
  -- (2) FA weight boundedness, zero-input midpoint, magnitude attenuation & sign preservation
  (∀ {n d m : ℕ} (W4 : Matrix (Fin m) (Fin d) ℝ) (W5 : Matrix (Fin d) (Fin m) ℝ)
     (H : Fin (n + 1) → Fin d → ℝ) (i : Fin (n + 1)) (k : Fin d),
     0 < faWeights W4 W5 H k ∧ faWeights W4 W5 H k < 1 ∧
     faWeights W4 W5 (fun (_ : Fin (n + 1)) (_ : Fin d) => (0 : ℝ)) k = 1 / 2 ∧
     |faRecalibrate W4 W5 H i k| ≤ |H i k| ∧
     (H i k ≠ 0 → |faRecalibrate W4 W5 H i k| < |H i k|) ∧
     (0 < faRecalibrate W4 W5 H i k ↔ 0 < H i k)) ∧
  -- (3) Atom-permutation invariance of `faWeights`, equivariance of `faRecalibrate`,
  --     and exact commutativity with both sum-pooling and max-pooling
  (∀ {n d m : ℕ} (W4 : Matrix (Fin m) (Fin d) ℝ) (W5 : Matrix (Fin d) (Fin m) ℝ)
     (H : Fin (n + 1) → Fin d → ℝ) (π : Equiv.Perm (Fin (n + 1)))
     (i : Fin (n + 1)) (k : Fin d),
     faWeights W4 W5 (H ∘ π) k = faWeights W4 W5 H k ∧
     faRecalibrate W4 W5 (H ∘ π) i k = faRecalibrate W4 W5 H (π i) k ∧
     sumPool (faRecalibrate W4 W5 H) k = faWeights W4 W5 H k * sumPool H k ∧
     maxPool (faRecalibrate W4 W5 H) k = faWeights W4 W5 H k * maxPool H k) ∧
  -- (4) Softmax strict simplex normalization, translation invariance, and Eq. (12)
  --     positive-regime static-attention corollary
  (∀ {t : ℕ} (e : Fin (t + 1) → ℝ) (κ : ℝ),
     (∀ idx, 0 < softmax e idx ∧ softmax e idx ≤ 1) ∧
     (∑ idx : Fin (t + 1), softmax e idx = 1) ∧
     (∀ idx, softmax (fun u => e u + κ) idx = softmax e idx)) ∧
  (∀ {t d : ℕ} (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
     (hG : Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ),
     (∀ idx, 0 ≤ interPreScore W6 a1 a2 hG (frags idx)) →
     ∀ idx, interAttnWeights negSlope W6 a1 a2 hG frags idx =
       softmax (fun u => dotProduct a2 (Matrix.mulVec W6 (frags u))) idx)

/-- Target 3: Dual-view atom/fragment readout invariance (Eqs. 8, 12–13), BRICS uncleaved
collapse, molecule–fragment cosine similarity interpretability bounds (Fig. 4), and strict
convexity + exact derivatives of HiGNN's regression and classification losses. -/
def TargetDualViewReadoutAndConvexLosses : Prop :=
  -- (1) Joint atom- and fragment-permutation invariance of `[h_G ‖ s_G]`
  (∀ {n t d : ℕ} (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
     (H : Fin n → Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ)
     (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (t + 1))),
     dualPathReadout negSlope W6 a1 a2 (H ∘ π) (frags ∘ τ) =
       dualPathReadout negSlope W6 a1 a2 H frags) ∧
  -- (2) Convex-hull coordinate enclosure, Euclidean norm bound on `s_G`, and `T = 1`
  --     uncleaved BRICS molecule collapse (`s_G = h_G`, p. 4)
  (∀ {t d : ℕ} (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
     (hG : Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ) (k : Fin d) (L U : ℝ),
     (∀ idx, L ≤ frags idx k ∧ frags idx k ≤ U) →
     L ≤ fragReadout negSlope W6 a1 a2 hG frags k ∧
     fragReadout negSlope W6 a1 a2 hG frags k ≤ U) ∧
  (∀ {t d : ℕ} (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
     (hG : Fin d → ℝ) (frags : Fin (t + 1) → Fin d → ℝ)
     (v : Fin (t + 1) → EuclideanSpace ℝ (Fin d)) (M : ℝ),
     (∀ idx, ‖v idx‖ ≤ M) →
     ‖∑ idx : Fin (t + 1),
       interAttnWeights negSlope W6 a1 a2 hG frags idx • v idx‖ ≤ M) ∧
  (∀ {d : ℕ} (negSlope : ℝ) (W6 : Matrix (Fin d) (Fin d) ℝ) (a1 a2 : Fin d → ℝ)
     (hG : Fin d → ℝ),
     fragReadout negSlope W6 a1 a2 hG (fun _ : Fin 1 => hG) = hG) ∧
  -- (3) Molecule–fragment cosine similarity interpretability bounds (Fig. 4a, pp. 14–16)
  (∀ {d : ℕ} (hG st : EuclideanSpace ℝ (Fin d)),
     hG ≠ 0 → st ≠ 0 →
     |molFragCosSim hG st| ≤ 1 ∧
     molFragCosSim hG hG = 1 ∧
     ∀ r1 r2 : ℝ, 0 < r1 → 0 < r2 →
       molFragCosSim (r1 • hG) (r2 • st) = molFragCosSim hG st) ∧
  -- (4) Strict convexity, positivity, and exact derivatives of squared-error regression loss
  --     and binary cross-entropy logit loss
  (∀ y : ℝ,
     (∀ yHat : ℝ, 0 ≤ squaredErrorLoss yHat y ∧ (squaredErrorLoss yHat y = 0 ↔ yHat = y)) ∧
     (∀ yHat : ℝ, HasDerivAt (fun u => squaredErrorLoss u y) (2 * (yHat - y)) yHat) ∧
     StrictConvexOn ℝ Set.univ (fun u => squaredErrorLoss u y)) ∧
  (∀ y : ℝ, 0 ≤ y → y ≤ 1 →
     (∀ z : ℝ, 0 < bceLogitLoss z y) ∧
     (∀ z : ℝ, HasDerivAt (fun u => bceLogitLoss u y) (sigmoid z - y) z) ∧
     (∀ z : ℝ, HasDerivAt (fun u => sigmoid u - y) (sigmoid z * (1 - sigmoid z)) z) ∧
     StrictConvexOn ℝ Set.univ (fun u => bceLogitLoss u y))

/-- Non-vacuity witness grounded in HiGNN paper parameters:
- Eq. (7) erratum counterexample (`h = 2, m = 1, W3h = 1` gives `h' = 3 > max(2, 1)`),
- FA weight neutral midpoint `1/2` at zero features (`r = 2` reduction ratio from `{1,2,4,8,16}`),
- Uniform `1/4` inter-attention over 4 BRICS fragments (matching 4-head dual-path setup),
- BACE-1 case study squared error between `BACE_709` (`pIC50 = 7.25`) and `BACE_1263`
  (`pIC50 = 5.47`, p. 15) equal to `(178 / 100)²`. -/
theorem nonvacuous :
    literalGateUpdate !![(1 : ℝ)] !![(0 : ℝ)] !![(0 : ℝ)] ![(2 : ℝ)] ![(1 : ℝ)] 0 = 3 ∧
    faWeights (0 : Matrix (Fin 2) (Fin 4) ℝ) (0 : Matrix (Fin 4) (Fin 2) ℝ)
      (fun (_ : Fin 3) (_ : Fin 4) => (0 : ℝ)) 0 = 1 / 2 ∧
    softmax (fun _ : Fin 4 => (0 : ℝ)) 0 = 1 / 4 ∧
    squaredErrorLoss (725 / 100) (547 / 100) = (178 / 100) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold literalGateUpdate gateLinear
    simp
    norm_num
  · unfold faWeights sumPool maxPool sigmoid relu
    simp
    norm_num
  · unfold softmax
    simp
  · unfold squaredErrorLoss
    norm_num

end BioProblems.Statements.HiGNNMolecularGraph
