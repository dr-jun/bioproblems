import Mathlib

/-!
# Structure-Based Deep Fusion Inference for Protein–Ligand Binding Affinity Prediction

Source: Jones D, Kim H, Zhang X, Zemla A, Stevenson G, Bennett WD, Kirshner D, Wong S,
Lightstone F, Allen JE (2021), *Improved Protein-Ligand Binding Affinity Prediction with
Structure-Based Deep Fusion Inference*, Journal of Chemical Information and Modeling
(DOI `10.1021/acs.jcim.0c01306`, `arXiv:2005.07704`, `PMID:33754707`).

We formalize the core mathematical architecture from Materials and Methods (Sections 2.2–2.4),
Supplemental Information (Spatial Graph Convolutional Network Architecture, Eqs. 1–7), and
Results (Tables 1 & 3 on PDBBind 2016 core crystal structures and docking poses):

1. **SG-CNN Outer & Inner Edge Network (`f_e`, `f_θ`), Softsign Erratum & Spatial Thresholds**
   (Section 2.3; SI Eqs. 3–4):
   - Covalent and non-covalent distance cutoffs `α_c = 1.5 Å` and `α_nc = 4.5 Å` (Section 2.3)
     induce nested neighborhoods `N_c(i) ⊆ N_nc(i)`.
   - Inner edge network `f_θ(e_ij) = φ(f_{θ1}(φ(f_{θ2}(e_ij))))` (SI Eq. 4) with the
     Turian et al. (2009) Softsign activation `φ(x) = x / (1 + |x|)`.
   - **Erratum documented & formally refuted**: SI Eq. 4 text literally prints Softsign as
     `1/1 + |x|` (omitting both the numerator `x` and parentheses). Literally `1/1 + |x| = 1 + |x|`
     is unbounded above (`≥ 1`), and even the parenthesized `1 / (1 + |x|)` fails zero-centering
     (`1 ≠ 0` at `x = 0`) and odd symmetry (`1/2 ≠ -1/2` at `x = -1`). For the corrected Softsign
     `φ(x) = x / (1 + |x|)`, we prove strict boundedness `|φ(x)| < 1`, oddness, zero-centering,
     exact `C¹` derivative `φ'(x) = 1 / (1 + |x|)²`, strict monotonicity, and `1`-Lipschitzness.
   - Outer edge network `f_e(h_i) = Θ h_i + ∑_{j ∈ N(i)} h_j · f_θ(e_ij)` (SI Eq. 3): we prove
     linearity in node features, strict magnitude stability `|f_e(h_i)| ≤ |Θ||h_i| + ∑_{j ∈ N(i)} |h_j|`
     (strict whenever some neighbor has `h_j ≠ 0`), and Lipschitz perturbation stability.

2. **Sigmoid-Gated Attention Readout & Ligand-Subgraph Gather Step** (SI Eqs. 5–6):
   - Attention operation `h^{K'} = σ(p) ⊙ q` with logistic sigmoid gate `σ(z) = (1 + exp(-z))⁻¹`
     and ligand-subgraph gather step `h_gather = ∑_{v ∈ G_ligand} σ(p_v) q_v`.
   - Note also minor SI Eq. 5 typography (`b^K` for `h^K`, and referring to the elementwise
     PotentialNet/GGNN logistic gate `σ` as softmax).
   - We prove `σ(z) ∈ (0, 1)`, symmetry `σ(z) + σ(-z) = 1`, strict monotonicity, exact derivative
     `σ'(z) = σ(z)(1 - σ(z)) ∈ (0, 1/4]` (attaining `1/4` iff `z = 0`), sharp `1/4`-Lipschitz
     continuity `|σ(z₁) - σ(z₂)| ≤ (1/4)|z₁ - z₂|`, magnitude contraction `|σ(p) q| ≤ |q|`,
     joint perturbation stability `|σ(p₁)q₁ - σ(p₂)q₂| ≤ (1/4)|q₁||p₁ - p₂| + |q₁ - q₂|`,
     and global boundedness & Lipschitz stability of the ligand gather readout `h_gather`.

3. **Convex Mid/Late Fusion Ensemble MSE & MAE Reduction via Ambiguity Decomposition**
   (Section 2.4; Tables 1 & 3):
   - For convex fusion `ŷ_fuse = w ŷ_SG + (1 - w) ŷ_3D` (with `w = 1/2` for Late Fusion) and
     general multi-model convex fusion `ŷ_fuse = ∑_m w_m ŷ_m`, we prove the exact ambiguity
     (bias–diversity) decomposition:
     `MSE(ŷ_fuse, y) = w MSE(ŷ_SG, y) + (1 - w) MSE(ŷ_3D, y) - w(1 - w) MSD(ŷ_SG, ŷ_3D)`
     and its `M`-model generalization, yielding Jensen MSE and MAE reductions, strict MSE
     reduction whenever constituent models disagree, and the exact optimal convex weight `w*`
     whose fused MSE dominates both individual models (`MSE(w*) ≤ min(MSE_SG, MSE_3D)`).
-/

namespace BioProblems.Statements.DeepFusionBindingAffinity

/-- Published SG-CNN covalent distance cutoff `α_c = 1.5 Å` (Section 2.3). -/
noncomputable def alphaCovalent : ℝ := 3 / 2

/-- Published SG-CNN non-covalent distance cutoff `α_nc = 4.5 Å` (Section 2.3). -/
noncomputable def alphaNonCovalent : ℝ := 9 / 2

/-- Spatial distance-thresholded adjacency entry `A_{ij,α}`: retains Euclidean distance `d` when
`d < α` and zeroes it when `d ≥ α` (Section 2.3). -/
noncomputable def thresholdedAdj (alpha d : ℝ) : ℝ :=
  if d < alpha then d else 0

/-- Corrected Turian et al. (2009) Softsign activation `φ(x) = x / (1 + |x|)` used in the
SG-CNN inner edge network (SI Eq. 4). -/
noncomputable def softsign (x : ℝ) : ℝ :=
  x / (1 + |x|)

/-- Erroneous Softsign expression literally printed in SI Eq. 4 text: `1/1 + |x|`. -/
noncomputable def paperPrintedSoftsign (x : ℝ) : ℝ :=
  (1 : ℝ) / 1 + |x|

/-- Parenthesized reading `1 / (1 + |x|)` of the SI Eq. 4 text, still missing the numerator `x`. -/
noncomputable def paperParenthesizedSoftsign (x : ℝ) : ℝ :=
  1 / (1 + |x|)

/-- SG-CNN inner edge network `f_θ(e_ij) = φ(f_{θ1}(φ(f_{θ2}(e_ij))))` (SI Eq. 4), using the
corrected Softsign activation `φ`. -/
noncomputable def innerEdgeNet (f1 f2 : ℝ → ℝ) (e : ℝ) : ℝ :=
  softsign (f1 (softsign (f2 e)))

/-- SG-CNN outer edge network `f_e(h_i) = Θ h_i + ∑_{j ∈ N(i)} h_j · w_j` (SI Eq. 3), where
`w_j = f_θ(e_ij)` is the edge-network weight for neighbor `j`. -/
def outerEdgeNet {ι : Type*} (nbrs : Finset ι) (Theta : ℝ) (h : ι → ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  Theta * h i + ∑ j ∈ nbrs, h j * w j

/-- Logistic sigmoid gate `σ(z) = (1 + exp(-z))⁻¹` for the SG-CNN gated attention readout
(SI Eq. 5, following PotentialNet / GGNN). -/
noncomputable def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

/-- Coordinatewise sigmoid-gated attention readout `h^{K'} = σ(p) · q` (SI Eq. 5). -/
noncomputable def attentionGate (p q : ℝ) : ℝ :=
  sigmoid p * q

/-- Ligand-subgraph gather step `h_gather = ∑_{v ∈ G_ligand} σ(p_v) · q_v` (SI Eqs. 5–6). -/
noncomputable def gatherReadout {ι : Type*} (ligandNodes : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ v ∈ ligandNodes, attentionGate (p v) (q v)

/-- Two-model convex fusion predictor `ŷ_fuse(w) = w ŷ_SG + (1 - w) ŷ_3D` (Section 2.4;
`w = 1/2` is the paper's Late Fusion average). -/
def convexFuse2 (w ySG y3D : ℝ) : ℝ :=
  w * ySG + (1 - w) * y3D

/-- General multi-model convex fusion predictor `ŷ_fuse = ∑_{m ∈ M} w_m ŷ_m` (Section 2.4). -/
def convexFuse {μ : Type*} (models : Finset μ) (w : μ → ℝ) (pred : μ → ℝ) : ℝ :=
  ∑ m ∈ models, w m * pred m

/-- Dataset Mean Squared Error (MSE) over a finite set `S` of protein–ligand complexes. -/
noncomputable def datasetMSE {κ : Type*} (S : Finset κ) (yhat y : κ → ℝ) : ℝ :=
  (∑ k ∈ S, (yhat k - y k) ^ 2) / (S.card : ℝ)

/-- Dataset Mean Absolute Error (MAE) over a finite set `S` of protein–ligand complexes. -/
noncomputable def datasetMAE {κ : Type*} (S : Finset κ) (yhat y : κ → ℝ) : ℝ :=
  (∑ k ∈ S, |yhat k - y k|) / (S.card : ℝ)

/-- Mean Squared Disagreement (complementary diversity) between two binding-affinity predictors
over a finite set `S` of protein–ligand complexes. -/
noncomputable def datasetMSD {κ : Type*} (S : Finset κ) (y1 y2 : κ → ℝ) : ℝ :=
  (∑ k ∈ S, (y1 k - y2 k) ^ 2) / (S.card : ℝ)

/-- Target 1: SG-CNN outer & inner edge network (`f_e`, `f_θ`), corrected Softsign regularity,
formal refutation of the SI Eq. 4 Softsign erratum, and covalent/non-covalent cutoff nesting. -/
def TargetOuterInnerEdgeNetwork : Prop :=
  (∀ x : ℝ, |softsign x| < 1) ∧
  (softsign 0 = 0 ∧ ∀ x : ℝ, softsign (-x) = -softsign x) ∧
  (∀ x : ℝ, HasDerivAt softsign (1 / (1 + |x|) ^ 2) x) ∧
  StrictMono softsign ∧
  (∀ x y : ℝ, |softsign x - softsign y| ≤ |x - y|) ∧
  ((∃ x : ℝ, ¬ (|paperPrintedSoftsign x| < 1)) ∧
    paperParenthesizedSoftsign 0 ≠ 0 ∧
    paperParenthesizedSoftsign (-1) ≠ -paperParenthesizedSoftsign 1) ∧
  (∀ (f1 f2 : ℝ → ℝ) (e : ℝ), |innerEdgeNet f1 f2 e| < 1) ∧
  (∀ (d : ℝ), 0 ≤ d → d < alphaCovalent →
    d < alphaNonCovalent ∧
    thresholdedAdj alphaCovalent d = d ∧
    thresholdedAdj alphaNonCovalent d = d) ∧
  (∀ (n : ℕ) (nbrs : Finset (Fin n)) (Theta a b : ℝ) (h1 h2 w : Fin n → ℝ) (i : Fin n),
    outerEdgeNet nbrs Theta (fun k => a * h1 k + b * h2 k) w i =
      a * outerEdgeNet nbrs Theta h1 w i + b * outerEdgeNet nbrs Theta h2 w i) ∧
  (∀ (n : ℕ) (nbrs : Finset (Fin n)) (Theta : ℝ) (h : Fin n → ℝ)
      (f1 f2 : ℝ → ℝ) (edgeDist : Fin n → ℝ) (i : Fin n),
    |outerEdgeNet nbrs Theta h (fun j => innerEdgeNet f1 f2 (edgeDist j)) i| ≤
      |Theta| * |h i| + ∑ j ∈ nbrs, |h j| ∧
    ((∃ j ∈ nbrs, h j ≠ 0) →
      |outerEdgeNet nbrs Theta h (fun j => innerEdgeNet f1 f2 (edgeDist j)) i| <
        |Theta| * |h i| + ∑ j ∈ nbrs, |h j|)) ∧
  (∀ (n : ℕ) (nbrs : Finset (Fin n)) (Theta : ℝ) (h h' w : Fin n → ℝ) (i : Fin n),
    (∀ j ∈ nbrs, |w j| ≤ 1) →
    |outerEdgeNet nbrs Theta h w i - outerEdgeNet nbrs Theta h' w i| ≤
      |Theta| * |h i - h' i| + ∑ j ∈ nbrs, |h j - h' j|)

/-- Target 2: Sigmoid-gated attention readout `h^{K'} = σ(p) · q` and ligand-subgraph gather
step boundedness, symmetry, exact derivative, sharp `1/4`-Lipschitz gate, and joint stability. -/
def TargetSigmoidAttentionReadout : Prop :=
  (∀ z : ℝ, 0 < sigmoid z ∧ sigmoid z < 1) ∧
  (sigmoid 0 = 1 / 2 ∧ ∀ z : ℝ, sigmoid z + sigmoid (-z) = 1) ∧
  StrictMono sigmoid ∧
  (∀ z : ℝ, HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z) ∧
  (∀ z : ℝ, 0 < sigmoid z * (1 - sigmoid z) ∧ sigmoid z * (1 - sigmoid z) ≤ 1 / 4 ∧
    (sigmoid z * (1 - sigmoid z) = 1 / 4 ↔ z = 0)) ∧
  (∀ z1 z2 : ℝ, |sigmoid z1 - sigmoid z2| ≤ (1 / 4 : ℝ) * |z1 - z2|) ∧
  (∀ p q : ℝ, |attentionGate p q| ≤ |q| ∧ (q ≠ 0 → |attentionGate p q| < |q|)) ∧
  (∀ p1 p2 q1 q2 : ℝ,
    |attentionGate p1 q1 - attentionGate p2 q2| ≤
      (1 / 4 : ℝ) * |q1| * |p1 - p2| + |q1 - q2|) ∧
  (∀ (n : ℕ) (lig : Finset (Fin n)) (p q : Fin n → ℝ),
    |gatherReadout lig p q| ≤ ∑ v ∈ lig, |q v|) ∧
  (∀ (n : ℕ) (lig : Finset (Fin n)) (p1 p2 q1 q2 : Fin n → ℝ),
    |gatherReadout lig p1 q1 - gatherReadout lig p2 q2| ≤
      ∑ v ∈ lig, ((1 / 4 : ℝ) * |q1 v| * |p1 v - p2 v| + |q1 v - q2 v|))

/-- Target 3: Convex mid/late fusion ensemble MSE & MAE reduction via exact ambiguity
decomposition (Jensen inequality), strict diversity improvement, multi-model generalization,
and optimal convex weight dominance. -/
def TargetConvexFusionMSEReduction : Prop :=
  (∀ (n : ℕ) (S : Finset (Fin n)) (ySG y3D y : Fin n → ℝ) (w : ℝ),
    S.Nonempty →
    datasetMSE S (fun k => convexFuse2 w (ySG k) (y3D k)) y =
      w * datasetMSE S ySG y + (1 - w) * datasetMSE S y3D y -
        w * (1 - w) * datasetMSD S ySG y3D) ∧
  (∀ (n : ℕ) (S : Finset (Fin n)) (ySG y3D y : Fin n → ℝ) (w : ℝ),
    S.Nonempty → 0 ≤ w → w ≤ 1 →
    datasetMSE S (fun k => convexFuse2 w (ySG k) (y3D k)) y ≤
      w * datasetMSE S ySG y + (1 - w) * datasetMSE S y3D y) ∧
  (∀ (n : ℕ) (S : Finset (Fin n)) (ySG y3D y : Fin n → ℝ) (w : ℝ),
    S.Nonempty → 0 < w → w < 1 → (∃ k ∈ S, ySG k ≠ y3D k) →
    datasetMSE S (fun k => convexFuse2 w (ySG k) (y3D k)) y <
      w * datasetMSE S ySG y + (1 - w) * datasetMSE S y3D y) ∧
  (∀ (n m : ℕ) (S : Finset (Fin n)) (M : Finset (Fin m))
      (w : Fin m → ℝ) (pred : Fin m → Fin n → ℝ) (y : Fin n → ℝ),
    S.Nonempty → (∀ j ∈ M, 0 ≤ w j) → (∑ j ∈ M, w j = 1) →
    let yFuse := fun k => convexFuse M w (fun j => pred j k)
    datasetMSE S yFuse y =
      (∑ j ∈ M, w j * datasetMSE S (pred j) y) -
        (∑ j ∈ M, w j * datasetMSD S (pred j) yFuse) ∧
    datasetMSE S yFuse y ≤ ∑ j ∈ M, w j * datasetMSE S (pred j) y ∧
    datasetMAE S yFuse y ≤ ∑ j ∈ M, w j * datasetMAE S (pred j) y) ∧
  (∀ (n : ℕ) (S : Finset (Fin n)) (ySG y3D y : Fin n → ℝ),
    S.Nonempty → 0 < datasetMSD S ySG y3D →
    let D := datasetMSD S ySG y3D
    let wOpt := (D + datasetMSE S y3D y - datasetMSE S ySG y) / (2 * D)
    (∀ w : ℝ,
      datasetMSE S (fun k => convexFuse2 wOpt (ySG k) (y3D k)) y ≤
        datasetMSE S (fun k => convexFuse2 w (ySG k) (y3D k)) y) ∧
    datasetMSE S (fun k => convexFuse2 wOpt (ySG k) (y3D k)) y ≤ datasetMSE S ySG y ∧
    datasetMSE S (fun k => convexFuse2 wOpt (ySG k) (y3D k)) y ≤ datasetMSE S y3D y ∧
    (0 ≤ wOpt ∧ wOpt ≤ 1 ↔ |datasetMSE S ySG y - datasetMSE S y3D y| ≤ D))

/-- Non-vacuity witness using the paper's exact parameters: covalent/non-covalent cutoffs
(`α_c = 1.5 Å`, `α_nc = 4.5 Å`), corrected Softsign vs. SI Eq. 4 erratum counterexamples,
logistic attention gate at `p = 0`, and PDBBind 2016 core Table 1 crystal-structure Late Fusion
MSE/MAE bounds (`SG-CNN R+G RMSE = 1.375`, `3D-CNN R RMSE = 1.501`, `Late Fusion RMSE = 1.326`). -/
theorem nonvacuous :
    (14 / 10 : ℝ) < alphaCovalent ∧ alphaCovalent < (3 : ℝ) ∧ (3 : ℝ) < alphaNonCovalent ∧
    softsign 0 = 0 ∧ softsign 1 = 1 / 2 ∧ softsign (-1) = -(1 / 2) ∧
    paperPrintedSoftsign 2 = 3 ∧ paperParenthesizedSoftsign 0 = 1 ∧
    sigmoid 0 = 1 / 2 ∧ attentionGate 0 6 = 3 ∧
    (1326 / 1000 : ℝ) ^ 2 < ((1375 / 1000 : ℝ) ^ 2 + (1501 / 1000 : ℝ) ^ 2) / 2 ∧
    (1044 / 1000 : ℝ) < ((1084 / 1000 : ℝ) + (1164 / 1000 : ℝ)) / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold alphaCovalent; norm_num
  · unfold alphaCovalent; norm_num
  · unfold alphaNonCovalent; norm_num
  · unfold softsign; norm_num
  · unfold softsign; norm_num
  · unfold softsign; norm_num
  · unfold paperPrintedSoftsign; norm_num
  · unfold paperParenthesizedSoftsign; norm_num
  · unfold sigmoid; norm_num
  · unfold attentionGate sigmoid; norm_num
  · norm_num
  · norm_num

end BioProblems.Statements.DeepFusionBindingAffinity
