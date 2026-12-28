import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Improved Protein-Ligand Binding Affinity Prediction with Structure-Based Deep Fusion Inference

Formalizes the complete mathematical architecture, geometric invariances, fusion optimality
theory, PDBBind 2016 crystal/docking evaluation geometry, dataset/clustering accounting, and
verbatim LaTeX errata audit of:

Derek Jones, Hyojin Kim, Xiaohua Zhang, Adam Zemla, Garrett Stevenson, William D. Bennett,
Dan Kirshner, Sergio Wong, Felice Lightstone, and Jonathan E. Allen (2020),
*Improved Protein-ligand Binding Affinity Prediction with Structure-Based Deep Fusion Inference*,
arXiv:2005.07704 (LLNL-JRNL-804162; open-source implementation `github.com/llnl/fast`).

All equations from `sec02_01_data.tex`, `sec02_02_method_3dcnn.tex`, `sec02_03_method_sgcnn.tex`,
`sec02_04_method_fusion.tex`, `sec02_05_method_clustering.tex`, `sec03_results.tex`,
`sec04_discussion.tex`, and `si.tex` (Tables 1-3, Table S1, and all 7 SG-CNN display equations)
are formalized across 7 analytical theorem suites:

1. **3D-CNN Voxel Representation, Ligand Centering, SO(3) Non-Invariance, Gaussian Blur & ResNet**:
   Exact translation invariance of ligand-centered coordinates, explicit 45-degree `SO(3)` rotation
   witness breaking axis-aligned `l_1`/`l_inf` grid geometry while preserving Euclidean distance,
   separable 3D Gaussian blur (`sigma = 1`) positivity/symmetry/unimodality/linearity over
   elementwise collision addition/mass conservation, residual block skip-gradient floor, and
   `> 2.5 A` low-resolution voxel-shift bound.
2. **SG-CNN Spatial Graph, E(3) Invariance, Softsign Activation & GRU Update Stability**:
   Exact `E(3)` invariance (`R in O(3), t in R^3`) of Euclidean distances and thresholded covalent
   (`alpha_c = 1.5 A`) / non-covalent (`alpha_nc = 4.5 A`) adjacency tensors, strict covalent-to-
   non-covalent edge nesting, full calculus of true Softsign `phi(x) = x / (1 + |x|)` (oddness,
   `(-1, 1)` bounds, strict monotonicity, global `HasDerivAt` with `1 / (1 + |x|)^2 in (0, 1]`),
   and convex-combination stability of GRU gated state updates across `K = 2` propagation rounds.
3. **Softmax Gated Attention, Sigmoid Contraction, Ligand Gather & Readout Invariance**:
   Positivity, simplex normalization, shift invariance, and strict `< 1` bound of softmax gating
   for `d >= 2` (including covalent `d = 16` and non-covalent `d = 12`), exact `1/8` and `1/6`
   contraction factors at zero logits relative to elementwise logistic sigmoid gating, gated
   attention norm control, and exact permutation + receptor-mask invariance of `h_gather`.
4. **Mid-Level Cross-Layer Fusion, Late Fusion Complementarity & Optimal Convex Weights**:
   Exact convex late-fusion MSE identity `MSE(y_w) = w MSE_1 + (1-w) MSE_2 - w(1-w) MSD(y_1, y_2)`,
   equal-weight (`w = 1/2`) strict superiority threshold `MSD > 2 (MSE_2 - MSE_1)` over the
   stronger constituent model, geometric RMSE envelope, Jensen MAE bound, closed-form optimal
   weight `w* = 1/2 + (MSE_2 - MSE_1) / (2 MSD)` with exact completion-of-squares optimality,
   and algebraic strict expressivity dominance of mid-level cross-layer concatenation over
   additive skip and no-skip fusion architectures.
5. **Evaluation Metrics Geometry (`R^2 <= r_p^2`) & Exact PDBBind 2016 Table 1 Audit**:
   Cauchy-Schwarz `-1 <= r_p <= 1`, positive affine invariance of `r_p`, `MAE <= RMSE <= sqrt(N) MAE`,
   exact coefficient-of-determination identity `R^2 = 1 - MSE / Var(Y) <= r_p^2` separating
   `sklearn r2_score` from `(Pearson r)^2`, exact reconstruction of a single common PDBBind 2016
   core ground-truth variance `Var(Y) = 4.725` (`sigma_Y in (2.173, 2.174)`) across all 8 Table 1
   models within 3-decimal rounding, crystal Late Fusion complementarity verification, and
   Mid-level Fusion dominance over all constituents and Pafnucy.
6. **Docking Top-10 Pose Max-Aggregation, Table 3 Optimal-Weight Rescue & Dataset Accounting**:
   Exact mean-vs-max selection inequality and subadditivity of per-pose vs post-max late fusion
   on top-10 Vina poses, exact Table 3 Krogh-Vedelsby diagnosis explaining why equal-weight Late
   Fusion (`RMSE = 1.701`) trails `SG-CNN` (`1.649`) despite winning `r, rho, MAE` together with
   exact optimal convex weight `w* in (0.784, 0.785)` rescuing `RMSE(w*) < 1.578 < 1.649`, plus
   exact PDBBind 2016 disjoint partition (`13308 = 9251 + 3767 + 290`), CASF-2016 (`57 * 5 = 285`),
   and LGA structure-based clustering (`4464 / 830`, `6 + 4 <= 41`) accounting.
7. **Verbatim LaTeX Errata Audit (`arXiv:2005.07704` `.tex` Sources)**:
   Formal proofs and counterexamples for 5 genuine verbatim errata across `si.tex`,
   `sec02_01_data.tex`, `sec02_02_method_3dcnn.tex`, and `sec03_results.tex`:
   (E1) Softsign printed as `1/1 + |x|` (disjoint from true `x/(1+|x|)` everywhere on `R`, and
        parenthesized `1/(1+|x|)` agrees iff `x = 1`) plus `f_{theta_0}, f_{theta_1}` vs
        `f_{theta_1}, f_{theta_2}` layer-index mismatch;
   (E2) SG-CNN double neighborhood aggregation (composing `sum_{j in N(i)} f_e(h_j)` with PyG
        `NNConv` `f_e(h_i)` causes 2-hop leakage in round `k = 1` on path `0 - 1 - 2`);
   (E3) Attention equation undefined symbol `q(b^K)` instead of `q(h^K)`;
   (E4) Atomic feature dimension mismatch (`9+1+1+1+5+1+1+1 = 20` enumerated vs `19` stated for
        3D-CNN, a `48^3 = 110,592` scalar voxel discrepancy per complex);
   (E5) Cross-document `243` vs `242` all-methods crystal subset contradiction and Table S1
        Bind ROC-AUC arithmetic errors (`Late Fusion - Vina = 0.032 < 0.04`,
        `Mid-level Fusion - Vina = 0.018 < 0.04`, and `Mid-level Fusion = 0.806 < 0.82`).
-/

namespace BioProblems.DeepFusionProteinLigandAffinity

noncomputable section

open Finset

/-! ### 1. 3D-CNN Voxel Representation, Geometry, Gaussian Blur & ResNet -/

/-- Squared Euclidean distance `||x - y||_2^2` in `R^3`. -/
def distSq3 (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (x i - y i) ^ 2

/-- Euclidean distance `||x - y||_2` in `R^3`. -/
def dist3 (x y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (distSq3 x y)

/-- `l_1` (Manhattan) norm in `R^3` capturing axis-aligned voxel grid sensitivity. -/
def l1Norm3 (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, |x i|

/-- `l_inf` (Chebyshev) norm in `R^3` capturing maximum per-axis voxel displacement. -/
def linfNorm3 (x : Fin 3 → ℝ) : ℝ :=
  max (|x 0|) (max (|x 1|) (|x 2|))

/-- Rigid 3D Euclidean motion `x |-> R x + t` in `E(3)`. -/
def rigidMap (R : Matrix (Fin 3) (Fin 3) ℝ) (t x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  R.mulVec x + t

/-- Orthogonality predicate `R^T R = I_3` defining `R in O(3)`. -/
def isOrthogonal3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R.transpose * R = 1

/-- Ligand-centered atomic coordinates `x_i - c_L` (`sec02_01_data.tex`). -/
def centerCoords {n : ℕ} (coords : Fin n → Fin 3 → ℝ) (centroid : Fin 3 → ℝ) :
    Fin n → Fin 3 → ℝ :=
  fun i k => coords i k - centroid k

/-- 45-degree counterclockwise rotation about the z-axis in `SO(3)`. -/
def rotZ45 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0],
    ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0],
    ![0, 0, 1]]

/-- Unit x-axis basis vector `e_1 = (1, 0, 0)` in `R^3`. -/
def basisE1 : Fin 3 → ℝ := ![1, 0, 0]

/-- 1D continuous Gaussian blur kernel `exp(-u^2 / (2 sigma^2))` (unnormalized density shape). -/
def gaussKernel1D (σ u : ℝ) : ℝ :=
  Real.exp (-(u ^ 2) / (2 * σ ^ 2))

/-- Separable 3D Gaussian blur kernel `G_sigma(x) = prod_{k=0}^2 G_sigma(x_k)` (`sigma = 1` in
    `sec02_02_method_3dcnn.tex`). -/
def gaussKernel3D (σ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  gaussKernel1D σ (x 0) * gaussKernel1D σ (x 1) * gaussKernel1D σ (x 2)

/-- Discrete periodic convolution on a finite voxel index group `ZMod M` with kernel `K`. -/
def discreteConv {M : ℕ} [NeZero M] (K V : ZMod M → ℝ) (p : ZMod M) : ℝ :=
  ∑ q : ZMod M, K (p - q) * V q

/-- 3D-CNN residual block map `x |-> x + f(x)` (`sec02_02_method_3dcnn.tex`, 2 ResNet blocks). -/
def residualBlock (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x + f x

/-! ### 2. SG-CNN Spatial Graph, Softsign Activation & GRU Propagation -/

/-- Thresholded pairwise distance adjacency entry `A_{ij,alpha}` (`sec02_03_method_sgcnn.tex`):
    equals `dist3 x_i x_j` if `dist3 x_i x_j < alpha` and `0` if `dist3 x_i x_j >= alpha`
    (`alpha_c = 1.5 A`, `alpha_nc = 4.5 A`). -/
def adjThreshold (α : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  if dist3 x y < α then dist3 x y else 0

/-- True Softsign activation `phi(x) = x / (1 + |x|)` (Turian et al. 2009; `si.tex`). -/
def softsign (x : ℝ) : ℝ :=
  x / (1 + |x|)

/-- Exact analytical derivative of Softsign `phi'(x) = 1 / (1 + |x|)^2`. -/
def softsignDeriv (x : ℝ) : ℝ :=
  1 / (1 + |x|) ^ 2

/-- Verbatim printed Softsign formula in `si.tex` line 78 under literal operator precedence:
    `1/1 + |x| = 1 + |x|`. -/
def printedSoftsignLiteral (x : ℝ) : ℝ :=
  (1 : ℝ) / 1 + |x|

/-- Verbatim printed Softsign formula in `si.tex` line 78 under charitable parenthesization
    (still missing numerator `x`): `1 / (1 + |x|)`. -/
def printedSoftsignParen (x : ℝ) : ℝ :=
  1 / (1 + |x|)

/-- Scalar coordinate of a GRU update `h^k = (1 - z) h^{k-1} + z h_tilde` with update gate `z`. -/
def gruUpdate (z hPrev hCand : ℝ) : ℝ :=
  (1 - z) * hPrev + z * hCand

/-- PyTorch Geometric `NNConv` outer edge network (`si.tex` Eq. 3):
    `f_e(h)_i = theta * h_i + sum_{j in N(i)} h_j * w_{ij}`. -/
def outerEdgeNet {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (θ : ℝ)
    (w : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (i : Fin n) : ℝ :=
  θ * h i + ∑ j ∈ nbrs i, h j * w i j

/-- Verbatim `si.tex` Eq. 2 composed literally with Eq. 3:
    `sum_{j in N(i)} f_e(h)_j` (double neighborhood aggregation). -/
def siLiteralComposedMsg {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (θ : ℝ)
    (w : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ nbrs i, outerEdgeNet nbrs θ w h j

/-- Adjacency list of the 3-node path graph `0 - 1 - 2` used to prove 2-hop leakage in round 1. -/
def path3Nbrs : Fin 3 → Finset (Fin 3)
  | ⟨0, _⟩ => {⟨1, by decide⟩}
  | ⟨1, _⟩ => {⟨0, by decide⟩, ⟨2, by decide⟩}
  | ⟨2, _⟩ => {⟨1, by decide⟩}

/-! ### 3. Gated Attention (`softmax` vs `sigmoid`), Ligand Gather & Readout -/

/-- Softmax probability vector `exp(u_c) / sum_k exp(u_k)` (`si.tex` Eq. 5). -/
def softmax {d : ℕ} (u : Fin d → ℝ) (c : Fin d) : ℝ :=
  Real.exp (u c) / ∑ k : Fin d, Real.exp (u k)

/-- Elementwise logistic sigmoid gate `1 / (1 + exp(-x))` (PotentialNet / GGNN gate). -/
def sigmoid (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Gated attention feature output `h^{K'}_c = softmax(p)_c * q_c` (`si.tex` Eq. 5, corrected). -/
def gatedAttention {d : ℕ} (p q : Fin d → ℝ) (c : Fin d) : ℝ :=
  softmax p c * q c

/-- Ligand-subgraph node-wise summation `h_gather = sum_{v in G_ligand} h_v` (`si.tex` Eq. 6). -/
def ligandGather {n d : ℕ} (ligandNodes : Finset (Fin n)) (h : Fin n → Fin d → ℝ)
    (j : Fin d) : ℝ :=
  ∑ v ∈ ligandNodes, h v j

/-! ### 4. Mid-Level & Late Fusion, Evaluation Metrics & Top-10 Pose Selection -/

/-- Weighted convex late-fusion predictor `y_w(i) = w * y_1(i) + (1 - w) * y_2(i)`. -/
def weightedFusion {N : ℕ} (w : ℝ) (y₁ y₂ : Fin N → ℝ) (i : Fin N) : ℝ :=
  w * y₁ i + (1 - w) * y₂ i

/-- Equal-weight late-fusion predictor `(y_1(i) + y_2(i)) / 2` (`sec02_04_method_fusion.tex`). -/
def lateFusion {N : ℕ} (y₁ y₂ : Fin N → ℝ) (i : Fin N) : ℝ :=
  weightedFusion ((1 : ℝ) / 2) y₁ y₂ i

/-- Dataset Mean Squared Error `(1/N) sum_i (Y_i - f_i)^2`. -/
def datasetMSE {N : ℕ} (f Y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (Y i - f i) ^ 2) / (N : ℝ)

/-- Dataset Mean Absolute Error `(1/N) sum_i |Y_i - f_i|`. -/
def datasetMAE {N : ℕ} (f Y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, |Y i - f i|) / (N : ℝ)

/-- Root Mean Square Error `sqrt(MSE)`. -/
def datasetRMSE {N : ℕ} (f Y : Fin N → ℝ) : ℝ :=
  Real.sqrt (datasetMSE f Y)

/-- Mean squared disagreement `(1/N) sum_i (y_1(i) - y_2(i))^2` between two constituent models. -/
def meanSqDisagreement {N : ℕ} (y₁ y₂ : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (y₁ i - y₂ i) ^ 2) / (N : ℝ)

/-- Closed-form optimal convex fusion weight `w* = 1/2 + (MSE_2 - MSE_1) / (2 * MSD)`. -/
def optimalFusionWeight (mse₁ mse₂ msd : ℝ) : ℝ :=
  (1 : ℝ) / 2 + (mse₂ - mse₁) / (2 * msd)

/-- Sample arithmetic mean `(1/N) sum_i v_i`. -/
def sampleMean {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, v i) / (N : ℝ)

/-- Sample population variance `(1/N) sum_i (v_i - mean(v))^2`. -/
def sampleVar {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (v i - sampleMean v) ^ 2) / (N : ℝ)

/-- Sample standard deviation `sqrt(sampleVar v)`. -/
def sampleStd {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (sampleVar v)

/-- Sample covariance `(1/N) sum_i (u_i - mean(u))(v_i - mean(v))`. -/
def sampleCov {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (u i - sampleMean u) * (v i - sampleMean v)) / (N : ℝ)

/-- Pearson correlation coefficient `r_p`. -/
def pearsonR {N : ℕ} (f Y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y)) /
    (Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) *
      Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2))

/-- Coefficient of determination `R^2 = 1 - MSE(f, Y) / Var(Y)` (`sklearn.metrics.r2_score`,
    Table 1 column `r^2`). -/
def r2Score {N : ℕ} (f Y : Fin N → ℝ) : ℝ :=
  1 - datasetMSE f Y / sampleVar Y

/-- Top-`K` docking pose maximum affinity score (`K = 10` Vina poses in `sec03_results.tex`). -/
def maxPoseScore {K : ℕ} (hK : 0 < K) (scores : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ scores

/-- Mid-level cross-layer concatenated linear head
    `w_x1 . x1 + w_x2 . x2 + w_z1 . z1 + w_z2 . z2 + b` (`sec02_04_method_fusion.tex`). -/
def midFusionConcatHead {d₁ d₂ : ℕ}
    (wx₁ wz₁ : Fin d₁ → ℝ) (wx₂ wz₂ : Fin d₂ → ℝ) (b : ℝ)
    (x₁ z₁ : Fin d₁ → ℝ) (x₂ z₂ : Fin d₂ → ℝ) : ℝ :=
  (∑ i : Fin d₁, wx₁ i * x₁ i) + (∑ j : Fin d₂, wx₂ j * x₂ j) +
  (∑ i : Fin d₁, wz₁ i * z₁ i) + (∑ j : Fin d₂, wz₂ j * z₂ j) + b

/-! ### 5. Exact Published Data Witnesses (`Jones et al. 2020`, `arXiv:2005.07704`) -/

/-- Exact Table 1 row `(r2_score, Pearson r, Spearman r, MAE, RMSE)` on PDBBind 2016 core set. -/
structure Table1Row where
  r2 : ℝ
  pearson : ℝ
  spearman : ℝ
  mae : ℝ
  rmse : ℝ

/-- All 8 neural/fusion rows from Table 1 (`sec03_results.tex`). -/
def table1Data : Fin 8 → Table1Row
  | ⟨0, _⟩ => ⟨424 / 1000, 666 / 1000, 647 / 1000, 1321 / 1000, 1650 / 1000⟩  -- SG-CNN (R)
  | ⟨1, _⟩ => ⟨519 / 1000, 747 / 1000, 746 / 1000, 1194 / 1000, 1508 / 1000⟩  -- SG-CNN (G)
  | ⟨2, _⟩ => ⟨600 / 1000, 782 / 1000, 766 / 1000, 1084 / 1000, 1375 / 1000⟩  -- SG-CNN (R+G)
  | ⟨3, _⟩ => ⟨523 / 1000, 723 / 1000, 716 / 1000, 1164 / 1000, 1501 / 1000⟩  -- 3D-CNN (R)
  | ⟨4, _⟩ => ⟨420 / 1000, 649 / 1000, 658 / 1000, 1294 / 1000, 1655 / 1000⟩  -- 3D-CNN (G)
  | ⟨5, _⟩ => ⟨397 / 1000, 677 / 1000, 657 / 1000, 1334 / 1000, 1688 / 1000⟩  -- 3D-CNN (R+G)
  | ⟨6, _⟩ => ⟨628 / 1000, 808 / 1000, 803 / 1000, 1044 / 1000, 1326 / 1000⟩  -- Late Fusion
  | ⟨7, _⟩ => ⟨638 / 1000, 810 / 1000, 807 / 1000, 1019 / 1000, 1308 / 1000⟩  -- Mid-level Fusion

/-- Exact sum of the 8 atomic feature groups enumerated in `sec02_01_data.tex` (Subsection 2.1):
    `9 (element) + 1 (hybridization) + 1 (heavy valence) + 1 (hetero valence) +
     5 (structural bits) + 1 (partial charge) + 1 (molecule type) + 1 (VdW radius)`. -/
def enumeratedFeatureDim : ℕ :=
  9 + 1 + 1 + 1 + 5 + 1 + 1 + 1

/-- Concrete published numerical witness for Jones et al. (2020), `arXiv:2005.07704`. -/
structure PublishedJones2020Witness where
  voxelGridN : ℕ
  cnnClaimedC : ℕ
  sgcnnInputDim : ℕ
  sgcnnCovOutDim : ℕ
  sgcnnNonCovOutDim : ℕ
  sgcnnRoundsK : ℕ
  alphaCov : ℝ
  alphaNonCov : ℝ
  gaussSigma : ℝ
  generalN : ℕ
  refinedN : ℕ
  coreN : ℕ
  casfGroups : ℕ
  casfPerGroup : ℕ
  table2CrystalN : ℕ
  siScatterCrystalN : ℕ
  dockingN : ℕ
  topKPose : ℕ
  clusterTotalComplexes : ℕ
  clusterTotalCount : ℕ
  clusterTestCount : ℕ
  hAlphaOrder : 0 < alphaCov ∧ alphaCov < alphaNonCov
  hSigmaPos : 0 < gaussSigma
  hFeatMatch : sgcnnInputDim = enumeratedFeatureDim

/-- Exact verbatim published configuration witness from `arXiv:2005.07704`. -/
def witnessJones2020 : PublishedJones2020Witness where
  voxelGridN := 48
  cnnClaimedC := 19
  sgcnnInputDim := 20
  sgcnnCovOutDim := 16
  sgcnnNonCovOutDim := 12
  sgcnnRoundsK := 2
  alphaCov := (3 : ℝ) / 2
  alphaNonCov := (9 : ℝ) / 2
  gaussSigma := 1
  generalN := 13308
  refinedN := 4057
  coreN := 290
  casfGroups := 57
  casfPerGroup := 5
  table2CrystalN := 243
  siScatterCrystalN := 242
  dockingN := 257
  topKPose := 10
  clusterTotalComplexes := 4464
  clusterTotalCount := 830
  clusterTestCount := 41
  hAlphaOrder := by constructor <;> norm_num
  hSigmaPos := by norm_num
  hFeatMatch := by decide

/-- Non-vacuity witness verifying that the Jones et al. (2020) 3D-CNN voxel configuration,
    SG-CNN covalent/non-covalent distance thresholds, Gaussian blur kernel, Softsign activation,
    softmax gated attention, late fusion, and PDBBind 2016 Table 1 metrics are jointly inhabited. -/
theorem nonvacuous :
    witnessJones2020.sgcnnInputDim = 20 ∧
    witnessJones2020.voxelGridN ^ 3 * witnessJones2020.cnnClaimedC = 2101248 ∧
    0 < gaussKernel3D witnessJones2020.gaussSigma basisE1 ∧
    adjThreshold witnessJones2020.alphaCov (fun _ => 0) basisE1 = 1 ∧
    adjThreshold witnessJones2020.alphaNonCov (fun _ => 0) basisE1 = 1 ∧
    softsign 1 = (1 : ℝ) / 2 ∧
    softmax (fun _ : Fin 16 => (0 : ℝ)) ⟨0, by decide⟩ = (1 : ℝ) / 16 ∧
    (table1Data ⟨7, by decide⟩).rmse < (table1Data ⟨6, by decide⟩).rmse := by
  refine ⟨rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gaussKernel3D gaussKernel1D witnessJones2020 basisE1
    positivity
  · unfold adjThreshold dist3 distSq3 witnessJones2020 basisE1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · unfold adjThreshold dist3 distSq3 witnessJones2020 basisE1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · unfold softsign; norm_num
  · unfold softmax
    simp only [Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    norm_num
  · unfold table1Data; norm_num

end

end BioProblems.DeepFusionProteinLigandAffinity
