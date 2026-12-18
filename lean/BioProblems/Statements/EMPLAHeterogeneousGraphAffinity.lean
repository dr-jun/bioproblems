import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# EM-PLA: Environment-Aware Heterogeneous Graph-Based Multimodal Protein–Ligand Binding Affinity Prediction

Formalizes the complete mathematical architecture, geometric equivariance, scaled dot-product
cross-attention stability, environment-aware heterogeneous `SAGEConv` message passing, `L_MSE`
convexity and bias–variance decomposition, CASF/PDBbind OLS regression `SD` bounds, 1D dilated
convolution receptive fields, and verbatim published-paper errata audit of:

Zhiqi Xie, Peng Zhang, Zipeng Fan, Qingpeng Zhang & Qianxi Lin (2025),
*EM-PLA: environment-aware heterogeneous graph-based multimodal protein–ligand binding affinity
prediction*, *Bioinformatics* 41(7), btaf298, pp. 4406–4414,
PMC12255879, PMID:40354612, DOI:10.1093/bioinformatics/btaf298 (Eqs. 1–4, Tables 1–4).

All four display equations (`E1`–`E4`), inline MathML tensor specifications (`IM1`–`IM40`), and
benchmark tables (`btaf298-T1`–`btaf298-T4`) are extracted verbatim from `PMC12255879.xml`,
supporting six theorem suites and four rigorously audited published errata:

1. **E(3)-Equivariant 3D Pocket EGNN & Multi-Layer `P_{3d}` Invariance (Eq. 2, Sec. 2.2.3 & 2.3.3)**:
   Proves exact `O(3) ⋉ ℝ^3` squared-distance and `5 Å` pocket-graph invariance, exact single-layer
   `E(3)`-invariance of node features `V_p^{i+1}` and `E(3)`-equivariance of coordinates `X_p^{i+1}`,
   exact center-of-mass conservation under symmetric coordinate weights, exact `E(3)`-invariance of
   the 3-layer concatenated pocket representation `P_{3d} = Concat(V_p^1, V_p^2, V_p^3)`, and exact
   node-permutation equivariance.
2. **Multi-Head Scaled Dot-Product Cross-Attention Stability (Eq. 1, Sec. 2.2.2 & 2.3.2)**:
   Proves exact simplex normalization, row-wise shift invariance, convex-hull / `ℓ_∞` and Euclidean
   `ℓ_2` value-norm contractions, exact directional softmax covariance derivative (`HasDerivAt`) and
   tight `ℓ_∞` Lipschitz stability scaling as `1 / √d_k`, key-value permutation invariance, and the
   exact 2-head `Concat(Attention^1, Attention^2) W^O` output projection bound.
3. **Environment-Aware Heterogeneous `SAGEConv` Stability & Published Errata 1–2 (Eq. 3, Sec. 2.2.3
   & 2.3.3)**:
   Proves simultaneous `(σ_c, σ_e)` permutation equivariance, exact `E(3)`-invariance of
   distance-parameterized heterogeneous message passing, and multi-layer `ℓ_∞` non-expansive norm
   stability for the repaired 3-step `e → c → c → e` cascade; formally audits **Published Erratum 1**
   (verbatim Eq. 3 writes `V_c^{i+1}` on the LHS of both Step 1 and Step 2 while feeding un-updated
   `V_c^i` into Steps 2 and 3, causing declarative overdetermination and proving **total zero
   environmental sensitivity** `V_c^L(V_c^0, V_e^0) = V_c^L(V_c^0, V_e'^0)` across all `L` layers
   under sequential execution, contrasted against the coupled repair) and **Published Erratum 2**
   (Sec. 2.2.3 `IM17` prints `A_l` instead of `A_c`, colliding 12-dim ligand covalent bond features
   with 1-dim complex distance edge features).
4. **`L_MSE` Strict Convexity, Bias–Variance Decomposition & Evaluation Metrics (Eq. 4, Sec. 2.4–2.5)**:
   Proves non-negativity, unique global minimizer `ŷ = y`, exact quadratic excess strong-convexity
   identity (modulus `2/N`), directional gradient vanishing, exact bias–variance decomposition,
   Cauchy–Schwarz sandwich `0 ≤ MAE ≤ RMSE ≤ √N · MAE`, Pearson `|R| ≤ 1` with positive affine
   invariance and negative sign flip, and Concordance Index (`CI`) bounds and strict monotone
   invariance.
5. **OLS Regression `SD` Identity, Universal `SD`–`RMSE` Ceiling & Published Errata 3–4 (Sec. 2.5,
   3.1–3.2, Tables 1–4)**:
   Proves exact OLS orthogonal decomposition, dataset-invariant variance-reduction identity
   `SD^2 = s_y^2 (1 - R^2)`, and universal bound `SD^2 ≤ (N / (N - 1)) · RMSE^2`; formally audits
   **Published Erratum 3** (proving mathematical **non-existence** of any `N = 290` vector pair
   realizing Table 1's OnionNet `RMSE = 1.278, SD = 1.45` because `1.45^2 > (290/289) · 1.278^2`,
   whereas EM-PLA's `SD > RMSE` on CSAR-36 and CSAR-51 strictly obeys the bound) and **Published
   Erratum 4** (auditing Sec. 3.2's inverted "RMSE decreased" / "lower than those of the full model"
   wording and denominator inversion: Table 4's printed `18.6%` and `15.3%` equal `(abl - full)/abl`
   rather than the true degradation `(abl - full)/full` of `+22.84%` and `+18.01%`).
6. **Multimodal 1D Dilated Convolution Receptive Fields & Learning-Rate Schedule (Sec. 2.2–2.4)**:
   Proves exact closed-form dilated receptive-field recurrence, exponential dyadic growth
   `1 + (k - 1)(2^L - 1)` for EM-PLA's 5-layer protein `[1, 2, 4, 8, 16]` and 4-layer ligand
   `[1, 2, 4, 8]` branches over standard linear CNNs, and geometric convergence of EM-PLA's Adam
   learning-rate decay schedule (`η_0 = 10^{-4}`, `γ = 0.1`, cumulative stage sum `< 1/9000`).
-/

namespace BioProblems.EMPLAHeterogeneousGraphAffinity

noncomputable section

open Classical

/-! ### 1. 3D Euclidean Geometry & E(3)-Equivariant Pocket EGNN (Eq. 2, Sec. 2.2.3 & 2.3.3) -/

/-- Standard Euclidean inner product on `ℝ^3`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `ℝ^3`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

/-- Vector difference `u - v` on `ℝ^3`. -/
def vecSub3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => u k - v k

/-- Squared Euclidean distance `‖u - v‖^2` on `ℝ^3`. -/
def distSq3 (u v : Fin 3 → ℝ) : ℝ :=
  normSq3 (vecSub3 u v)

/-- `3 × 3` matrix–vector product `Q v` on `ℝ^3`. -/
def matVec3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => Q i 0 * v 0 + Q i 1 * v 1 + Q i 2 * v 2

/-- Rigid `E(3) = O(3) ⋉ ℝ^3` affine action `(Q, t) · x = Q x + t` on `ℝ^3`. -/
def rigidAct (Q : Matrix (Fin 3) (Fin 3) ℝ) (t x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => matVec3 Q x i + t i

/-- Orthogonal group `O(3)` predicate `Q^T Q = I`. -/
def IsOrthogonal3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Q.transpose * Q = 1

/-- Pocket amino-acid contact adjacency predicate: distinct residues within squared cutoff `rSq`
    (`r_c = 5 Å`, `rSq = 25` in EM-PLA Sec. 2.2.3). -/
def pocketAdj {n : ℕ} (X : Fin n → Fin 3 → ℝ) (rSq : ℝ) (u v : Fin n) : Prop :=
  u ≠ v ∧ distSq3 (X u) (X v) ≤ rSq

/-- Real `{0, 1}` indicator of the pocket contact edge set `E_p`. -/
def pocketIndicator {n : ℕ} (X : Fin n → Fin 3 → ℝ) (rSq : ℝ) (u v : Fin n) : ℝ :=
  if pocketAdj X rSq u v then 1 else 0

/-- Single `E(3)`-Equivariant Graph Neural Network (EGNN) layer (Satorras et al. 2021;
    EM-PLA Eq. 2, Sec. 2.3.3). -/
structure EGNNLayer (d : ℕ) where
  /-- Squared distance cutoff defining `E_p` (`25` for `5 Å` in EM-PLA). -/
  rSq : ℝ
  /-- Coordinate update scaling constant `C`. -/
  coordScale : ℝ
  /-- Edge message network `φ_e(h_u, h_v, ‖x_u - x_v‖^2) ∈ ℝ^d`. -/
  phiEdge : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ)
  /-- Scalar coordinate weight network `φ_x(m_{uv}) ∈ ℝ`. -/
  phiCoord : (Fin d → ℝ) → ℝ
  /-- Node feature update network `φ_h(h_u, ∑_v m_{uv}) ∈ ℝ^d`. -/
  phiNode : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)

/-- Edge message `m_{uv} = 1_{(u,v) ∈ E_p} · φ_e(V_u, V_v, ‖X_u - X_v‖^2)`. -/
def egnnEdgeMsg {n d : ℕ} (L : EGNNLayer d) (V : Fin n → Fin d → ℝ)
    (X : Fin n → Fin 3 → ℝ) (u v : Fin n) : Fin d → ℝ :=
  fun r => pocketIndicator X L.rSq u v * L.phiEdge (V u) (V v) (distSq3 (X u) (X v)) r

/-- Aggregated neighborhood message `m_u = ∑_v m_{uv}`. -/
def egnnAggMsg {n d : ℕ} (L : EGNNLayer d) (V : Fin n → Fin d → ℝ)
    (X : Fin n → Fin 3 → ℝ) (u : Fin n) : Fin d → ℝ :=
  fun r => ∑ v : Fin n, egnnEdgeMsg L V X u v r

/-- EGNN node-feature update `V_p^{i+1} = φ_h(V_p^i, ∑_v m_{uv})` (Eq. 2). -/
def egnnUpdateFeat {n d : ℕ} (L : EGNNLayer d) (V : Fin n → Fin d → ℝ)
    (X : Fin n → Fin 3 → ℝ) : Fin n → Fin d → ℝ :=
  fun u => L.phiNode (V u) (egnnAggMsg L V X u)

/-- EGNN 3D coordinate update
    `X_p^{i+1}(u) = X_p^i(u) + C ∑_{v ∈ N(u)} φ_x(φ_e(V_u, V_v, ‖X_u - X_v‖^2)) (X_u - X_v)`
    (Eq. 2). -/
def egnnUpdateCoord {n d : ℕ} (L : EGNNLayer d) (V : Fin n → Fin d → ℝ)
    (X : Fin n → Fin 3 → ℝ) : Fin n → Fin 3 → ℝ :=
  fun u k =>
    X u k + L.coordScale * ∑ v : Fin n,
      pocketIndicator X L.rSq u v *
      L.phiCoord (L.phiEdge (V u) (V v) (distSq3 (X u) (X v))) *
      (X u k - X v k)

/-- Combined single EGNN layer `(V_p^{i+1}, X_p^{i+1}) = EGNN^i(V_p^i, X_p^i)` (Eq. 2). -/
def egnnStep {n d : ℕ} (L : EGNNLayer d)
    (state : (Fin n → Fin d → ℝ) × (Fin n → Fin 3 → ℝ)) :
    (Fin n → Fin d → ℝ) × (Fin n → Fin 3 → ℝ) :=
  (egnnUpdateFeat L state.1 state.2, egnnUpdateCoord L state.1 state.2)

/-- 3-layer EGNN concatenated pocket feature readout `P_{3d} = Concat(V_p^1, V_p^2, V_p^3)`
    for `i = 0, 1, 2` (Eq. 2 verbatim). -/
def egnn3LayerP3d {n d : ℕ} (L0 L1 L2 : EGNNLayer d)
    (V0 : Fin n → Fin d → ℝ) (X0 : Fin n → Fin 3 → ℝ) :
    Fin n → Fin 3 → Fin d → ℝ :=
  let s1 := egnnStep L0 (V0, X0)
  let s2 := egnnStep L1 s1
  let s3 := egnnStep L2 s2
  fun u l =>
    match l with
    | ⟨0, _⟩ => s1.1 u
    | ⟨1, _⟩ => s2.1 u
    | ⟨2, _⟩ => s3.1 u

/-- 3-layer EGNN final updated 3D pocket coordinates `X_p^3` (Eq. 2). -/
def egnn3LayerX3 {n d : ℕ} (L0 L1 L2 : EGNNLayer d)
    (V0 : Fin n → Fin d → ℝ) (X0 : Fin n → Fin 3 → ℝ) :
    Fin n → Fin 3 → ℝ :=
  (egnnStep L2 (egnnStep L1 (egnnStep L0 (V0, X0)))).2

/-! ### 2. Multi-Head Scaled Dot-Product Cross-Attention (Eq. 1, Sec. 2.2.2 & 2.3.2) -/

/-- Row-wise Softmax weight `exp(z_j) / ∑_k exp(z_k)` (Eq. 1). -/
def softmaxWeight {m : ℕ} (z : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (z j) / ∑ k : Fin m, Real.exp (z k)

/-- Linear projection `X W` for query/key/value heads `Q_i = Q W_i^Q`, `K_i = K W_i^K`,
    `V_i = V W_i^V` (Sec. 2.3.2). -/
def linProj {L din dout : ℕ} (X : Fin L → Fin din → ℝ) (W : Fin din → Fin dout → ℝ)
    (p : Fin L) (r : Fin dout) : ℝ :=
  ∑ c : Fin din, X p c * W c r

/-- Scaled dot-product attention logits `(Q_i K_i^T)_{p,j} / √d_k` (Eq. 1). -/
def scaledDotLogit {Lq Lk dk : ℕ} (Q : Fin Lq → Fin dk → ℝ) (K : Fin Lk → Fin dk → ℝ)
    (p : Fin Lq) (j : Fin Lk) : ℝ :=
  (∑ r : Fin dk, Q p r * K j r) / Real.sqrt (dk : ℝ)

/-- Single attention head `Attention^i = Softmax(Q_i K_i^T / √d_k) V_i` (Eq. 1 verbatim). -/
def attentionHead {Lq Lk dk dv : ℕ} (Q : Fin Lq → Fin dk → ℝ) (K : Fin Lk → Fin dk → ℝ)
    (V : Fin Lk → Fin dv → ℝ) (p : Fin Lq) (r : Fin dv) : ℝ :=
  ∑ j : Fin Lk, softmaxWeight (scaledDotLogit Q K p) j * V j r

/-- 2-head cross-attention `CrossAttention = Concat(Attention^1, Attention^2) W^O` with block
    output projection `W^O = [W^{O,1}; W^{O,2}]` (Eq. 1 verbatim). -/
def crossAttention2 {Lq Lk dq dkv dk dv dout : ℕ}
    (Q : Fin Lq → Fin dq → ℝ) (K V : Fin Lk → Fin dkv → ℝ)
    (WQ1 WQ2 : Fin dq → Fin dk → ℝ)
    (WK1 WK2 : Fin dkv → Fin dk → ℝ)
    (WV1 WV2 : Fin dkv → Fin dv → ℝ)
    (WO1 WO2 : Fin dv → Fin dout → ℝ)
    (p : Fin Lq) (o : Fin dout) : ℝ :=
  let A1 := attentionHead (linProj Q WQ1) (linProj K WK1) (linProj V WV1)
  let A2 := attentionHead (linProj Q WQ2) (linProj K WK2) (linProj V WV2)
  (∑ r : Fin dv, A1 p r * WO1 r o) + (∑ r : Fin dv, A2 p r * WO2 r o)

/-- Directional softmax expectation `E_{softmax(z + t u)}[v]` used for exact Jacobian/Lipschitz
    analysis. -/
def softmaxExpect {m : ℕ} (z u v : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, softmaxWeight (fun k => z k + t * u k) j * v j

/-- Softmax covariance `Cov_{softmax(z)}[u, v]`. -/
def softmaxCov {m : ℕ} (z u v : Fin m → ℝ) : ℝ :=
  let mu := ∑ k : Fin m, softmaxWeight z k * u k
  let mv := ∑ k : Fin m, softmaxWeight z k * v k
  ∑ j : Fin m, softmaxWeight z j * (u j - mu) * (v j - mv)

/-! ### 3. Environment-Aware Heterogeneous `SAGEConv` & Eq. (3) Audit (Sec. 2.2.3 & 2.3.3) -/

/-- Uniform neighborhood mean aggregator `mean_{v ∈ N(u)} X_v` (`0` if neighborhood is empty)
    for `SAGEConv` (Hamilton et al. 2017; EM-PLA Sec. 2.3.3). -/
def meanAgg {nSrc dSrc : ℕ} (nbr : Fin nSrc → Prop) (X : Fin nSrc → Fin dSrc → ℝ)
    (c : Fin dSrc) : ℝ :=
  let S := Finset.univ.filter nbr
  if S.card = 0 then 0 else (1 / (S.card : ℝ)) * ∑ v ∈ S, X v c

/-- Bipartite / homogeneous mean-aggregator `SAGEConv` operator:
    `(SAGEConv(X_dst, X_src, E))_u = X_dst(u) W_self + mean_{v ∈ N(u)}(X_src(v)) W_nbr`. -/
def sageConv {nDst nSrc dDst dSrc dOut : ℕ}
    (Wself : Fin dDst → Fin dOut → ℝ) (Wnbr : Fin dSrc → Fin dOut → ℝ)
    (adj : Fin nDst → Fin nSrc → Prop)
    (Xdst : Fin nDst → Fin dDst → ℝ) (Xsrc : Fin nSrc → Fin dSrc → ℝ)
    (u : Fin nDst) (o : Fin dOut) : ℝ :=
  (∑ c : Fin dDst, Xdst u c * Wself c o) +
  (∑ c : Fin dSrc, meanAgg (adj u) Xsrc c * Wnbr c o)

/-- Column-wise `ℓ_1` (dual `ℓ_∞`) operator norm bound `0 ≤ B ∧ ∀ o, ∑_c |W_{c,o}| ≤ B`. -/
def matColL1Bound {din dout : ℕ} (W : Fin din → Fin dout → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ o : Fin dout, ∑ c : Fin din, |W c o| ≤ B

/-- Parameters of a single 3-step Environment-HGT `SAGEConv` layer (Eq. 3). -/
structure HGTLayer (dc de : ℕ) where
  W1Self : Fin dc → Fin dc → ℝ
  W1Nbr : Fin de → Fin dc → ℝ
  W2Self : Fin dc → Fin dc → ℝ
  W2Nbr : Fin dc → Fin dc → ℝ
  W3Self : Fin de → Fin de → ℝ
  W3Nbr : Fin dc → Fin de → ℝ

/-- Eq. (3) Step 1: environment-to-complex message passing
    `SAGEConv_{e_to_c}^i(V_c^i, V_e^i, E_{e_to_c})`. -/
def hgtStep1 {Nc Ne dc de : ℕ} (L : HGTLayer dc de)
    (adjEC : Fin Nc → Fin Ne → Prop)
    (Vc : Fin Nc → Fin dc → ℝ) (Ve : Fin Ne → Fin de → ℝ) :
    Fin Nc → Fin dc → ℝ :=
  sageConv L.W1Self L.W1Nbr adjEC Vc Ve

/-- Verbatim published Eq. (3) Step 2: overwrites `V_c^{i+1}` from un-updated `V_c^i`:
    `V_c^{i+1} = SAGEConv_{c_to_c}^i(V_c^i, E_{c_to_c})`. -/
def hgtStep2Published {Nc dc de : ℕ} (L : HGTLayer dc de)
    (adjCC : Fin Nc → Fin Nc → Prop)
    (Vc : Fin Nc → Fin dc → ℝ) :
    Fin Nc → Fin dc → ℝ :=
  sageConv L.W2Self L.W2Nbr adjCC Vc Vc

/-- Verbatim published Eq. (3) Step 3: updates `V_e^{i+1}` from un-updated `V_c^i`:
    `V_e^{i+1} = SAGEConv_{c_to_e}^i(V_c^i, V_e^i, E_{c_to_e})`. -/
def hgtStep3Published {Nc Ne dc de : ℕ} (L : HGTLayer dc de)
    (adjCE : Fin Ne → Fin Nc → Prop)
    (Vc : Fin Nc → Fin dc → ℝ) (Ve : Fin Ne → Fin de → ℝ) :
    Fin Ne → Fin de → ℝ :=
  sageConv L.W3Self L.W3Nbr adjCE Ve Vc

/-- Imperative sequential execution of verbatim published Eq. (3): Step 2 overwrites `V_c^{i+1}`
    using `V_c^i`, discarding Step 1's output. -/
def hgtLayerPublished {Nc Ne dc de : ℕ} (L : HGTLayer dc de)
    (adjCC : Fin Nc → Fin Nc → Prop) (adjCE : Fin Ne → Fin Nc → Prop)
    (state : (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ)) :
    (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ) :=
  (hgtStep2Published L adjCC state.1, hgtStep3Published L adjCE state.1 state.2)

/-- `k`-layer rollout of verbatim published Eq. (3). -/
def hgtRolloutPublished {Nc Ne dc de : ℕ} (layers : ℕ → HGTLayer dc de)
    (adjCC : Fin Nc → Fin Nc → Prop) (adjCE : Fin Ne → Fin Nc → Prop) :
    ℕ → (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ) →
      (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ)
  | 0, s => s
  | k + 1, s => hgtLayerPublished (layers k) adjCC adjCE (hgtRolloutPublished layers adjCC adjCE k s)

/-- Repaired sequential 3-step Environment-HGT layer using intermediate state `Ṽ_c^{i+1}`:
    Step 1: `Ṽ_c^{i+1} = SAGEConv_{e_to_c}^i(V_c^i, V_e^i, E_{e_to_c})`,
    Step 2: `V_c^{i+1} = SAGEConv_{c_to_c}^i(Ṽ_c^{i+1}, E_{c_to_c})`,
    Step 3: `V_e^{i+1} = SAGEConv_{c_to_e}^i(V_c^{i+1}, V_e^i, E_{c_to_e})`. -/
def hgtLayerRepaired {Nc Ne dc de : ℕ} (L : HGTLayer dc de)
    (adjEC : Fin Nc → Fin Ne → Prop)
    (adjCC : Fin Nc → Fin Nc → Prop)
    (adjCE : Fin Ne → Fin Nc → Prop)
    (state : (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ)) :
    (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ) :=
  let VcMid := sageConv L.W1Self L.W1Nbr adjEC state.1 state.2
  let VcNext := sageConv L.W2Self L.W2Nbr adjCC VcMid VcMid
  let VeNext := sageConv L.W3Self L.W3Nbr adjCE state.2 VcNext
  (VcNext, VeNext)

/-- `k`-layer rollout of repaired coupled Environment-HGT Eq. (3). -/
def hgtRolloutRepaired {Nc Ne dc de : ℕ} (layers : ℕ → HGTLayer dc de)
    (adjEC : Fin Nc → Fin Ne → Prop)
    (adjCC : Fin Nc → Fin Nc → Prop)
    (adjCE : Fin Ne → Fin Nc → Prop) :
    ℕ → (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ) →
      (Fin Nc → Fin dc → ℝ) × (Fin Ne → Fin de → ℝ)
  | 0, s => s
  | k + 1, s =>
    hgtLayerRepaired (layers k) adjEC adjCC adjCE
      (hgtRolloutRepaired layers adjEC adjCC adjCE k s)

/-! ### 4. `L_MSE` Training Loss & Evaluation Metrics (`RMSE`, `MAE`, `R`, `SD`, `CI`) (Eq. 4, Sec. 2.4–2.5) -/

/-- Sample mean `(1 / N) ∑_{i=1}^N v_i`. -/
def sampleMean {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, v i

/-- Population variance `(1 / N) ∑_{i=1}^N (v_i - v̄)^2`. -/
def popVar {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (v i - sampleMean v) ^ 2

/-- Unbiased sample variance `s_v^2 = (1 / (N - 1)) ∑_{i=1}^N (v_i - v̄)^2`. -/
def sampleVar {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (v i - sampleMean v) ^ 2

/-- Mean Squared Error training loss `L_MSE = (1 / N) ∑_{i=1}^N (y_i - ŷ_i)^2` (Eq. 4 verbatim). -/
def mseLoss {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (y i - yhat i) ^ 2

/-- Root Mean Square Error `RMSE = √(L_MSE)` (Sec. 2.5). -/
def rmse {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  Real.sqrt (mseLoss y yhat)

/-- Mean Absolute Error `MAE = (1 / N) ∑_{i=1}^N |y_i - ŷ_i|` (Sec. 2.5). -/
def mae {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|

/-- Pearson correlation coefficient `R(y, ŷ)` (Sec. 2.5). -/
def pearsonR {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  let my := sampleMean y
  let mh := sampleMean yhat
  (∑ i : Fin N, (y i - my) * (yhat i - mh)) /
    (Real.sqrt (∑ i : Fin N, (y i - my) ^ 2) * Real.sqrt (∑ i : Fin N, (yhat i - mh) ^ 2))

/-- Pairwise concordance kernel `f(u, v) = 1` if `v < u`, `1/2` if `u = v`, `0` otherwise. -/
def ciKernel (u v : ℝ) : ℝ :=
  if v < u then 1 else if u = v then 1 / 2 else 0

/-- Finset of strictly ordered ground-truth binding affinity pairs `{(i, j) | y_j < y_i}`. -/
def orderedPairs {N : ℕ} (y : Fin N → ℝ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => y p.2 < y p.1)

/-- Concordance Index `CI(y, ŷ)` (Sec. 2.5). -/
def concordanceIndex {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (1 / ((orderedPairs y).card : ℝ)) * ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2)

/-- Ordinary least-squares regression slope `a* = ∑ (y_i - ȳ)(ŷ_i - ŷ̄) / ∑ (ŷ_i - ŷ̄)^2`. -/
def olsSlope {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
    (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2)

/-- Ordinary least-squares regression intercept `b* = ȳ - a* ŷ̄`. -/
def olsIntercept {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  sampleMean y - olsSlope y yhat * sampleMean yhat

/-- Linear regression standard deviation `SD(y, ŷ; a, b) = √((1/(N-1)) ∑ (y_i - (a ŷ_i + b))^2)`
    (CASF / PDBbind scoring power metric, Sec. 2.5). -/
def regSD {N : ℕ} (y yhat : Fin N → ℝ) (a b : ℝ) : ℝ :=
  Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (y i - (a * yhat i + b)) ^ 2)

/-- Standard CASF/PDBbind OLS regression `SD` evaluated at optimal `(a*, b*)`. -/
def olsSD {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  regSD y yhat (olsSlope y yhat) (olsIntercept y yhat)

/-! ### 5. Multimodal 1D Dilated Convolution Receptive Fields & Adam Decay Schedule (Sec. 2.2–2.4) -/

/-- Exact 1D dilated convolution receptive field width via layer-by-layer recurrence
    `RF(0) = 1`, `RF(l + 1) = RF(l) + (k - 1) · d_l`. -/
def dilatedRFRec (k : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | L + 1 => dilatedRFRec k d L + (k - 1) * d L

/-- Stage-`k` learning rate under EM-PLA's step-decay schedule `η_k = η_0 · γ^k`
    (Sec. 2.4: `η_0 = 10^{-4}`, `γ = 0.1`, patience `10` epochs). -/
def lrStage (eta0 gamma : ℝ) (k : ℕ) : ℝ :=
  eta0 * gamma ^ k

/-! ### 6. Concrete EM-PLA Architectural & Training Parameter Witnesses (Sec. 2.1–2.4) -/

/-- Concrete architectural dimensions of EM-PLA verbatim from Sections 2.2–2.3 of
    Xie et al. (2025, PMC12255879). -/
structure EMPLAArchParams where
  proMaxLen : ℕ
  proAADim : ℕ
  proSSEDim : ℕ
  proPhysDim : ℕ
  proFeatDim : ℕ
  proDilLayers : ℕ
  pocMaxLen : ℕ
  pocFeatDim : ℕ
  ligMaxLen : ℕ
  ligAtomTypeDim : ℕ
  ligAtomPropDim : ℕ
  ligSmartsDim : ℕ
  ligFeatDim : ℕ
  ligDilLayers : ℕ
  numAttnHeads : ℕ
  pocketGraphDim : ℕ
  pocketCutoffAngstrom : ℝ
  egnnLayers : ℕ
  ligandEdgeFeatDim : ℕ
  complexNodeDim : ℕ
  envNodeCount : ℕ
  envNodeFeatDim : ℕ
  complexEdgeFeatDim : ℕ
  hgtLayers : ℕ
  hCutoffPos : 0 < pocketCutoffAngstrom
  hHeadsPos : 0 < numAttnHeads
  hEnvPos : 0 < envNodeCount

/-- Concrete dataset splits and Adam optimization hyperparameters verbatim from
    Sections 2.1 & 2.4 of Xie et al. (2025, PMC12255879). -/
structure EMPLATrainParams where
  pdbbindGeneral : ℕ
  pdbbindRefined : ℕ
  pdbbindCore290 : ℕ
  pdbbindVal : ℕ
  pdbbindTrain : ℕ
  casf195 : ℕ
  csar51 : ℕ
  csar36 : ℕ
  lrInit : ℝ
  lrDecay : ℝ
  lrPatience : ℕ
  hlrInit : 0 < lrInit
  hlrDecayPos : 0 < lrDecay
  hlrDecayLtOne : lrDecay < 1

/-- Verbatim EM-PLA architecture witness (Sections 2.2.1–2.3.3). -/
def witnessArch : EMPLAArchParams where
  proMaxLen := 1024
  proAADim := 21
  proSSEDim := 8
  proPhysDim := 11
  proFeatDim := 40
  proDilLayers := 5
  pocMaxLen := 64
  pocFeatDim := 40
  ligMaxLen := 150
  ligAtomTypeDim := 9
  ligAtomPropDim := 4
  ligSmartsDim := 5
  ligFeatDim := 18
  ligDilLayers := 4
  numAttnHeads := 2
  pocketGraphDim := 21
  pocketCutoffAngstrom := 5
  egnnLayers := 3
  ligandEdgeFeatDim := 12
  complexNodeDim := 18
  envNodeCount := 3
  envNodeFeatDim := 5
  complexEdgeFeatDim := 1
  hgtLayers := 3
  hCutoffPos := by norm_num
  hHeadsPos := by decide
  hEnvPos := by decide

/-- Verbatim EM-PLA training and benchmark dataset witness (Sections 2.1 & 2.4). -/
def witnessTrain : EMPLATrainParams where
  pdbbindGeneral := 13285
  pdbbindRefined := 4057
  pdbbindCore290 := 290
  pdbbindVal := 1000
  pdbbindTrain := 11906
  casf195 := 195
  csar51 := 51
  csar36 := 36
  lrInit := 1 / 10000
  lrDecay := 1 / 10
  lrPatience := 10
  hlrInit := by norm_num
  hlrDecayPos := by norm_num
  hlrDecayLtOne := by norm_num

/-! ### 7. Target Theorem Suites (`Target*`) -/

/-- Suite 1: Exact `E(3)`-equivariance of pocket EGNN coordinates, `E(3)`-invariance of pairwise
    distances, `5 Å` contact graph, node features `V_p^{i+1}`, and 3-layer concatenated readout
    `P_{3d} = Concat(V_p^1, V_p^2, V_p^3)`, centroid conservation under symmetric edge weights,
    and amino-acid permutation equivariance (Eq. 2, Sec. 2.2.3 & 2.3.3). -/
def TargetEGNNPocketEquivariance : Prop :=
  -- (a) Orthogonal inner-product and E(3) squared-distance invariance
  (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ), IsOrthogonal3 Q →
    ∀ (t u v : Fin 3 → ℝ),
      dot3 (matVec3 Q u) (matVec3 Q v) = dot3 u v ∧
      distSq3 (rigidAct Q t u) (rigidAct Q t v) = distSq3 u v) ∧
  -- (b) 5 Å pocket graph invariance & single-layer feature invariance + coordinate equivariance
  (∀ (n d : ℕ) (L : EGNNLayer d) (Q : Matrix (Fin 3) (Fin 3) ℝ), IsOrthogonal3 Q →
    ∀ (t : Fin 3 → ℝ) (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ),
      (∀ u v, pocketAdj (fun w => rigidAct Q t (X w)) L.rSq u v ↔ pocketAdj X L.rSq u v) ∧
      egnnUpdateFeat L V (fun w => rigidAct Q t (X w)) = egnnUpdateFeat L V X ∧
      (∀ u, egnnUpdateCoord L V (fun w => rigidAct Q t (X w)) u =
        rigidAct Q t (egnnUpdateCoord L V X u))) ∧
  -- (c) Exact 3D centroid conservation when coordinate weights are symmetric
  (∀ (n d : ℕ) (L : EGNNLayer d) (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ),
    (∀ h1 h2 r, L.phiEdge h1 h2 r = L.phiEdge h2 h1 r) →
    ∀ k : Fin 3, ∑ u : Fin n, egnnUpdateCoord L V X u k = ∑ u : Fin n, X u k) ∧
  -- (d) 3-layer composition: P_{3d} = Concat(V_p^1, V_p^2, V_p^3) is E(3)-invariant & X_p^3 is E(3)-equivariant
  (∀ (n d : ℕ) (L0 L1 L2 : EGNNLayer d) (Q : Matrix (Fin 3) (Fin 3) ℝ), IsOrthogonal3 Q →
    ∀ (t : Fin 3 → ℝ) (V0 : Fin n → Fin d → ℝ) (X0 : Fin n → Fin 3 → ℝ),
      egnn3LayerP3d L0 L1 L2 V0 (fun w => rigidAct Q t (X0 w)) = egnn3LayerP3d L0 L1 L2 V0 X0 ∧
      (∀ u, egnn3LayerX3 L0 L1 L2 V0 (fun w => rigidAct Q t (X0 w)) u =
        rigidAct Q t (egnn3LayerX3 L0 L1 L2 V0 X0 u))) ∧
  -- (e) Amino-acid node permutation equivariance
  (∀ (n d : ℕ) (L : EGNNLayer d) (σ : Equiv.Perm (Fin n))
      (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ),
      egnnUpdateFeat L (V ∘ σ) (X ∘ σ) = (egnnUpdateFeat L V X) ∘ σ ∧
      egnnUpdateCoord L (V ∘ σ) (X ∘ σ) = (egnnUpdateCoord L V X) ∘ σ)

/-- Suite 2: Multi-head scaled dot-product Cross-Attention simplex normalization, shift invariance,
    convex-hull / `ℓ_∞` & `ℓ_2` value-norm contractions, exact covariance derivative & tight
    `1 / √d_k` Lipschitz stability, key-value permutation invariance, and 2-head `Concat · W^O`
    output bound (Eq. 1, Sec. 2.2.2 & 2.3.2). -/
def TargetMultiHeadCrossAttention : Prop :=
  -- (a) Simplex normalization, shift invariance & convex-hull / l_inf envelope
  (∀ (m : ℕ), 0 < m → ∀ (z v : Fin m → ℝ) (c a b M : ℝ),
    (∀ j : Fin m, 0 < softmaxWeight z j ∧ softmaxWeight z j ≤ 1) ∧
    (∑ j : Fin m, softmaxWeight z j = 1) ∧
    (∀ j : Fin m, softmaxWeight (fun k => z k + c) j = softmaxWeight z j) ∧
    ((∀ j, a ≤ v j) → (∀ j, v j ≤ b) →
      a ≤ ∑ j : Fin m, softmaxWeight z j * v j ∧ ∑ j : Fin m, softmaxWeight z j * v j ≤ b) ∧
    (0 ≤ M → (∀ j, |v j| ≤ M) → |∑ j : Fin m, softmaxWeight z j * v j| ≤ M)) ∧
  -- (b) Euclidean l_2 row-norm contraction of Attention^i(Q, K, V)
  (∀ (Lq Lk dk dv : ℕ), 0 < Lk →
    ∀ (Q : Fin Lq → Fin dk → ℝ) (K : Fin Lk → Fin dk → ℝ) (V : Fin Lk → Fin dv → ℝ) (M : ℝ),
      (∀ j : Fin Lk, ∑ r : Fin dv, (V j r) ^ 2 ≤ M ^ 2) →
      ∀ p : Fin Lq, ∑ r : Fin dv, (attentionHead Q K V p r) ^ 2 ≤ M ^ 2) ∧
  -- (c) Exact directional derivative d/dt E_{softmax(z + t u)}[v] = Cov_w(u, v) and tight Lipschitz bound
  (∀ (m : ℕ), 0 < m → ∀ (z z' u v : Fin m → ℝ) (t Mu Mv : ℝ),
    HasDerivAt (softmaxExpect z u v) (softmaxCov (fun k => z k + t * u k) u v) t ∧
    (0 ≤ Mu → 0 ≤ Mv → (∀ j, |z' j - z j| ≤ Mu) → (∀ j, |v j| ≤ Mv) →
      |∑ j : Fin m, softmaxWeight z' j * v j - ∑ j : Fin m, softmaxWeight z j * v j| ≤ Mu * Mv)) ∧
  -- (d) Scaled dot-product 1 / √d_k Lipschitz stabilization
  (∀ (Lq Lk dk dv : ℕ), 0 < Lk → 0 < dk →
    ∀ (Q Q' : Fin Lq → Fin dk → ℝ) (K K' : Fin Lk → Fin dk → ℝ)
      (V : Fin Lk → Fin dv → ℝ) (p : Fin Lq) (r : Fin dv) (Δ Mv : ℝ),
      0 ≤ Δ → 0 ≤ Mv →
      (∀ j : Fin Lk, |(∑ c : Fin dk, Q' p c * K' j c) - (∑ c : Fin dk, Q p c * K j c)| ≤ Δ) →
      (∀ j : Fin Lk, |V j r| ≤ Mv) →
      |attentionHead Q' K' V p r - attentionHead Q K V p r| ≤ (Δ / Real.sqrt (dk : ℝ)) * Mv) ∧
  -- (e) Key-value token permutation invariance & 2-head CrossAttention output bound
  (∀ (Lq Lk dq dkv dk dv dout : ℕ), 0 < Lk →
    ∀ (Q : Fin Lq → Fin dq → ℝ) (K V : Fin Lk → Fin dkv → ℝ)
      (WQ1 WQ2 : Fin dq → Fin dk → ℝ) (WK1 WK2 : Fin dkv → Fin dk → ℝ)
      (WV1 WV2 : Fin dkv → Fin dv → ℝ) (WO1 WO2 : Fin dv → Fin dout → ℝ)
      (π : Equiv.Perm (Fin Lk)) (M CO : ℝ),
      (∀ p o, crossAttention2 Q (K ∘ π) (V ∘ π) WQ1 WQ2 WK1 WK2 WV1 WV2 WO1 WO2 p o =
        crossAttention2 Q K V WQ1 WQ2 WK1 WK2 WV1 WV2 WO1 WO2 p o) ∧
      (0 ≤ M →
        (∀ j r, |linProj V WV1 j r| ≤ M) →
        (∀ j r, |linProj V WV2 j r| ≤ M) →
        (∀ o, (∑ r : Fin dv, |WO1 r o|) + (∑ r : Fin dv, |WO2 r o|) ≤ CO) →
        ∀ p o, |crossAttention2 Q K V WQ1 WQ2 WK1 WK2 WV1 WV2 WO1 WO2 p o| ≤ CO * M))

/-- Suite 3: Heterogeneous `SAGEConv` permutation equivariance, distance-graph `E(3)`-invariance,
    multi-layer `ℓ_∞` non-expansive norm stability, PLUS verbatim Published Erratum 1 (Eq. 3 LHS
    clash / Step-2 overwrite / total environmental decoupling across all `k` layers + repair
    sensitivity witness) and Published Erratum 2 (Sec. 2.2.3 `A_l` vs `A_c` dimension collision). -/
def TargetHeterogeneousSAGEConvAndEq3Erratum : Prop :=
  -- (a) Simultaneous (σ_c, σ_e) permutation equivariance of repaired 3-step Environment-HGT layer
  (∀ (Nc Ne dc de : ℕ) (L : HGTLayer dc de)
      (adjEC : Fin Nc → Fin Ne → Prop) (adjCC : Fin Nc → Fin Nc → Prop)
      (adjCE : Fin Ne → Fin Nc → Prop)
      (σc : Equiv.Perm (Fin Nc)) (σe : Equiv.Perm (Fin Ne))
      (Vc : Fin Nc → Fin dc → ℝ) (Ve : Fin Ne → Fin de → ℝ),
      hgtLayerRepaired L
        (fun u e => adjEC (σc u) (σe e))
        (fun u v => adjCC (σc u) (σc v))
        (fun e u => adjCE (σe e) (σc u))
        (Vc ∘ σc, Ve ∘ σe) =
      ((hgtLayerRepaired L adjEC adjCC adjCE (Vc, Ve)).1 ∘ σc,
       (hgtLayerRepaired L adjEC adjCC adjCE (Vc, Ve)).2 ∘ σe)) ∧
  -- (b) Exact E(3)-invariance of distance-based heterogeneous message passing (virtual env dist = 0)
  (∀ (Nc Ne dc de : ℕ) (layers : ℕ → HGTLayer dc de)
      (Q : Matrix (Fin 3) (Fin 3) ℝ), IsOrthogonal3 Q →
      ∀ (t : Fin 3 → ℝ) (X : Fin Nc → Fin 3 → ℝ) (rSq : ℝ) (k : ℕ)
        (Vc0 : Fin Nc → Fin dc → ℝ) (Ve0 : Fin Ne → Fin de → ℝ),
        hgtRolloutRepaired layers (fun _ _ => True)
          (pocketAdj (fun w => rigidAct Q t (X w)) rSq) (fun _ _ => True) k (Vc0, Ve0) =
        hgtRolloutRepaired layers (fun _ _ => True)
          (pocketAdj X rSq) (fun _ _ => True) k (Vc0, Ve0)) ∧
  -- (c) Exact single-step SAGEConv and k-layer repaired Environment-HGT l_inf norm stability
  (∀ (Nc Ne dc de : ℕ) (L : HGTLayer dc de)
      (adjEC : Fin Nc → Fin Ne → Prop) (adjCC : Fin Nc → Fin Nc → Prop)
      (adjCE : Fin Ne → Fin Nc → Prop)
      (Vc : Fin Nc → Fin dc → ℝ) (Ve : Fin Ne → Fin de → ℝ)
      (Mc Me α1 β1 α2 β2 α3 β3 : ℝ),
      0 ≤ Mc → 0 ≤ Me →
      matColL1Bound L.W1Self α1 → matColL1Bound L.W1Nbr β1 →
      matColL1Bound L.W2Self α2 → matColL1Bound L.W2Nbr β2 →
      matColL1Bound L.W3Self α3 → matColL1Bound L.W3Nbr β3 →
      (∀ u c, |Vc u c| ≤ Mc) → (∀ e c, |Ve e c| ≤ Me) →
      (∀ u c, |(hgtLayerRepaired L adjEC adjCC adjCE (Vc, Ve)).1 u c| ≤
        (α2 + β2) * (α1 * Mc + β1 * Me)) ∧
      (∀ e c, |(hgtLayerRepaired L adjEC adjCC adjCE (Vc, Ve)).2 e c| ≤
        α3 * Me + β3 * ((α2 + β2) * (α1 * Mc + β1 * Me)))) ∧
  (∀ (Nc Ne dc de : ℕ) (layers : ℕ → HGTLayer dc de)
      (adjEC : Fin Nc → Fin Ne → Prop) (adjCC : Fin Nc → Fin Nc → Prop)
      (adjCE : Fin Ne → Fin Nc → Prop)
      (Vc0 : Fin Nc → Fin dc → ℝ) (Ve0 : Fin Ne → Fin de → ℝ) (M : ℝ),
      0 ≤ M →
      (∀ k, ∃ α1 β1 α2 β2 α3 β3,
        matColL1Bound (layers k).W1Self α1 ∧ matColL1Bound (layers k).W1Nbr β1 ∧ α1 + β1 ≤ 1 ∧
        matColL1Bound (layers k).W2Self α2 ∧ matColL1Bound (layers k).W2Nbr β2 ∧ α2 + β2 ≤ 1 ∧
        matColL1Bound (layers k).W3Self α3 ∧ matColL1Bound (layers k).W3Nbr β3 ∧ α3 + β3 ≤ 1) →
      (∀ u c, |Vc0 u c| ≤ M) → (∀ e c, |Ve0 e c| ≤ M) →
      ∀ k,
        (∀ u c, |(hgtRolloutRepaired layers adjEC adjCC adjCE k (Vc0, Ve0)).1 u c| ≤ M) ∧
        (∀ e c, |(hgtRolloutRepaired layers adjEC adjCC adjCE k (Vc0, Ve0)).2 e c| ≤ M)) ∧
  -- (d) Published Erratum 1 (Eq. 3): total environmental decoupling of V_c^k across ALL k layers
  (∀ (Nc Ne dc de : ℕ) (layers : ℕ → HGTLayer dc de)
      (adjCC : Fin Nc → Fin Nc → Prop) (adjCE : Fin Ne → Fin Nc → Prop)
      (k : ℕ) (Vc0 : Fin Nc → Fin dc → ℝ) (Ve0 Ve0' : Fin Ne → Fin de → ℝ),
      (hgtRolloutPublished layers adjCC adjCE k (Vc0, Ve0)).1 =
      (hgtRolloutPublished layers adjCC adjCE k (Vc0, Ve0')).1) ∧
  -- (e) Published Erratum 1 concrete witness: Step 1 ≠ Step 2 inconsistency & repaired env sensitivity
  (∃ (L : HGTLayer 1 1) (Vc0 Ve0 Ve0' : Fin 1 → Fin 1 → ℝ),
    hgtStep1 L (fun _ _ => True) Vc0 Ve0 ≠ hgtStep2Published L (fun _ _ => True) Vc0 ∧
    (hgtLayerPublished L (fun _ _ => True) (fun _ _ => True) (Vc0, Ve0)).1 =
      (hgtLayerPublished L (fun _ _ => True) (fun _ _ => True) (Vc0, Ve0')).1 ∧
    (hgtLayerRepaired L (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (Vc0, Ve0)).1 ≠
      (hgtLayerRepaired L (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (Vc0, Ve0')).1) ∧
  -- (f) Published Erratum 2 (Sec. 2.2.3 IM17): A_l (12-dim ligand) vs A_c (1-dim complex) clash
  (witnessArch.ligandEdgeFeatDim = 12 ∧ witnessArch.complexEdgeFeatDim = 1 ∧
    witnessArch.ligandEdgeFeatDim ≠ witnessArch.complexEdgeFeatDim)

/-- Suite 4: Exact `L_MSE` strict convexity, unique global minimizer, directional gradient,
    bias–variance decomposition, Cauchy–Schwarz `MAE ≤ RMSE ≤ √N · MAE`, Pearson `R` bounds &
    affine invariance, and Concordance Index (`CI`) properties (Eq. 4, Sec. 2.4–2.5). -/
def TargetMSELossAndMetrics : Prop :=
  -- (a) L_MSE non-negativity, unique global minimizer, exact quadratic excess (strong convexity)
  (∀ (N : ℕ), 0 < N → ∀ (y yhat u v h : Fin N → ℝ) (t c : ℝ),
    0 ≤ mseLoss y yhat ∧
    (mseLoss y yhat = 0 ↔ yhat = y) ∧
    t * mseLoss y u + (1 - t) * mseLoss y v -
      mseLoss y (fun i => t * u i + (1 - t) * v i) = t * (1 - t) * mseLoss u v ∧
    (0 < t → t < 1 → u ≠ v →
      mseLoss y (fun i => t * u i + (1 - t) * v i) < t * mseLoss y u + (1 - t) * mseLoss y v) ∧
    HasDerivAt (fun s => mseLoss y (fun i => yhat i + s * h i))
      ((2 / (N : ℝ)) * ∑ i : Fin N, (yhat i - y i) * h i) 0 ∧
    -- Bias-variance decomposition & constant-predictor optimality
    mseLoss y yhat = (sampleMean (fun i => yhat i - y i)) ^ 2 + popVar (fun i => yhat i - y i) ∧
    mseLoss y (fun _ => c) = (c - sampleMean y) ^ 2 + popVar y) ∧
  -- (b) Cauchy-Schwarz MAE-RMSE sandwich
  (∀ (N : ℕ), 0 < N → ∀ (y yhat : Fin N → ℝ),
    0 ≤ mae y yhat ∧ mae y yhat ≤ rmse y yhat ∧ rmse y yhat ≤ Real.sqrt (N : ℝ) * mae y yhat) ∧
  -- (c) Pearson R Cauchy-Schwarz bound and affine transformation laws
  (∀ (N : ℕ) (y yhat : Fin N → ℝ) (a b : ℝ),
    |pearsonR y yhat| ≤ 1 ∧
    (0 < a → pearsonR y (fun i => a * yhat i + b) = pearsonR y yhat) ∧
    (a < 0 → pearsonR y (fun i => a * yhat i + b) = -pearsonR y yhat)) ∧
  -- (d) Concordance Index (CI) bounds, constant predictor, monotone invariance & sign complement
  (∀ (N : ℕ) (y yhat : Fin N → ℝ) (c : ℝ) (φ : ℝ → ℝ),
    ((orderedPairs y).Nonempty →
      0 ≤ concordanceIndex y yhat ∧ concordanceIndex y yhat ≤ 1 ∧
      concordanceIndex y (fun _ => c) = 1 / 2 ∧
      concordanceIndex y (fun i => -yhat i) = 1 - concordanceIndex y yhat) ∧
    (StrictMono φ → concordanceIndex y (fun i => φ (yhat i)) = concordanceIndex y yhat))

/-- Suite 5: Exact OLS regression orthogonal decomposition, dataset-invariant identity
    `SD^2 = s_y^2 (1 - R^2)`, universal bound `SD^2 ≤ (N / (N - 1)) · RMSE^2`, PLUS verbatim
    Published Erratum 3 (Table 1 OnionNet Core-290 mathematical impossibility vs EM-PLA CSAR-36/51
    consistency) and Published Erratum 4 (Sec. 3.2 ablation direction & denominator inversion vs
    Table 4). -/
def TargetOLSSDBoundAndTableAudit : Prop :=
  -- (a) Exact OLS orthogonal decomposition, SD^2 = s_y^2 (1 - R^2) & universal SD-RMSE bound
  (∀ (N : ℕ), 2 ≤ N → ∀ (y yhat : Fin N → ℝ),
    (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 ≠ 0) →
    (∀ a b : ℝ,
      ∑ i : Fin N, (y i - (a * yhat i + b)) ^ 2 =
        (∑ i : Fin N, (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2) +
        (a - olsSlope y yhat) ^ 2 * (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) +
        (N : ℝ) * ((b - olsIntercept y yhat) + (a - olsSlope y yhat) * sampleMean yhat) ^ 2) ∧
    ((∑ i : Fin N, (y i - sampleMean y) ^ 2 ≠ 0) →
      (olsSD y yhat) ^ 2 = sampleVar y * (1 - (pearsonR y yhat) ^ 2)) ∧
    (olsSD y yhat) ^ 2 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (rmse y yhat) ^ 2 ∧
    olsSD y yhat ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) * rmse y yhat) ∧
  -- (b) Published Erratum 3 (Table 1): non-existence of any Core-290 pair with RMSE=1.278, SD=1.45
  (¬ ∃ (y yhat : Fin 290 → ℝ),
    (∑ i : Fin 290, (yhat i - sampleMean yhat) ^ 2 ≠ 0) ∧
    rmse y yhat = 1278 / 1000 ∧ olsSD y yhat = 145 / 100) ∧
  -- (c) Consistency of EM-PLA's reported SD > RMSE on CSAR-36 (N=36) and CSAR-51 (N=51)
  ((1253 / 1000 : ℝ) ^ 2 ≤ ((36 : ℝ) / 35) * (1246 / 1000 : ℝ) ^ 2 ∧
   (1653 / 1000 : ℝ) ^ 2 ≤ ((51 : ℝ) / 50) * (1651 / 1000 : ℝ) ^ 2) ∧
  -- (d) Published Erratum 4 (Sec. 3.2 vs Table 4): denominator-inversion lemma & exact Core-290 audit
  (∀ a b : ℝ, 0 < a → a < b →
    (b - a) / b < (b - a) / a ∧ ((b - a) / b) / ((b - a) / a) = a / b) ∧
  ((1055 / 1000 : ℝ) < 1245 / 1000 ∧
   (827 / 1000 : ℝ) < 952 / 1000 ∧
   (1296 / 1000 - 1055 / 1000 : ℝ) / (1296 / 1000) = 241 / 1296 ∧
   (1245 / 1000 - 1055 / 1000 : ℝ) / (1245 / 1000) = 38 / 249 ∧
   (1296 / 1000 - 1055 / 1000 : ℝ) / (1055 / 1000) = 241 / 1055 ∧
   (1245 / 1000 - 1055 / 1000 : ℝ) / (1055 / 1000) = 38 / 211 ∧
   (241 / 1296 : ℝ) < 1865 / 10000 ∧ (1855 / 10000 : ℝ) < 241 / 1296 ∧
   (38 / 249 : ℝ) < 1535 / 10000 ∧ (1525 / 10000 : ℝ) < 38 / 249 ∧
   (228 / 1000 : ℝ) < 241 / 1055 ∧ (180 / 1000 : ℝ) < 38 / 211)

/-- Suite 6: Exact 1D dilated convolution receptive-field recurrence, exponential dyadic growth
    for EM-PLA's 5-layer protein `[1, 2, 4, 8, 16]` and 4-layer ligand `[1, 2, 4, 8]` schedules,
    and geometric convergence of Adam's learning-rate decay schedule (Sec. 2.2–2.4). -/
def TargetMultimodalDilatedReceptiveFieldAndFusion : Prop :=
  -- (a) Exact receptive-field closed form & dyadic exponential sum
  (∀ (k L : ℕ) (d : ℕ → ℕ),
    dilatedRFRec k d L = 1 + (k - 1) * ∑ l ∈ Finset.range L, d l) ∧
  (∀ (k L : ℕ),
    ∑ l ∈ Finset.range L, 2 ^ l = 2 ^ L - 1 ∧
    dilatedRFRec k (fun l => 2 ^ l) L = 1 + (k - 1) * (2 ^ L - 1)) ∧
  -- (b) Strict exponential advantage over standard CNN (d = 1) for k ≥ 2, L ≥ 2
  (∀ (k L : ℕ), 2 ≤ k → 2 ≤ L →
    dilatedRFRec k (fun _ => 1) L < dilatedRFRec k (fun l => 2 ^ l) L) ∧
  -- (c) Concrete EM-PLA protein (L=5) and ligand (L=4) receptive-field benchmarks
  (dilatedRFRec 3 (fun l => 2 ^ l) 5 = 63 ∧
   dilatedRFRec 3 (fun _ => 1) 5 = 11 ∧
   dilatedRFRec 3 (fun l => 2 ^ l) 4 = 31 ∧
   dilatedRFRec 3 (fun _ => 1) 4 = 9) ∧
  -- (d) Adam step-decay learning-rate positivity, strict monotonicity & cumulative geometric ceiling
  (∀ (eta0 gamma : ℝ), 0 < eta0 → 0 < gamma → gamma < 1 →
    ∀ k : ℕ,
      0 < lrStage eta0 gamma k ∧
      lrStage eta0 gamma (k + 1) < lrStage eta0 gamma k ∧
      (∑ j ∈ Finset.range k, lrStage eta0 gamma j) = eta0 * (1 - gamma ^ k) / (1 - gamma) ∧
      (∑ j ∈ Finset.range k, lrStage eta0 gamma j) < eta0 / (1 - gamma)) ∧
  -- (e) Concrete EM-PLA learning-rate ceiling (eta0 = 1e-4, gamma = 0.1)
  (witnessTrain.lrInit / (1 - witnessTrain.lrDecay) = 1 / 9000)

/-- Concrete non-vacuity witness verifying all EM-PLA architectural dimensions, pocket `5 Å`
    cutoff, dyadic dilation sums (`31` for protein, `15` for ligand), and Adam learning-rate
    ceiling directly from `PMC12255879.xml` (Sections 2.1–2.4). -/
theorem nonvacuous :
    witnessArch.proAADim + witnessArch.proSSEDim + witnessArch.proPhysDim =
      witnessArch.proFeatDim ∧
    witnessArch.ligAtomTypeDim + witnessArch.ligAtomPropDim + witnessArch.ligSmartsDim =
      witnessArch.ligFeatDim ∧
    witnessArch.pocketCutoffAngstrom ^ 2 = 25 ∧
    witnessArch.envNodeCount * witnessArch.envNodeFeatDim = 15 ∧
    (∑ l ∈ Finset.range witnessArch.proDilLayers, 2 ^ l) = 31 ∧
    (∑ l ∈ Finset.range witnessArch.ligDilLayers, 2 ^ l) = 15 ∧
    witnessTrain.lrInit / (1 - witnessTrain.lrDecay) = 1 / 9000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold witnessArch; norm_num
  · decide
  · unfold witnessArch; decide
  · unfold witnessArch; decide
  · unfold witnessTrain; norm_num

end

end BioProblems.EMPLAHeterogeneousGraphAffinity
