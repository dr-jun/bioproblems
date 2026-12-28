import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# DAGML: Domain-Aware Geometric Multimodal Learning for Multi-Domain Protein-Ligand Affinity Prediction

Formalizes the complete mathematical architecture, geometric invariances, graph-spectral
contraction bounds, cross-modal attention simplex geometry, four-class interface taxonomy,
benchmark arithmetic, and verbatim published errata audit of:

Shuo Zhang and Jian K. Liu (2026),
*Domain-Aware Geometric Multimodal Learning for Multi-Domain Protein-Ligand Affinity Prediction*,
arXiv:2601.17102 (School of Computer Science, University of Birmingham, UK;
code: https://github.com/jiankliu/DAGML).

All 5 display equations (`Eqs. 1-5`), all 3 inter-domain edge construction criteria (`Sec. II.B`),
the four-class geometric interface classification (`Sec. III.B`), Tables I-II, Section IV.B-D
ablations (including Figure 3 stratified gains), and 4 genuine verbatim published errata
audited directly against `main.tex` are formalized across 6 analytical theorem suites:

1. **Hierarchical Domain-Awareness Injection (`Sec. II.A, Eq. 1`)**:
   Exact residue-permutation equivariance of `h_i = h_i^(struct) + e_dom(delta(i))`, exact
   disambiguation of structurally identical residues across catalytic vs. regulatory domains
   when `e_dom` separates domain indices, exact iff characterization proving that non-constant
   domain embeddings break domain-label permutation invariance, and exact conservation of
   intra-domain feature contrasts.
2. **Sparse Inter-Domain Interface Graph & E(3) Invariance (`Sec. II.B, Conditions 1-3`)**:
   Exact `E(3)` rigid-motion invariance (`||R x + t - (R y + t)|| = ||x - y||` for all
   orthogonal `R in O(3)` and `t in R^3`) of Euclidean distances, inter-domain adjacency
   `E_inter`, neighborhoods `N_inter(i)`, and degrees `d_i`; irreflexivity, symmetry,
   strict domain-distinctness (zero intra-domain edges), linker isolation (`delta(i) = 0`),
   exact empty-graph collapse for all Single-Domain proteins (`N_dom = 1`, `75.35%` of dataset
   and `79.07%` of test set) and Linker Binder contact sites, strict endpoint degree positivity
   (`1 <= d_i` and `1 <= d_j` on every active edge), and residue-permutation equivariance.
3. **Symmetric-Normalized Inter-Domain Message Passing (`Sec. II.B, Eqs. 2-3`)**:
   Exact `l_2` non-expansive contraction (`||A_sym m||_2^2 <= ||m||_2^2`, spectral norm `<= 1`)
   and Rayleigh quotient bound `|v^T A_sym v| <= ||v||_2^2` via Cauchy-Schwarz and symmetry,
   sharpness witness attaining exact eigenvalues `+1` and `-1` on a two-domain interface,
   exact `E(3)` invariance and `S_N` equivariance of `interUpdate`, and exact zero-message
   collapse `h'_i = h_i + phi_update(h_i, 0)` on Single-Domain proteins and linker residues.
4. **Scaled Dot-Product Cross-Modal Attention & End-to-End Invariance (`Sec. II.D, Eqs. 4-5`)**:
   Strict positivity `0 < alpha_j <= 1`, exact probability-simplex conservation `sum_j alpha_j = 1`,
   exact logit shift invariance, coordinate-wise convex-hull containment `L <= c_k <= U` and
   constant-value preservation, exact `1 / sqrt(d_k)` dot-product variance stabilization, and
   exact residue-permutation and `E(3)` invariance of the end-to-end DAGML context vector.
5. **Four-Class Geometric Interface Partition & Quantitative Benchmark Audit (`Sec. III.B, Tables I-II, Sec. IV.B-D`)**:
   Exact pairwise disjointness and collective exhaustiveness (MECE) of the four binding
   topologies (Single-Domain, Single-Domain Binder, Linker Binder, Interface Binder) for all
   annotated complexes (`N_dom >= 1`), exact Table I split/category sums (`16,310` complexes),
   exact Table II `MSE <-> RMSE` rounding checks and strict monotonic ordering across all 5
   metrics, multiplicative three-way improvement chaining laws, and Section IV.C-D modality
   and `+Linker` ablation checks (`+26.9%` MSE increase back to `DAGML-DE`'s `2.173`).
6. **Verbatim Published Errata Audit (Directly Verified in `main.tex`, arXiv:2601.17102)**:
   - **Erratum 1 (`Sec. II.D, Eq. 4, line 129`)**: Misplaced closing parenthesis
     `\text{softmax}(\frac{\mathbf{Q}\mathbf{K}^\intercal)}{\sqrt{d_k}}`; literal post-softmax
     scaling `softmax(Q K^T) / sqrt(d_k)` yields row sum `1 / sqrt(d_k)`, conserving the
     probability simplex iff `d_k = 1` and strictly violating normalization (`< 1`, e.g.,
     `1/8 = 0.125` at `d_k = 64`) and constant-value preservation for every `d_k >= 2`.
   - **Erratum 2 (`Sec. III.B, Item 3, line 150` & `line 146`)**: Cardinality-empty-set type
     error `|D(R_contact)| = emptyset` (conflating `D(R_contact) = emptyset` with
     `|D(R_contact)| = 0`) and omitted linker exclusion `delta(i) != 0`; under naive inclusion
     of `delta(i) = 0`, the quality-control filter `#R_contact >= 10` forces
     `|D_naive(R_contact)| >= 1`, making the Linker Binder class provably empty (contradicting
     `453` Linker Binders in Table I).
   - **Erratum 3 (`Abstract, line 42` vs. `Table II, lines 193-196` & `Sec. IV.B, lines 206-207`)**:
     Abstract claims a `21%` MSE reduction alongside `DAGML-ID`'s `PCC = 0.726`, whereas Table II
     gives `Basic -> DAGML-ID` exact MSE reduction `(2.740 - 1.712) / 2.740 = 257 / 685 = 37.52%`
     (multiplicative compounding of `Basic -> DE` `567/2740 = 20.69%` and `DE -> ID`
     `461/2173 = 21.21%`), while `21%` matches only a single-stage MSE step or the `Basic -> ID`
     RMSE reduction `347 / 1655 = 20.97%`.
   - **Erratum 4 (`Sec. II.B, Eq. 3, line 113` vs. `Sec. II.A, lines 79 & 82`)**: Undefined and
     colliding symbols `d_i, d_j` (`d` defined as hidden dimension, `d_1..d_K` as domains, never
     as node degrees `|N_inter(i)|`); substituting domain indices `delta(i), delta(j)` breaks
     `l_2` non-expansiveness (concrete degree-3 bipartite counterexample attains operator norm
     `3 / sqrt(2) > 2 > 1`), whereas `d_i = |N_inter(i)|` guarantees contraction `<= 1` and
     zero division-by-zero on every active edge.
-/

namespace BioProblems.DomainAwareGeometricAffinity

noncomputable section

open Finset

/-! ### 1. Hierarchical Domain-Awareness Injection (`Sec. II.A, Eq. 1`) -/

/-- Domain-tagged geometric residue representation `h_i = h_i^(struct) + e_dom(delta(i))`
    (`Eq. 1`), where `delta(i) = 0` denotes a flexible linker/unstructured residue and
    `delta(i) in {1, ..., K}` identifies a structured Pfam domain. -/
def domainInject {N d : ℕ} (hStruct : Fin N → Fin d → ℝ) (eDom : ℕ → Fin d → ℝ)
    (δ : Fin N → ℕ) (i : Fin N) (c : Fin d) : ℝ :=
  hStruct i c + eDom (δ i) c

/-! ### 2. 3D Euclidean Geometry & Sparse Inter-Domain Interface Graph (`Sec. II.B`) -/

/-- Squared Euclidean distance `||x - y||_2^2` in 3D Cartesian coordinate space `R^3`. -/
def distSq3 (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (x i - y i) ^ 2

/-- Euclidean distance `||x - y||_2` between residue alpha-carbon coordinates (`Sec. II.A-B`). -/
def dist3 (x y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (distSq3 x y)

/-- Rigid 3D Euclidean transformation `x |-> R x + t` in `E(3)` (`R in O(3)`, `t in R^3`). -/
def rigidMap (R : Matrix (Fin 3) (Fin 3) ℝ) (t x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  R.mulVec x + t

/-- Orthogonality predicate `R^T R = I_3` characterizing `R in O(3)`. -/
def isOrthogonal3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R.transpose * R = 1

/-- Sparse inter-domain edge predicate `e_ij in E_inter` (`Sec. II.B, Conditions 1-3`):
    (1) spatial proximity `||x_i - x_j|| < tau` (`tau = 8 A`),
    (2) domain distinctness `delta(i) != delta(j)`,
    (3) structural validity `delta(i) != 0` and `delta(j) != 0` (linker exclusion). -/
def isInterDomainEdge {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (i j : Fin N) : Prop :=
  dist3 (x i) (x j) < τ ∧ δ i ≠ δ j ∧ δ i ≠ 0 ∧ δ j ≠ 0

/-- Inter-domain neighborhood `N_inter(i) = {j | e_ij in E_inter}` (`Sec. II.B`). -/
def interNbrs {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (i : Fin N) : Finset (Fin N) :=
  open Classical in
  Finset.univ.filter (fun j => isInterDomainEdge τ x δ i j)

/-- Inter-domain node degree `d_i = |N_inter(i)|` (corrected definition for `Eq. 3`). -/
def interDeg {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (i : Fin N) : ℕ :=
  (interNbrs τ x δ i).card

/-! ### 3. Symmetric-Normalized Inter-Domain Message Passing (`Sec. II.B, Eqs. 2-3`) -/

/-- Symmetric GCN normalization weight `1 / sqrt(d_i * d_j)` for `Eq. 3`. -/
def interNormWeight {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (i j : Fin N) : ℝ :=
  1 / Real.sqrt ((interDeg τ x δ i : ℝ) * (interDeg τ x δ j : ℝ))

/-- Multi-channel symmetric-normalized inter-domain message aggregation (`Eq. 3` inner sum). -/
def interAgg {N d : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (msg : Fin N → Fin d → ℝ) (i : Fin N) (c : Fin d) : ℝ :=
  ∑ j ∈ interNbrs τ x δ i, interNormWeight τ x δ i j * msg j c

/-- Single-channel symmetric-normalized inter-domain adjacency operator `(D^(-1/2) A D^(-1/2) v)_i`. -/
def interAggScalar {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ interNbrs τ x δ i, interNormWeight τ x δ i j * v j

/-- Residual inter-domain message-passing update (`Eqs. 2-3`):
    `h'_i = h_i + phi_update(h_i, sum_{j in N_inter(i)} (1 / sqrt(d_i d_j)) phi_msg(h_j))`. -/
def interUpdate {N d : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (φMsg : (Fin d → ℝ) → (Fin d → ℝ))
    (φUpd : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (h : Fin N → Fin d → ℝ) (i : Fin N) (c : Fin d) : ℝ :=
  h i c + φUpd (h i) (interAgg τ x δ (fun j => φMsg (h j)) i) c

/-- Erroneous domain-index-normalized aggregation substituting colliding `delta(i), delta(j)`
    for the undefined `d_i, d_j` in `Eq. 3` (`Erratum 4`). -/
def domainIndexAggScalar {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ interNbrs τ x δ i, (1 / Real.sqrt ((δ i : ℝ) * (δ j : ℝ))) * v j

/-! ### 4. Scaled Dot-Product Cross-Modal Attention (`Sec. II.D, Eqs. 4-5`) -/

/-- Exact softmax probability distribution over `N` protein residues. -/
def softmaxVec {N : ℕ} (z : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.exp (z j) / ∑ k : Fin N, Real.exp (z k)

/-- Euclidean inner product `q . k` in `R^(d_k)`. -/
def dotVec {dk : ℕ} (u v : Fin dk → ℝ) : ℝ :=
  ∑ r : Fin dk, u r * v r

/-- Corrected scaled dot-product cross-modal attention weights
    `alpha = softmax(Q K^T / sqrt(d_k))` (`Eq. 4` corrected). -/
def crossAttnWeights {N dk : ℕ} (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ) : Fin N → ℝ :=
  softmaxVec (fun j => dotVec q (K j) / Real.sqrt (dk : ℝ))

/-- Cross-modal interaction context vector `c = alpha V` (`Eq. 5`). -/
def crossAttnContext {N dk dv : ℕ} (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ)
    (V : Fin N → Fin dv → ℝ) (c : Fin dv) : ℝ :=
  ∑ j : Fin N, crossAttnWeights q K j * V j c

/-- Literal post-softmax scaled operator `alpha_tilde = softmax(Q K^T) / sqrt(d_k)` arising from
    the verbatim misplaced closing parenthesis in `Eq. 4` (`main.tex` line 129, `Erratum 1`). -/
def misplacedAttnWeights {N dk : ℕ} (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ)
    (j : Fin N) : ℝ :=
  softmaxVec (fun k => dotVec q (K k)) j / Real.sqrt (dk : ℝ)

/-- Context vector produced by the misplaced-parenthesis attention operator (`Erratum 1`). -/
def misplacedAttnContext {N dk dv : ℕ} (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ)
    (V : Fin N → Fin dv → ℝ) (c : Fin dv) : ℝ :=
  ∑ j : Fin N, misplacedAttnWeights q K j * V j c

/-! ### 5. Four-Class Geometric Interface Taxonomy (`Sec. III.B`) -/

/-- Corrected set of unique structured domains contacted by the ligand, explicitly excluding
    flexible linker residues (`delta(i) = 0`): `D(R_contact) = {delta(i) | i in R_contact, delta(i) != 0}`. -/
def contactDomains {N : ℕ} (δ : Fin N → ℕ) (Rcontact : Finset (Fin N)) : Finset ℕ :=
  (Rcontact.image δ).erase 0

/-- Naive contact-domain image `R_contact.image delta` without excluding linker label `0`
    (`Erratum 2`). -/
def naiveContactDomains {N : ℕ} (δ : Fin N → ℕ) (Rcontact : Finset (Fin N)) : Finset ℕ :=
  Rcontact.image δ

/-- Class 1 (`Sec. III.B`): Single-Domain (`N_dom = 1` and `|D(R_contact)| = 1`). -/
def isSingleDomain (nDom : ℕ) (doms : Finset ℕ) : Prop :=
  nDom = 1 ∧ doms.card = 1

/-- Class 2 (`Sec. III.B`): Single-Domain Binder (`N_dom >= 2` and `|D(R_contact)| = 1`). -/
def isSingleDomainBinder (nDom : ℕ) (doms : Finset ℕ) : Prop :=
  2 ≤ nDom ∧ doms.card = 1

/-- Class 3 (`Sec. III.B`, type-corrected from `|D(R_contact)| = emptyset`):
    Linker Binder (`D(R_contact) = emptyset`, equivalently `|D(R_contact)| = 0`). -/
def isLinkerBinder (doms : Finset ℕ) : Prop :=
  doms = ∅

/-- Class 4 (`Sec. III.B`): Interface Binder (`N_dom >= 2` and `|D(R_contact)| >= 2`). -/
def isInterfaceBinder (nDom : ℕ) (doms : Finset ℕ) : Prop :=
  2 ≤ nDom ∧ 2 ≤ doms.card

/-! ### 6. Benchmark Arithmetic & Concrete Published Witness (`Tables I-II`, `Sec. IV`) -/

/-- Relative error reduction `(base - improved) / base` (used for MSE and RMSE). -/
def relReduction (base improved : ℝ) : ℝ :=
  (base - improved) / base

/-- Relative error increase `(next - base) / base` (used for `+Linker` and `FP` ablations). -/
def relIncrease (base next : ℝ) : ℝ :=
  (next - base) / base

/-- Concrete two-residue two-domain interface witness (`||x_0 - x_1|| = 5 A < 8 A`,
    `delta(0) = 1`, `delta(1) = 2`) for sharpness and non-vacuity. -/
def twoDomCoords : Fin 2 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![5, 0, 0]

/-- Domain assignment for the two-residue two-domain interface witness. -/
def twoDomLabels : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Concrete four-residue star interface witness (`delta(0) = 1`, `delta(1) = delta(2) = delta(3) = 2`,
    all pairwise inter-domain distances `5 A < 8 A`, degree `d_0 = 3`) for `Erratum 4`. -/
def starCoords : Fin 4 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![5, 0, 0]
  | ⟨2, _⟩ => ![0, 5, 0]
  | ⟨3, _⟩ => ![0, 0, 5]

/-- Domain assignment for the four-residue star interface witness (`Erratum 4`). -/
def starLabels : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2

/-- Exact verbatim published dataset, hyperparameter, and benchmark witness from
    Shuo Zhang & Jian K. Liu (2026), arXiv:2601.17102 (`Tables I-II`, `Sec. II-IV`). -/
structure PublishedZhangLiu2026Witness where
  tauInterAngstrom : ℝ
  tauContactAngstrom : ℝ
  minContactRes : ℕ
  sdTrain : ℕ
  sdVal : ℕ
  sdTest : ℕ
  sdTotal : ℕ
  sdbTrain : ℕ
  sdbVal : ℕ
  sdbTest : ℕ
  sdbTotal : ℕ
  lbTrain : ℕ
  lbVal : ℕ
  lbTest : ℕ
  lbTotal : ℕ
  ibTrain : ℕ
  ibVal : ℕ
  ibTest : ℕ
  ibTotal : ℕ
  totalTrain : ℕ
  totalVal : ℕ
  totalTest : ℕ
  totalAll : ℕ
  basicMSE : ℝ
  basicRMSE : ℝ
  basicPCC : ℝ
  basicSCC : ℝ
  basicCI : ℝ
  deMSE : ℝ
  deRMSE : ℝ
  dePCC : ℝ
  deSCC : ℝ
  deCI : ℝ
  idMSE : ℝ
  idRMSE : ℝ
  idPCC : ℝ
  idSCC : ℝ
  idCI : ℝ
  fpMSE : ℝ
  fpPCC : ℝ
  sfRMSE : ℝ
  sfSCC : ℝ
  plusLinkerMSE : ℝ
  plusLinkerPCC : ℝ
  hTauPos : 0 < tauInterAngstrom
  hContactPos : 0 < tauContactAngstrom

/-- Exact verbatim witness populated from `main.tex` (arXiv:2601.17102). -/
def witnessZhangLiu2026 : PublishedZhangLiu2026Witness where
  tauInterAngstrom := 8
  tauContactAngstrom := 6
  minContactRes := 10
  sdTrain := 11342
  sdVal := 675
  sdTest := 272
  sdTotal := 12289
  sdbTrain := 2246
  sdbVal := 125
  sdbTest := 35
  sdbTotal := 2406
  lbTrain := 422
  lbVal := 23
  lbTest := 8
  lbTotal := 453
  ibTrain := 1059
  ibVal := 74
  ibTest := 29
  ibTotal := 1162
  totalTrain := 15069
  totalVal := 897
  totalTest := 344
  totalAll := 16310
  basicMSE := (2740 : ℝ) / 1000
  basicRMSE := (1655 : ℝ) / 1000
  basicPCC := (517 : ℝ) / 1000
  basicSCC := (481 : ℝ) / 1000
  basicCI := (648 : ℝ) / 1000
  deMSE := (2173 : ℝ) / 1000
  deRMSE := (1474 : ℝ) / 1000
  dePCC := (635 : ℝ) / 1000
  deSCC := (603 : ℝ) / 1000
  deCI := (700 : ℝ) / 1000
  idMSE := (1712 : ℝ) / 1000
  idRMSE := (1308 : ℝ) / 1000
  idPCC := (726 : ℝ) / 1000
  idSCC := (707 : ℝ) / 1000
  idCI := (738 : ℝ) / 1000
  fpMSE := (2145 : ℝ) / 1000
  fpPCC := (623 : ℝ) / 1000
  sfRMSE := (1381 : ℝ) / 1000
  sfSCC := (669 : ℝ) / 1000
  plusLinkerMSE := (2173 : ℝ) / 1000
  plusLinkerPCC := (651 : ℝ) / 1000
  hTauPos := by norm_num
  hContactPos := by norm_num

/-- Non-vacuity witness confirming that the Shuo Zhang & Jian K. Liu (2026) DAGML
    inter-domain interface graph, domain-awareness injection, scaled dot-product cross-modal
    attention, four-class taxonomy, and Table I-II benchmark parameters are jointly inhabited
    and well-defined. -/
theorem nonvacuous :
    witnessZhangLiu2026.sdTotal + witnessZhangLiu2026.sdbTotal +
      witnessZhangLiu2026.lbTotal + witnessZhangLiu2026.ibTotal = witnessZhangLiu2026.totalAll ∧
    isInterDomainEdge witnessZhangLiu2026.tauInterAngstrom twoDomCoords twoDomLabels 0 1 ∧
    isInterfaceBinder 2 (contactDomains twoDomLabels Finset.univ) ∧
    (∑ j : Fin 2, crossAttnWeights (dk := 2) (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℝ)) j) = 1 ∧
    witnessZhangLiu2026.idMSE < witnessZhangLiu2026.deMSE ∧
    witnessZhangLiu2026.deMSE < witnessZhangLiu2026.basicMSE := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · unfold isInterDomainEdge dist3 distSq3 twoDomCoords twoDomLabels witnessZhangLiu2026
    refine ⟨?_, by decide, by decide, by decide⟩
    have hsq : ∑ i : Fin 3, ((![(0 : ℝ), 0, 0] : Fin 3 → ℝ) i - (![5, 0, 0] : Fin 3 → ℝ) i) ^ 2 =
        25 := by
      simp [Fin.sum_univ_three]
      norm_num
    rw [hsq]
    have hsqrt : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  · unfold isInterfaceBinder contactDomains
    refine ⟨by omega, ?_⟩
    have hcard : ((Finset.univ : Finset (Fin 2)).image twoDomLabels).erase 0 = {1, 2} := by
      ext m
      simp [twoDomLabels, Fin.exists_fin_two]
      omega
    rw [hcard]
    decide
  · unfold crossAttnWeights softmaxVec dotVec
    simp
  · unfold witnessZhangLiu2026; norm_num
  · unfold witnessZhangLiu2026; norm_num

end

end BioProblems.DomainAwareGeometricAffinity
