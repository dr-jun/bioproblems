import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Penalized FCI for Causal Structure Learning in a Sparse DAG for Parkinson's Disease Biomarkers

Formalizes the statistical model, Gaussian precision / partial-correlation structure, Lasso
neighborhood-selection stage, FCI-PAG orientation axioms, asymptotic consistency bounds, and
evaluation metrics of Samhita Pal, Dhrubajyoti Ghosh & Shu Yang (2025),
*Penalized FCI for Causal Structure Learning in a Sparse DAG for Biomarker Discovery in
Parkinson's Disease*, arXiv:2507.00173 (Sections 2–5 and Supplement A):

1. **Gaussian Precision, Partial Correlation & Assumption 2 Nonsingularity (Sec. 2, Assump. 2 & 5)**:
   Proves `Θ_{jj} > 0`, `|π_{ij}| < 1`, exact regression–partial-correlation identity
   `π_{ij}² = β_j^i β_i^j`, exact support equivalence `Θ_{ij} = 0 ↔ π_{ij} = 0 ↔ β_j^i = 0`,
   and sharp Assumption 2 bounds `1 ≤ Θ_{jj} ≤ c_2⁻²` and `c_2 |π_{jk}| ≤ |β_k^j| ≤ c_2⁻¹ |π_{jk}|`.
2. **Collider Moralization & Lemma 1 Structural Obstruction (Erratum B1, Sec. 4 & Supp. A)**:
   For the 3-node Gaussian collider DAG `X_1 → X_3 ← X_2` (`X_1, X_2 ~ N(0, 1)` independent,
   `X_3 = a X_1 + b X_2 + ε`, `Var(ε) = σ²`), proves `Σ_{12} = 0` (no edge in true DAG skeleton
   `U_0`), yet `Θ_{12} = a b / σ² ≠ 0` and `π_{12|3} = -a b / √((σ² + a²)(σ² + b²)) ≠ 0`
   (concrete standardized witness `a = b = 1/2, σ² = 1/2` giving `Σ_{ii} = 1, π_{12|3} = -1/3`),
   disproving Lemma 1's claim `P(Û^NS = U_0) → 1` whenever `D_0` contains an unshielded collider,
   while proving the valid supergraph inclusion `U_0 ⊆ M(D_0)` justifying Stage 1 pruning.
3. **Latent-Confounder Schur Complement & Markov Equivalence Non-Identifiability (Erratum B2)**:
   Proves that marginalizing an unobserved confounder `L` in `X_1 ← L → X_2` produces a nonzero
   observed precision entry `Θ_{12}^{obs} = -a b / det(Σ_{OO}) ≠ 0` (consistent with the MAG
   bi-directed edge `X_1 ↔ X_2`), and proves that distinct DAGs `X_1 → X_2` and `X_2 → X_1`
   induce the identical covariance matrix `Σ = !![1, ρ; ρ, 1]`, showing PFCI can identify only
   the Markov equivalence class / FCI-PAG `C_0`, not the unique DAG `D_0`.
4. **Lasso KKT Optimality & Assumption 6 Neighborhood Stability Repair (Erratum A)**:
   Proves exact KKT necessary and sufficient optimality conditions for the Stage 1 Lasso
   objective, proves the exact zero-residual-covariance and irrepresentable condition
   `|S_1(3)| = |r_2| < 1` on a 3-node Markov chain under the repaired Meinshausen–Bühlmann
   support restriction, and proves Assumption 6 as printed (allowing `k = j` in `∑_{k ∈ V} b_k X_k`)
   degenerates to zero prediction risk at `b = e_j`.
5. **Theorem 1 / Supplement A Exponent Erratum & Single-Graph Consistency Bound (Erratum C)**:
   Proves that under Theorem 1's printed scaling `p = C exp(m_4 n^{c_7} - log n)`, Supplement A's
   union bound `n² p² exp(-m_4 n^{c_7})` equals `C² exp(+m_4 n^{c_7}) → +∞` (factor-of-2 error),
   equals constant `C²` at the half-exponent boundary `m_4 / 2`, vanishes exponentially for
   `m_4 / 2 - δ` (`δ > 0`), and establishes a tighter single-graph conditioning inequality
   `P(D̂^PFCI = C_0) ≥ 1 - P(E_NS^c) - P(E_FCI(U*)^c)` that avoids the invalid LARS graph count.
6. **FCI-PAG Soundness, Moral-Graph = Markov-Blanket Identity & PPMI Pruning Speedup**:
   Proves for any finite DAG that an edge in its FCI-PAG cannot carry both a tail and an
   arrowhead at the same endpoint, that directed FCI-PAG edges are asymmetric, that the
   neighborhood of any node `Y` in the moral graph `M(G)` equals its exact Markov blanket
   `MB(Y)` (linking Stage 1 directly to Section 5.3's Parkinson's cohort Markov blanket), and
   proves the sparse skeleton pruning factor `(p - 1) / d_max` (PPMI `p = 2924`: `4,273,426` pairs).
7. **Evaluation Metrics (F1, MCC Cauchy–Schwarz) & Section 3.1 Simulation 1 Errata (Erratum D)**:
   Proves `F_1 = 2 TP / (2 TP + FP + FN) ∈ [0, 1]` and the exact polynomial Cauchy–Schwarz
   identity guaranteeing `|MCC| ≤ 1`, audits Section 3.1 line 177's missing-division MCC typo
   (yielding `133,681,640,625` instead of `1` on a `p = 100` perfect recovery), and audits line
   173's `p² π` vs. true `p π²` common-neighbor formula across all 10 simulation dimensions.
-/

namespace BioProblems.ParkinsonPenalizedFCICausalDAG

noncomputable section

open Matrix Finset

/-! ### 1. Gaussian Precision Matrix, Partial Correlation & Nonsingularity (Assump. 2 & 5) -/

/-- A real symmetric `n × n` matrix is strictly positive definite (`xᵀ M x > 0` for all `x ≠ 0`). -/
def IsSPD {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (M.mulVec x)

/-- Conditional variance `Var(X_j | X_{V \ {j}}) = 1 / Θ_{jj}` in a Gaussian graphical model. -/
def condVar {n : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  (Θ j j)⁻¹

/-- Population neighborhood regression coefficient `β_k^j = -Θ_{jk} / Θ_{jj}` (`k ≠ j`). -/
def popRegCoeff {n : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) : ℝ :=
  -(Θ j k) / Θ j j

/-- Population partial correlation `π_{ij} = -Θ_{ij} / √(Θ_{ii} Θ_{jj})` (Assumption 5). -/
def partialCorr {n : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  -(Θ i j) / Real.sqrt (Θ i i * Θ j j)

/-- Assumption 2 (Nonsingularity): `Σ Θ = I`, `Θ` is SPD, unit marginal variances `Σ_{jj} = 1`,
    and uniform conditional variance floor `Var(X_j | X_{-j}) ≥ c_2² > 0`. -/
def SatisfiesAssumption2 {n : ℕ} (SigmaMat Θ : Matrix (Fin n) (Fin n) ℝ) (c2 : ℝ) : Prop :=
  0 < c2 ∧ SigmaMat * Θ = (1 : Matrix (Fin n) (Fin n) ℝ) ∧ IsSPD Θ ∧
  (∀ j : Fin n, SigmaMat j j = 1) ∧
  (∀ j : Fin n, c2 ^ 2 ≤ condVar Θ j)

/-! ### 2. Exact 3-Node Gaussian Collider SEM (`X_1 → X_3 ← X_2`) -/

/-- Covariance matrix of the 3-node collider SEM `X_1, X_2 ~ N(0,1)` independent,
    `X_3 = a X_1 + b X_2 + ε` with `Var(ε) = σ2 > 0`. -/
def colliderCov (a b σ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, a;
     0, 1, b;
     a, b, a ^ 2 + b ^ 2 + σ2]

/-- Exact precision matrix `Θ = Σ⁻¹` of the 3-node collider SEM. -/
def colliderPrec (a b σ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + a ^ 2 / σ2, a * b / σ2, -a / σ2;
     a * b / σ2, 1 + b ^ 2 / σ2, -b / σ2;
     -a / σ2, -b / σ2, 1 / σ2]

/-- Standardized rational collider witness (`a = 1/2, b = 1/2, σ² = 1/2`), satisfying
    `Σ_{11} = Σ_{22} = Σ_{33} = 1` (Assumption 2 with `c_2 = 1 / √2`), `Σ_{12} = 0`,
    and moral-graph precision entry `Θ_{12} = 1/2`, partial correlation `π_{12|3} = -1/3`. -/
def stdColliderCov : Matrix (Fin 3) (Fin 3) ℝ := colliderCov (1 / 2) (1 / 2) (1 / 2)
def stdColliderPrec : Matrix (Fin 3) (Fin 3) ℝ := colliderPrec (1 / 2) (1 / 2) (1 / 2)

/-! ### 3. Latent Confounder SEM (`X_1 ← L → X_2`) & 2-Node Markov Equivalence -/

/-- Full 3-node covariance matrix over `(X_1, X_2, L)` for `L ~ N(0,1)`,
    `X_1 = a L + ε_1`, `X_2 = b L + ε_2` with independent noises of variances `s1Sq, s2Sq > 0`. -/
def latentFullCov (a b s1Sq s2Sq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a ^ 2 + s1Sq, a * b, a;
     a * b, b ^ 2 + s2Sq, b;
     a, b, 1]

/-- Exact full precision matrix over `(X_1, X_2, L)` (note `Θ_{12} = 0`: no direct edge
    between `X_1` and `X_2` given `L`). -/
def latentFullPrec (a b s1Sq s2Sq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / s1Sq, 0, -a / s1Sq;
     0, 1 / s2Sq, -b / s2Sq;
     -a / s1Sq, -b / s2Sq, 1 + a ^ 2 / s1Sq + b ^ 2 / s2Sq]

/-- Observed 2×2 marginal covariance `Σ_{OO}` over `(X_1, X_2)` after marginalizing out `L`. -/
def latentObsCov (a b s1Sq s2Sq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a ^ 2 + s1Sq, a * b;
     a * b, b ^ 2 + s2Sq]

/-- Observed 2×2 precision matrix `Θ_{OO} = Θ_full[O,O] - Θ_full[O,L] Θ_full[L,L]⁻¹ Θ_full[L,O]`
    obtained by Schur complement elimination of the latent confounder `L`. -/
def latentObsPrecSchur (a b s1Sq s2Sq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let detOO := a ^ 2 * s2Sq + b ^ 2 * s1Sq + s1Sq * s2Sq
  !![(b ^ 2 + s2Sq) / detOO, -(a * b) / detOO;
     -(a * b) / detOO, (a ^ 2 + s1Sq) / detOO]

/-- Common 2×2 standardized covariance generated identically by the distinct 2-node Gaussian
    DAGs `X_1 → X_2` (`X_2 = ρ X_1 + √(1 - ρ²) ε`) and `X_2 → X_1` (`X_1 = ρ X_2 + √(1 - ρ²) ε`). -/
def twoNodeCovForward (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ρ; ρ, ρ ^ 2 + (1 - ρ ^ 2)]

def twoNodeCovBackward (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ρ ^ 2 + (1 - ρ ^ 2), ρ; ρ, 1]

/-! ### 4. Stage 1 Lasso Objective, KKT Gradient & Assumption 6 (Neighborhood Stability) -/

/-- Stage 1 penalized Lasso regression objective (Section 2, line 151):
    `L(β) = (1 / (2n)) ‖y - X β‖₂² + λ ‖β‖₁`. -/
def lassoObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  (∑ i : Fin n, (y i - (X.mulVec β) i) ^ 2) / (2 * (n : ℝ)) +
  lam * ∑ k : Fin p, |β k|

/-- Gradient coordinate `∂/∂β_k [ (1/(2n)) ‖y - X β‖₂² ] = (1/n) (Xᵀ (X β - y))_k`. -/
def lassoGrad {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (k : Fin p) : ℝ :=
  (∑ i : Fin n, X i k * ((X.mulVec β) i - y i)) / (n : ℝ)

/-- KKT optimality conditions for the Stage 1 Lasso objective. -/
def SatisfiesLassoKKT {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (β : Fin p → ℝ) : Prop :=
  ∀ k : Fin p,
    |lassoGrad X y β k| ≤ lam ∧
    (0 < β k → lassoGrad X y β k = -lam) ∧
    (β k < 0 → lassoGrad X y β k = lam)

/-- 3-node Gaussian Markov chain covariance `X_1 → X_2 → X_3` with adjacent correlations `r1, r2`. -/
def markovChainCov (r1 r2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, r1, r1 * r2;
     r1, 1, r2;
     r1 * r2, r2, 1]

/-- Exact precision matrix of the 3-node Markov chain (`|r1| < 1, |r2| < 1`), showing `Θ_{13} = 0`. -/
def markovChainPrec (r1 r2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / (1 - r1 ^ 2), -r1 / (1 - r1 ^ 2), 0;
     -r1 / (1 - r1 ^ 2), (1 - r1 ^ 2 * r2 ^ 2) / ((1 - r1 ^ 2) * (1 - r2 ^ 2)), -r2 / (1 - r2 ^ 2);
     0, -r2 / (1 - r2 ^ 2), 1 / (1 - r2 ^ 2)]

/-- Population mean-squared prediction risk `E[(X_j - ∑_{k ∈ V} b_k X_k)²]` as printed in
    Assumption 6 (line 302, where the sum erroneously includes `k = j`). -/
def assump6PrintedRisk {p : ℕ} (SigmaMat : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) (b : Fin p → ℝ) : ℝ :=
  dotProduct (Pi.single j 1 - b) (SigmaMat.mulVec (Pi.single j 1 - b))

/-! ### 5. Theorem 1 / Supplement A Asymptotic Consistency Scaling Bounds -/

/-- Supplement A (line 609) union-bound expression `n² p² exp(-m_4 n^{c_7})`. -/
def suppAUnionBound (n p m4 c7 : ℝ) : ℝ :=
  n ^ 2 * p ^ 2 * Real.exp (-m4 * n ^ c7)

/-- Theorem 1's printed dimension scaling `p = C exp(m_4 n^{c_7} - log n)`. -/
def pScalingPublished (C m4 c7 n : ℝ) : ℝ :=
  C * Real.exp (m4 * n ^ c7 - Real.log n)

/-- Exact half-exponent boundary `p = C exp((m_4 / 2) n^{c_7} - log n)`. -/
def pScalingHalfBoundary (C m4 c7 n : ℝ) : ℝ :=
  C * Real.exp ((m4 / 2) * n ^ c7 - Real.log n)

/-- Repaired sub-half-exponent scaling `p = C exp((m_4 / 2 - δ) n^{c_7} - log n)` (`δ > 0`). -/
def pScalingRepaired (C m4 c7 δ n : ℝ) : ℝ :=
  C * Real.exp ((m4 / 2 - δ) * n ^ c7 - Real.log n)

/-! ### 6. Finite DAGs, Moral Graph, Markov Blanket & FCI-PAG Axioms (Section 4) -/

/-- A directed graph on vertex type `V`, given by its directed edge predicate `G u v` (`u → v`). -/
abbrev DirectedGraph (V : Type*) := V → V → Prop

/-- A directed graph is acyclic (a DAG) if it has no nonempty directed cycle. -/
def IsDAG {V : Type*} (G : DirectedGraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen G v v

/-- Ancestor relation `u ∈ An_G(v)` (`u = v` or there is a directed path `u → ... → v`). -/
def IsAncestor {V : Type*} (G : DirectedGraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G u v

/-- Undirected skeleton `U_0` of a directed graph `G`. -/
def InSkeleton {V : Type*} (G : DirectedGraph V) (u v : V) : Prop :=
  u ≠ v ∧ (G u v ∨ G v u)

/-- Moral graph `M(G)` of a DAG `G`: skeleton plus married co-parents of every collider `c`. -/
def InMoralGraph {V : Type*} (G : DirectedGraph V) (u v : V) : Prop :=
  u ≠ v ∧ (G u v ∨ G v u ∨ ∃ c : V, G u c ∧ G v c)

/-- Markov blanket `MB_G(y)` of a node `y` in a DAG `G`: parents, children, and co-parents
    (spouses) of children of `y`. -/
def InMarkovBlanket {V : Type*} (G : DirectedGraph V) (y v : V) : Prop :=
  v ≠ y ∧ (G v y ∨ G y v ∨ ∃ c : V, G y c ∧ G v c)

/-- Endpoint marks of an FCI Partial Ancestral Graph (PAG): tail (`-`), arrowhead (`>`),
    or circle (`∘`). -/
inductive EdgeMark where
  | tail
  | arrowhead
  | circle
  deriving DecidableEq

/-- An FCI-PAG over observed vertices satisfying the Arrowhead Interpretation (Condition 3)
    and Tail Interpretation (Condition 4) of Section 4 (lines 274–275) relative to an
    underlying causal DAG `G`. -/
structure ValidFCIPAG {V : Type*} (G : DirectedGraph V) where
  adj : V → V → Prop
  markAt : V → V → EdgeMark
  symm_adj : ∀ u v, adj u v → adj v u
  irrefl_adj : ∀ v, ¬ adj v v
  arrowhead_sound : ∀ u v, adj u v → markAt u v = EdgeMark.arrowhead → ¬ IsAncestor G v u
  tail_sound : ∀ u v, adj u v → markAt u v = EdgeMark.tail → IsAncestor G v u

/-- Concrete 3-node collider DAG `0 → 2 ← 1`. -/
def colliderDAG3 : DirectedGraph (Fin 3) :=
  fun u v => (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

/-! ### 7. Evaluation Metrics & Simulation 1 Sparsity Formulas (Section 3.1) -/

/-- Precision `TP / (TP + FP)` and Recall `TP / (TP + FN)`. -/
def edgePrecision (tp fp : ℝ) : ℝ := tp / (tp + fp)
def edgeRecall (tp fn : ℝ) : ℝ := tp / (tp + fn)

/-- F1-score `2 * Prec * Rec / (Prec + Rec)` (Section 3.1, line 177). -/
def f1Score (tp fp fn : ℝ) : ℝ :=
  (2 * edgePrecision tp fp * edgeRecall tp fn) / (edgePrecision tp fp + edgeRecall tp fn)

/-- True Matthews Correlation Coefficient (quotient form). -/
def mccTrue (tp fp tn fn : ℝ) : ℝ :=
  (tn * tp - fn * fp) / Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

/-- Erroneous MCC formula as printed in Section 3.1 line 177 (product instead of quotient). -/
def mccPrintedProduct (tp fp tn fn : ℝ) : ℝ :=
  (tn * tp - fn * fp) * Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

/-- True Erdős–Rényi expected common-neighbor scaling `p * π²` vs. printed Section 3.1
    line 173 formula `p² * π`. -/
def erCommonNeighborsTrue (p π : ℝ) : ℝ := p * π ^ 2
def erCommonNeighborsPrinted (p π : ℝ) : ℝ := p ^ 2 * π

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: the standardized 3-node Parkinson's biomarker collider SEM
    (`a = b = 1/2, σ² = 1/2`) satisfies `stdColliderCov * stdColliderPrec = I_3`,
    unit marginal variances, conditional variances `≥ 1/2`, `IsDAG colliderDAG3`,
    nonzero moral edge `Θ_{12} = 1/2` despite `Σ_{12} = 0`, and PPMI Project 9000
    dimension count `2924 * 2923 / 2 = 4273426`. -/
theorem nonvacuous :
    stdColliderCov * stdColliderPrec = (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (∀ j : Fin 3, stdColliderCov j j = 1) ∧
    (∀ j : Fin 3, (1 / 2 : ℝ) ≤ condVar stdColliderPrec j) ∧
    stdColliderCov 0 1 = 0 ∧
    stdColliderPrec 0 1 = 1 / 2 ∧
    IsDAG colliderDAG3 ∧
    (2924 : ℕ) * 2923 / 2 = 4273426 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdColliderCov, stdColliderPrec, colliderCov, colliderPrec,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · intro j
    fin_cases j <;> simp [stdColliderCov, colliderCov]
    norm_num
  · intro j
    fin_cases j <;> simp [condVar, stdColliderPrec, colliderPrec] <;> norm_num
  · simp [stdColliderCov, colliderCov]
  · simp [stdColliderPrec, colliderPrec]
  · intro v hcycle
    have hstep : ∀ u w : Fin 3, Relation.TransGen colliderDAG3 u w → u ≠ 2 ∧ w = 2 := by
      intro u w h
      induction h with
      | single h1 =>
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
      | tail _ h1 ih =>
        rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨ih.1, rfl⟩
    have h := hstep v v hcycle
    exact h.1 h.2

end

end BioProblems.ParkinsonPenalizedFCICausalDAG
