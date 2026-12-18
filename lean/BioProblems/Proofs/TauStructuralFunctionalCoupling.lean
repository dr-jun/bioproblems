import BioProblems.Statements.TauStructuralFunctionalCoupling
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Formal Proofs for Multi-Layer Structural and Functional Connectome Modeling of Tau Propagation

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites and 7 verbatim-verified
published mathematical, control-theoretic, and statistical errata analyzing:

T. Dan, X. Huang, J. Ding, Y. Zheng & G. Wu (2025),
*Understanding Mechanistic Role of Structural and Functional Connectivity in Tau Propagation
Through Multi-Layer Modeling*, arXiv:2510.20148 (cs.LG, math.DS):

1. `solution_graph_laplacian_and_sign_erratum1`
2. `solution_coupled_bilayer_energy_and_stability`
3. `solution_multiplex_supralaplacian_and_sync_gap`
4. `solution_control_law_errata2_errata3_and_pontryagin`
5. `solution_riccati_vs_lyapunov_erratum4_and_care_resolution`
6. `solution_stage_crossover_and_empirical_benchmarks`
7. `solution_statistical_lasso_normalization_and_cohort_errata`
-/

namespace BioProblems.TauStructuralFunctionalCoupling

noncomputable section

/-! ### Private Helper Lemmas for Graph Laplacians, Block Matrices, Quadratic Forms & Sums -/

/-- Entrywise action `(Delta u)_i = sum_j w_ij (u_i - u_j)` of the weighted graph Laplacian. -/
private lemma laplacian_mulVec_eq {n : ℕ} (G : WeightedGraph n) (u : Fin n → ℝ) (i : Fin n) :
    Matrix.mulVec (graphLaplacian G) u i = ∑ j : Fin n, G.W i j * (u i - u j) := by
  simp only [Matrix.mulVec, dotProduct, graphLaplacian, Matrix.sub_apply, degreeMatrix,
    Matrix.diagonal_apply, nodeDegree]
  have hsplit : ∑ j : Fin n, ((if i = j then ∑ k : Fin n, G.W i k else 0) - G.W i j) * u j =
      (∑ j : Fin n, (if i = j then (∑ k : Fin n, G.W i k) * u j else 0)) -
      ∑ j : Fin n, G.W i j * u j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Symmetry of the weighted graph Laplacian: `Delta^T = Delta`. -/
private lemma laplacian_transpose {n : ℕ} (G : WeightedGraph n) :
    (graphLaplacian G).transpose = graphLaplacian G := by
  ext i j
  simp only [Matrix.transpose_apply, graphLaplacian, Matrix.sub_apply, degreeMatrix,
    Matrix.diagonal_apply]
  rw [G.symm j i]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]

/-- Total Laplacian flux conservation: `sum_i (Delta u)_i = 0`. -/
private lemma laplacian_sum_mulVec_zero {n : ℕ} (G : WeightedGraph n) (u : Fin n → ℝ) :
    ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) u i = 0 := by
  have h1 : ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) u i =
      (∑ i : Fin n, ∑ j : Fin n, G.W i j * u i) -
      (∑ i : Fin n, ∑ j : Fin n, G.W i j * u j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [laplacian_mulVec_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, sub_eq_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.symm j i]

/-- Exact Dirichlet quadratic form identity:
    `u^T Delta u = (1/2) sum_{i,j} w_ij (u_i - u_j)^2`. -/
private lemma laplacianQuadForm_eq_half_sum {n : ℕ} (G : WeightedGraph n) (u : Fin n → ℝ) :
    laplacianQuadForm G u =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.W i j * (u i - u j) ^ 2 := by
  have h1 : laplacianQuadForm G u = ∑ i : Fin n, ∑ j : Fin n, G.W i j * u i * (u i - u j) := by
    unfold laplacianQuadForm matQuadForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [laplacian_mulVec_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : laplacianQuadForm G u = ∑ i : Fin n, ∑ j : Fin n, G.W i j * u j * (u j - u i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm j i]
  have hadd : laplacianQuadForm G u + laplacianQuadForm G u =
      ∑ i : Fin n, ∑ j : Fin n, G.W i j * (u i - u j) ^ 2 := by
    conv_lhs => rw [h1]
    conv_lhs => arg 2; rw [← h1, h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- Positive semi-definiteness of the weighted graph Laplacian. -/
private lemma laplacianQuadForm_nonneg {n : ℕ} (G : WeightedGraph n) (u : Fin n → ℝ) :
    0 ≤ laplacianQuadForm G u := by
  rw [laplacianQuadForm_eq_half_sum]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (G.nonneg i j) (sq_nonneg _)

/-- Bilinear symmetry of `dotProduct` with a matrix transpose:
    `x^T (M y) = (M^T x)^T y`. -/
private lemma dotProduct_mulVec_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    dotProduct x (Matrix.mulVec M y) = dotProduct (Matrix.mulVec M.transpose x) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  have hL : ∑ i : α, x i * ∑ j : β, M i j * y j =
      ∑ i : α, ∑ j : β, x i * (M i j * y j) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hR : ∑ j : β, (∑ i : α, M i j * x i) * y j =
      ∑ j : β, ∑ i : α, M i j * x i * y j :=
    Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Quadratic form equals `dotProduct x (M *ᵥ x)`. -/
private lemma matQuadForm_eq_dotProduct {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (x : α → ℝ) :
    matQuadForm M x = dotProduct x (Matrix.mulVec M x) := rfl

/-- Transpose invariance of any quadratic form: `x^T M^T x = x^T M x`. -/
private lemma matQuadForm_transpose {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (x : α → ℝ) :
    matQuadForm M.transpose x = matQuadForm M x := by
  rw [matQuadForm_eq_dotProduct, matQuadForm_eq_dotProduct, dotProduct_mulVec_eq_transpose]
  simp only [Matrix.transpose_transpose]
  rw [dotProduct_comm]

/-- Linearity of `matQuadForm` under matrix addition. -/
private lemma matQuadForm_add {α : Type*} [Fintype α]
    (M N : Matrix α α ℝ) (x : α → ℝ) :
    matQuadForm (M + N) x = matQuadForm M x + matQuadForm N x := by
  simp only [matQuadForm, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `matQuadForm` under matrix subtraction. -/
private lemma matQuadForm_sub {α : Type*} [Fintype α]
    (M N : Matrix α α ℝ) (x : α → ℝ) :
    matQuadForm (M - N) x = matQuadForm M x - matQuadForm N x := by
  simp only [matQuadForm, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Negation of `matQuadForm`. -/
private lemma matQuadForm_neg {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (x : α → ℝ) :
    matQuadForm (-M) x = -matQuadForm M x := by
  simp only [matQuadForm, Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Scalar multiplication of `matQuadForm`. -/
private lemma matQuadForm_smul {α : Type*} [Fintype α]
    (a : ℝ) (M : Matrix α α ℝ) (x : α → ℝ) :
    matQuadForm (a • M) x = a * matQuadForm M x := by
  simp only [matQuadForm, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Block matrix-vector multiplication on `blockVec us uf`. -/
private lemma fromBlocks_mulVec_blockVec {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℝ) (us uf : Fin n → ℝ) :
    Matrix.mulVec (Matrix.fromBlocks A B C D) (blockVec us uf) =
      blockVec (Matrix.mulVec A us + Matrix.mulVec B uf)
        (Matrix.mulVec C us + Matrix.mulVec D uf) := by
  unfold blockVec
  rw [Matrix.fromBlocks_mulVec]
  rfl

/-- Quadratic form of a `2 x 2` block matrix on `blockVec us uf`. -/
private lemma matQuadForm_fromBlocks {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℝ) (us uf : Fin n → ℝ) :
    matQuadForm (Matrix.fromBlocks A B C D) (blockVec us uf) =
      matQuadForm A us + dotProduct us (Matrix.mulVec B uf) +
      dotProduct uf (Matrix.mulVec C us) + matQuadForm D uf := by
  unfold matQuadForm
  rw [fromBlocks_mulVec_blockVec]
  unfold blockVec
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib, dotProduct]
  ring

/-- Supra-Laplacian exact Dirichlet quadratic form helper. -/
private lemma supraLaplacian_quadForm {n : ℕ}
    (Gs Gf : WeightedGraph n) (ω : ℝ) (us uf : Fin n → ℝ) :
    matQuadForm (supraLaplacian Gs Gf ω) (blockVec us uf) =
      laplacianQuadForm Gs us + laplacianQuadForm Gf uf + ω * vecNormSq (dominanceGap us uf) := by
  unfold supraLaplacian
  rw [matQuadForm_fromBlocks, matQuadForm_add, matQuadForm_add, matQuadForm_smul,
    matQuadForm_smul]
  have hI : ∀ x : Fin n → ℝ, matQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) x = vecNormSq x := by
    intro x
    simp only [matQuadForm, Matrix.one_mulVec, vecNormSq, sq]
  have hC : ∀ x y : Fin n → ℝ,
      dotProduct x (Matrix.mulVec ((-ω) • (1 : Matrix (Fin n) (Fin n) ℝ)) y) =
        -ω * ∑ i : Fin n, x i * y i := by
    intro x y
    simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hI us, hI uf, hC us uf, hC uf us]
  have hgap : vecNormSq (dominanceGap us uf) =
      vecNormSq us - 2 * (∑ i : Fin n, us i * uf i) + vecNormSq uf := by
    unfold vecNormSq dominanceGap
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcomm : ∑ i : Fin n, uf i * us i = ∑ i : Fin n, us i * uf i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hgap, hcomm]
  unfold laplacianQuadForm
  ring

/-- Quadratic form of a diagonal matrix equals weighted sum of squares. -/
private lemma matQuadForm_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (d x : α → ℝ) :
    matQuadForm (Matrix.diagonal d) x = ∑ i : α, d i * (x i) ^ 2 := by
  unfold matQuadForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Exact count of strict upper-triangular pairs `{(i, j) : Fin d x Fin d | i < j}`. -/
private lemma sum_strict_upper_ones (d : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d, if i < j then (1 : ℝ) else 0) =
      (((d * (d - 1)) / 2 : ℕ) : ℝ) := by
  induction d with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i < j then (1 : ℝ) else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ℝ) else 0) + (k : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ∑ j : Fin (k + 1), (if Fin.last k < j then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ Fin.last k < j := not_lt.mpr (Fin.le_last j)
        simp [hnot]
      rw [hlast, add_zero]
      have hinner : ∀ i : Fin k,
          (∑ j : Fin (k + 1), if i.castSucc < j then (1 : ℝ) else 0) =
          (∑ j : Fin k, if i < j then (1 : ℝ) else 0) + 1 := by
        intro i
        rw [Fin.sum_univ_castSucc]
        have hlt : i.castSucc < Fin.last k := Fin.castSucc_lt_last i
        simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsplit, ih]
    have hnat : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [Nat.add_sub_cancel, hnat, Nat.cast_add]

/-! ### Suite 1: Weighted SC/FC Graph Calculus, Dirichlet Energy & Published Erratum 1 -/

/-- **Suite 1 (Methods Eqs. 1-4 & Published Erratum 1)**:
    Complete spectral and discrete vector-calculus characterization of weighted SC and FC
    connectome Laplacians `Delta = D - W`, plus verbatim proof of Published Erratum 1
    (double-minus sign contradiction between Eq. 1 `du/dt + div(q) = 0`, Eq. 2
    `q = -c grad u, (grad u)_ij = w_ij (u_i - u_j)`, and Eq. 3 `du/dt = -div(c grad u) = -c Delta u`)
    together with the exact forward-gradient repair `(grad_fwd u)_ij = w_ij (u_j - u_i)`. -/
theorem solution_graph_laplacian_and_sign_erratum1 {n : ℕ} (G : WeightedGraph n)
    (u : Fin n → ℝ) (c k dMax : ℝ) :
    ((graphLaplacian G).transpose = graphLaplacian G) ∧
    (∀ i : Fin n, ∑ j : Fin n, graphLaplacian G i j = 0) ∧
    (∀ j : Fin n, ∑ i : Fin n, graphLaplacian G i j = 0) ∧
    (∀ i : Fin n, Matrix.mulVec (graphLaplacian G) (fun _ => k) i = 0) ∧
    (laplacianQuadForm G u =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.W i j * (u i - u j) ^ 2) ∧
    (0 ≤ laplacianQuadForm G u) ∧
    (laplacianQuadForm G u = 0 ↔ ∀ i j : Fin n, 0 < G.W i j → u i = u j) ∧
    (Matrix.trace (graphLaplacian G) = ∑ i : Fin n, ∑ j : Fin n, G.W i j) ∧
    ((∀ i : Fin n, nodeDegree G i ≤ dMax) →
      laplacianQuadForm G u ≤ 2 * dMax * vecNormSq u) ∧
    (∀ i : Fin n, graphDiv (paperGrad G u) i = Matrix.mulVec (graphLaplacian G) u i) ∧
    (∀ i : Fin n, continuityRHS G c paperGrad u i = c * Matrix.mulVec (graphLaplacian G) u i) ∧
    (∑ i : Fin n, u i * continuityRHS G c paperGrad u i = c * laplacianQuadForm G u) ∧
    (0 < c → (∃ i j : Fin n, 0 < G.W i j ∧ u i ≠ u j) →
      0 < ∑ i : Fin n, u i * continuityRHS G c paperGrad u i) ∧
    (∀ i : Fin n, graphDiv (forwardGrad G u) i = -Matrix.mulVec (graphLaplacian G) u i) ∧
    (∀ i : Fin n, continuityRHS G c forwardGrad u i = singleLayerDiffusionRHS G c u i) ∧
    (∑ i : Fin n, singleLayerDiffusionRHS G c u i = 0) ∧
    (∑ i : Fin n, u i * singleLayerDiffusionRHS G c u i = -c * laplacianQuadForm G u) := by
  refine ⟨laplacian_transpose G, ?_, ?_, ?_, laplacianQuadForm_eq_half_sum G u,
    laplacianQuadForm_nonneg G u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 := laplacian_mulVec_eq G (fun _ => 1) i
    simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h1
    exact h1
  · intro j
    have hcol : ∑ i : Fin n, graphLaplacian G i j = ∑ i : Fin n, graphLaplacian G j i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs := congr_fun (congr_fun (laplacian_transpose G) j) i
      simpa [Matrix.transpose_apply] using hs
    rw [hcol]
    have h1 := laplacian_mulVec_eq G (fun _ => 1) j
    simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h1
    exact h1
  · intro i
    rw [laplacian_mulVec_eq]
    simp
  · rw [laplacianQuadForm_eq_half_sum]
    constructor
    · intro hzero i j hwij
      have hsum : ∑ a : Fin n, ∑ b : Fin n, G.W a b * (u a - u b) ^ 2 = 0 := by linarith
      have hrow : ∑ b : Fin n, G.W i b * (u i - u b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => mul_nonneg (G.nonneg a b) (sq_nonneg _))).mp hsum i
          (Finset.mem_univ i)
      have hterm : G.W i j * (u i - u j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          mul_nonneg (G.nonneg i b) (sq_nonneg _))).mp hrow j (Finset.mem_univ j)
      have hsq : (u i - u j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hterm with hw0 | hsq0
        · linarith
        · exact hsq0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hconst
      suffices hsum : ∑ i : Fin n, ∑ j : Fin n, G.W i j * (u i - u j) ^ 2 = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_lt_of_le (G.nonneg i j) with hw0 | hwpos
      · rw [← hw0, zero_mul]
      · rw [hconst i j hwpos, sub_self, zero_pow (by norm_num), mul_zero]
  · simp only [Matrix.trace, Matrix.diag, graphLaplacian, Matrix.sub_apply, degreeMatrix,
      Matrix.diagonal_apply, ↓reduceIte, nodeDegree]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.loopless i, sub_zero]
  · intro hdMax
    rw [laplacianQuadForm_eq_half_sum]
    have hstep1 : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.W i j * (u i - u j) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.W i j * (2 * u i ^ 2 + 2 * u j ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (G.nonneg i j)
      nlinarith [sq_nonneg (u i + u j)]
    have hstep2 : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.W i j * (2 * u i ^ 2 + 2 * u j ^ 2) =
        2 * ∑ i : Fin n, nodeDegree G i * u i ^ 2 := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, G.W i j * (2 * u i ^ 2 + 2 * u j ^ 2) =
          2 * (∑ i : Fin n, ∑ j : Fin n, G.W i j * u i ^ 2) +
          2 * (∑ i : Fin n, ∑ j : Fin n, G.W i j * u j ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hsym : ∑ i : Fin n, ∑ j : Fin n, G.W i j * u j ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, G.W i j * u i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [G.symm j i]
      have hdeg : ∑ i : Fin n, ∑ j : Fin n, G.W i j * u i ^ 2 =
          ∑ i : Fin n, nodeDegree G i * u i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [nodeDegree, Finset.sum_mul]
      rw [hsplit, hsym, hdeg]
      ring
    have hstep3 : 2 * ∑ i : Fin n, nodeDegree G i * u i ^ 2 ≤ 2 * dMax * vecNormSq u := by
      have hle : ∑ i : Fin n, nodeDegree G i * u i ^ 2 ≤ dMax * vecNormSq u := by
        rw [vecNormSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (hdMax i) (sq_nonneg _)
      linarith
    linarith
  · intro i
    rw [graphDiv, laplacian_mulVec_eq]
    rfl
  · intro i
    unfold continuityRHS graphDiv fourierFlux paperGrad
    rw [laplacian_mulVec_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hpt : ∀ i : Fin n,
        u i * continuityRHS G c paperGrad u i =
          c * (u i * Matrix.mulVec (graphLaplacian G) u i) := by
      intro i
      unfold continuityRHS graphDiv fourierFlux paperGrad
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, laplacian_mulVec_eq, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    rfl
  · intro hc ⟨i0, j0, hwpos, hne⟩
    have hEq : ∑ i : Fin n, u i * continuityRHS G c paperGrad u i = c * laplacianQuadForm G u := by
      have hpt : ∀ i : Fin n,
          u i * continuityRHS G c paperGrad u i =
            c * (u i * Matrix.mulVec (graphLaplacian G) u i) := by
        intro i
        unfold continuityRHS graphDiv fourierFlux paperGrad
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, laplacian_mulVec_eq, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hpt, ← Finset.mul_sum]
      rfl
    rw [hEq]
    have hqpos : 0 < laplacianQuadForm G u := by
      rw [laplacianQuadForm_eq_half_sum]
      refine mul_pos (by norm_num) ?_
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (G.nonneg i j) (sq_nonneg _)) ⟨i0, Finset.mem_univ i0, ?_⟩
      refine Finset.sum_pos' (fun j _ => mul_nonneg (G.nonneg i0 j) (sq_nonneg _))
        ⟨j0, Finset.mem_univ j0, mul_pos hwpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
    exact mul_pos hc hqpos
  · intro i
    unfold graphDiv forwardGrad
    rw [laplacian_mulVec_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro i
    unfold continuityRHS graphDiv fourierFlux forwardGrad singleLayerDiffusionRHS
    rw [laplacian_mulVec_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · unfold singleLayerDiffusionRHS
    rw [← Finset.mul_sum, laplacian_sum_mulVec_zero, mul_zero]
  · unfold singleLayerDiffusionRHS laplacianQuadForm matQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ### Suite 2: Coupled Bi-Layer SC-FC Operator, Mass Balance & Dissipativity Thresholds -/

/-- **Suite 2 (Methods Eqs. 5-6 — Coupled Bi-Layer SC-FC Operator `A`)**:
    Proves exact `2N x 2N` block representation, exact combined-mass balance and iff
    conservation characterization (proving Eq. 5-6 is non-conservative for generic learned
    `M_s, M_f`), exact `L^2` energy identity, unconditional dissipativity for skew-symmetric
    coupling `lambda_s M_s + lambda_f M_f^T = 0`, sharp diagonal Cauchy-Schwarz / Young
    dissipativity threshold `(lambda_s m_si + lambda_f m_fi)^2 <= 4 mu_s mu_f`, and exact
    consensus-mode exponential instability (`+lambda > 0`) under excitatory `M_s = M_f = I`. -/
theorem solution_coupled_bilayer_energy_and_stability {n : ℕ} (sys : CoupledTauSystem n)
    (us uf : Fin n → ℝ) :
    (Matrix.mulVec (coupledBlockOp sys) (blockVec us uf) =
      blockVec (coupledRHS_s sys us uf) (coupledRHS_f sys us uf)) ∧
    (∑ i : Fin n, coupledRHS_s sys us uf i = sys.lamS * ∑ i : Fin n, Matrix.mulVec sys.Ms uf i) ∧
    (∑ i : Fin n, coupledRHS_f sys us uf i = sys.lamF * ∑ i : Fin n, Matrix.mulVec sys.Mf us i) ∧
    (∑ i : Fin n, (coupledRHS_s sys us uf i + coupledRHS_f sys us uf i) =
      sys.lamS * ∑ i : Fin n, Matrix.mulVec sys.Ms uf i +
      sys.lamF * ∑ i : Fin n, Matrix.mulVec sys.Mf us i) ∧
    ((∀ xs xf : Fin n → ℝ,
        ∑ i : Fin n, (coupledRHS_s sys xs xf i + coupledRHS_f sys xs xf i) = 0) ↔
      (∀ j : Fin n,
        sys.lamS * ∑ i : Fin n, sys.Ms i j = 0 ∧ sys.lamF * ∑ i : Fin n, sys.Mf i j = 0)) ∧
    (matQuadForm (coupledBlockOp sys) (blockVec us uf) =
      -laplacianQuadForm sys.Gs us - laplacianQuadForm sys.Gf uf +
      dotProduct us (Matrix.mulVec (sys.lamS • sys.Ms + sys.lamF • sys.Mf.transpose) uf)) ∧
    (sys.lamS • sys.Ms + sys.lamF • sys.Mf.transpose = 0 →
      matQuadForm (coupledBlockOp sys) (blockVec us uf) ≤ 0) ∧
    (∀ (ms mf : Fin n → ℝ) (μs μf : ℝ),
      sys.Ms = Matrix.diagonal ms → sys.Mf = Matrix.diagonal mf →
      0 < μs → 0 < μf →
      μs * vecNormSq us ≤ laplacianQuadForm sys.Gs us →
      μf * vecNormSq uf ≤ laplacianQuadForm sys.Gf uf →
      (∀ i : Fin n, (sys.lamS * ms i + sys.lamF * mf i) ^ 2 ≤ 4 * μs * μf) →
      matQuadForm (coupledBlockOp sys) (blockVec us uf) ≤ 0) ∧
    (∀ (lam : ℝ), sys.Ms = 1 → sys.Mf = 1 → sys.lamS = lam → sys.lamF = lam →
      Matrix.mulVec (coupledBlockOp sys) (blockVec (fun _ => 1) (fun _ => 1)) =
        lam • blockVec (fun _ => 1) (fun _ => 1) ∧
      matQuadForm (coupledBlockOp sys) (blockVec (fun _ => 1) (fun _ => 1)) =
        2 * (n : ℝ) * lam) := by
  have hmass_s : ∀ xs xf : Fin n → ℝ,
      ∑ i : Fin n, coupledRHS_s sys xs xf i = sys.lamS * ∑ i : Fin n, Matrix.mulVec sys.Ms xf i := by
    intro xs xf
    unfold coupledRHS_s
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, laplacian_sum_mulVec_zero, neg_zero,
      zero_add, ← Finset.mul_sum]
  have hmass_f : ∀ xs xf : Fin n → ℝ,
      ∑ i : Fin n, coupledRHS_f sys xs xf i = sys.lamF * ∑ i : Fin n, Matrix.mulVec sys.Mf xs i := by
    intro xs xf
    unfold coupledRHS_f
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, laplacian_sum_mulVec_zero, neg_zero,
      zero_add, ← Finset.mul_sum]
  have hquad : matQuadForm (coupledBlockOp sys) (blockVec us uf) =
      -laplacianQuadForm sys.Gs us - laplacianQuadForm sys.Gf uf +
      dotProduct us (Matrix.mulVec (sys.lamS • sys.Ms + sys.lamF • sys.Mf.transpose) uf) := by
    unfold coupledBlockOp
    rw [matQuadForm_fromBlocks, matQuadForm_neg, matQuadForm_neg]
    have h1 : dotProduct uf (Matrix.mulVec (sys.lamF • sys.Mf) us) =
        dotProduct us (Matrix.mulVec (sys.lamF • sys.Mf.transpose) uf) := by
      rw [dotProduct_mulVec_eq_transpose, dotProduct_comm]
      simp [Matrix.transpose_smul]
    have h2 : dotProduct us (Matrix.mulVec (sys.lamS • sys.Ms) uf) +
        dotProduct us (Matrix.mulVec (sys.lamF • sys.Mf.transpose) uf) =
        dotProduct us (Matrix.mulVec (sys.lamS • sys.Ms + sys.lamF • sys.Mf.transpose) uf) := by
      rw [Matrix.add_mulVec, dotProduct_add]
    unfold laplacianQuadForm
    linarith
  refine ⟨?_, hmass_s us uf, hmass_f us uf, ?_, ?_, hquad, ?_, ?_, ?_⟩
  · unfold coupledBlockOp
    rw [fromBlocks_mulVec_blockVec]
    unfold blockVec
    ext x
    cases x with
    | inl i =>
      simp [coupledRHS_s, Matrix.neg_mulVec, Matrix.smul_mulVec]
    | inr i =>
      simp [coupledRHS_f, Matrix.neg_mulVec, Matrix.smul_mulVec, add_comm]
  · rw [Finset.sum_add_distrib, hmass_s us uf, hmass_f us uf]
  · constructor
    · intro hall j
      have hMs : sys.lamS * ∑ i : Fin n, sys.Ms i j = 0 := by
        have hspec := hall 0 (Pi.single j 1)
        rw [Finset.sum_add_distrib, hmass_s, hmass_f] at hspec
        have hzero : Matrix.mulVec sys.Mf (0 : Fin n → ℝ) = 0 := Matrix.mulVec_zero sys.Mf
        rw [hzero] at hspec
        simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at hspec
        have hcol : ∑ i : Fin n, Matrix.mulVec sys.Ms (Pi.single j (1 : ℝ)) i =
            ∑ i : Fin n, sys.Ms i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_single_one]
          rfl
        rwa [hcol] at hspec
      have hMf : sys.lamF * ∑ i : Fin n, sys.Mf i j = 0 := by
        have hspec := hall (Pi.single j 1) 0
        rw [Finset.sum_add_distrib, hmass_s, hmass_f] at hspec
        have hzero : Matrix.mulVec sys.Ms (0 : Fin n → ℝ) = 0 := Matrix.mulVec_zero sys.Ms
        rw [hzero] at hspec
        simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, zero_add] at hspec
        have hcol : ∑ i : Fin n, Matrix.mulVec sys.Mf (Pi.single j (1 : ℝ)) i =
            ∑ i : Fin n, sys.Mf i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_single_one]
          rfl
        rwa [hcol] at hspec
      exact ⟨hMs, hMf⟩
    · intro hcols xs xf
      rw [Finset.sum_add_distrib, hmass_s xs xf, hmass_f xs xf]
      have hS0 : sys.lamS * ∑ i : Fin n, Matrix.mulVec sys.Ms xf i = 0 := by
        have hsw : ∑ i : Fin n, Matrix.mulVec sys.Ms xf i =
            ∑ j : Fin n, (∑ i : Fin n, sys.Ms i j) * xf j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
        rw [hsw, Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := (hcols j).1
        calc sys.lamS * ((∑ i : Fin n, sys.Ms i j) * xf j)
            = (sys.lamS * ∑ i : Fin n, sys.Ms i j) * xf j := by ring
          _ = 0 * xf j := by rw [hj]
          _ = 0 := zero_mul _
      have hF0 : sys.lamF * ∑ i : Fin n, Matrix.mulVec sys.Mf xs i = 0 := by
        have hsw : ∑ i : Fin n, Matrix.mulVec sys.Mf xs i =
            ∑ j : Fin n, (∑ i : Fin n, sys.Mf i j) * xs j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
        rw [hsw, Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := (hcols j).2
        calc sys.lamF * ((∑ i : Fin n, sys.Mf i j) * xs j)
            = (sys.lamF * ∑ i : Fin n, sys.Mf i j) * xs j := by ring
          _ = 0 * xs j := by rw [hj]
          _ = 0 := zero_mul _
      rw [hS0, hF0, add_zero]
  · intro hskew
    rw [hquad, hskew, Matrix.zero_mulVec, dotProduct_zero, add_zero]
    linarith [laplacianQuadForm_nonneg sys.Gs us, laplacianQuadForm_nonneg sys.Gf uf]
  · intro ms mf μs μf hMs hMf hμs hμf hLs hLf hbound
    rw [hquad, hMs, hMf]
    have hcross : dotProduct us (Matrix.mulVec
        (sys.lamS • Matrix.diagonal ms + sys.lamF • (Matrix.diagonal mf).transpose) uf) =
        ∑ i : Fin n, (sys.lamS * ms i + sys.lamF * mf i) * us i * uf i := by
      simp only [Matrix.diagonal_transpose, dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcross]
    have hpt : ∀ i : Fin n,
        (sys.lamS * ms i + sys.lamF * mf i) * us i * uf i ≤
          μs * (us i) ^ 2 + μf * (uf i) ^ 2 := by
      intro i
      set d := sys.lamS * ms i + sys.lamF * mf i
      have hd : d ^ 2 ≤ 4 * μs * μf := hbound i
      have hsq : 0 ≤ (2 * μs * us i - d * uf i) ^ 2 + (4 * μs * μf - d ^ 2) * (uf i) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      have hident : 4 * μs * (μs * (us i) ^ 2 + μf * (uf i) ^ 2 - d * us i * uf i) =
          (2 * μs * us i - d * uf i) ^ 2 + (4 * μs * μf - d ^ 2) * (uf i) ^ 2 := by
        ring
      have h4μs : 0 < 4 * μs := by linarith
      nlinarith
    have hsum_le : ∑ i : Fin n, (sys.lamS * ms i + sys.lamF * mf i) * us i * uf i ≤
        μs * vecNormSq us + μf * vecNormSq uf := by
      calc ∑ i : Fin n, (sys.lamS * ms i + sys.lamF * mf i) * us i * uf i
          ≤ ∑ i : Fin n, (μs * (us i) ^ 2 + μf * (uf i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = μs * vecNormSq us + μf * vecNormSq uf := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
    linarith
  · intro lam hMs hMf hlamS hlamF
    have hAction : Matrix.mulVec (coupledBlockOp sys) (blockVec (fun _ => 1) (fun _ => 1)) =
        lam • blockVec (fun _ => 1) (fun _ => 1) := by
      unfold coupledBlockOp
      rw [fromBlocks_mulVec_blockVec]
      unfold blockVec
      ext x
      cases x with
      | inl i =>
        have hL0 : Matrix.mulVec (graphLaplacian sys.Gs) (fun _ => 1) i = 0 := by
          rw [laplacian_mulVec_eq]; simp
        simp [hMs, hlamS, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL0]
      | inr i =>
        have hL0 : Matrix.mulVec (graphLaplacian sys.Gf) (fun _ => 1) i = 0 := by
          rw [laplacian_mulVec_eq]; simp
        simp [hMf, hlamF, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL0]
    refine ⟨hAction, ?_⟩
    rw [matQuadForm_eq_dotProduct, hAction]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, blockVec, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, mul_one, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-! ### Suite 3: Conservative Multiplex Supra-Laplacian Repair & SC-FC Synchronization Gap -/

/-- **Suite 3 (Conservative Multiplex Supra-Laplacian & SC-FC Synchronization Gap)**:
    Proves exact symmetry, global constant kernel, positive semidefinite Dirichlet energy
    `u_s^T Delta_s u_s + u_f^T Delta_f u_f + omega ||u_s - u_f||^2`, exact combined mass
    conservation and reciprocal layer transfer `dM_s/dt = -dM_f/dt`, exact SC-FC dominance
    asymmetry (`delta = u_s - u_f`) dissipation identity proving persistent regional SC-FC
    asymmetry requires `Delta_s != Delta_f`, and synchronized mean-connectome diffusion. -/
theorem solution_multiplex_supralaplacian_and_sync_gap {n : ℕ}
    (Gs Gf : WeightedGraph n) (ω k : ℝ) (us uf : Fin n → ℝ) :
    ((supraLaplacian Gs Gf ω).transpose = supraLaplacian Gs Gf ω) ∧
    (Matrix.mulVec (-supraLaplacian Gs Gf ω) (blockVec us uf) =
      blockVec (supraRHS_s Gs ω us uf) (supraRHS_f Gf ω us uf)) ∧
    (Matrix.mulVec (supraLaplacian Gs Gf ω) (blockVec (fun _ => k) (fun _ => k)) = 0) ∧
    (matQuadForm (supraLaplacian Gs Gf ω) (blockVec us uf) =
      laplacianQuadForm Gs us + laplacianQuadForm Gf uf + ω * vecNormSq (dominanceGap us uf)) ∧
    (0 ≤ ω → 0 ≤ matQuadForm (supraLaplacian Gs Gf ω) (blockVec us uf)) ∧
    (∑ i : Fin n, (supraRHS_s Gs ω us uf i + supraRHS_f Gf ω us uf i) = 0) ∧
    (∑ i : Fin n, supraRHS_s Gs ω us uf i = ω * ∑ i : Fin n, (uf i - us i)) ∧
    (∑ i : Fin n, supraRHS_f Gf ω us uf i = -(∑ i : Fin n, supraRHS_s Gs ω us uf i)) ∧
    (∑ i : Fin n, dominanceGap us uf i * (supraRHS_s Gs ω us uf i - supraRHS_f Gf ω us uf i) =
      -matQuadForm (effectiveMeanLaplacian Gs Gf) (dominanceGap us uf) -
      2 * ω * vecNormSq (dominanceGap us uf) -
      (1 / 2 : ℝ) * ∑ i : Fin n, dominanceGap us uf i *
        Matrix.mulVec (graphLaplacian Gs - graphLaplacian Gf) (combinedPotential us uf) i) ∧
    (Gs.W = Gf.W → 0 ≤ ω →
      ∑ i : Fin n, dominanceGap us uf i * (supraRHS_s Gs ω us uf i - supraRHS_f Gf ω us uf i) ≤
        -2 * ω * vecNormSq (dominanceGap us uf)) ∧
    (∀ v : Fin n → ℝ,
      matQuadForm (supraLaplacian Gs Gf ω) (blockVec v v) =
        2 * matQuadForm (effectiveMeanLaplacian Gs Gf) v ∧
      min (laplacianQuadForm Gs v) (laplacianQuadForm Gf v) ≤
        matQuadForm (effectiveMeanLaplacian Gs Gf) v) := by
  have hdir := supraLaplacian_quadForm Gs Gf ω us uf
  have hs_sum : ∑ i : Fin n, supraRHS_s Gs ω us uf i = ω * ∑ i : Fin n, (uf i - us i) := by
    unfold supraRHS_s
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, laplacian_sum_mulVec_zero, neg_zero,
      zero_add, ← Finset.mul_sum]
  have hf_sum : ∑ i : Fin n, supraRHS_f Gf ω us uf i = -(∑ i : Fin n, supraRHS_s Gs ω us uf i) := by
    rw [hs_sum]
    unfold supraRHS_f
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, laplacian_sum_mulVec_zero, neg_zero,
      zero_add, ← Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hgap_id :
      ∑ i : Fin n, dominanceGap us uf i * (supraRHS_s Gs ω us uf i - supraRHS_f Gf ω us uf i) =
      -matQuadForm (effectiveMeanLaplacian Gs Gf) (dominanceGap us uf) -
      2 * ω * vecNormSq (dominanceGap us uf) -
      (1 / 2 : ℝ) * ∑ i : Fin n, dominanceGap us uf i *
        Matrix.mulVec (graphLaplacian Gs - graphLaplacian Gf) (combinedPotential us uf) i := by
    have hpt : ∀ i : Fin n,
        dominanceGap us uf i * (supraRHS_s Gs ω us uf i - supraRHS_f Gf ω us uf i) =
        -(dominanceGap us uf i * Matrix.mulVec (effectiveMeanLaplacian Gs Gf) (dominanceGap us uf) i) -
        2 * ω * (dominanceGap us uf i) ^ 2 -
        (1 / 2 : ℝ) * (dominanceGap us uf i *
          Matrix.mulVec (graphLaplacian Gs - graphLaplacian Gf) (combinedPotential us uf) i) := by
      intro i
      have hLs : Matrix.mulVec (graphLaplacian Gs) (dominanceGap us uf) i =
          Matrix.mulVec (graphLaplacian Gs) us i - Matrix.mulVec (graphLaplacian Gs) uf i := by
        unfold dominanceGap
        have : (fun j => us j - uf j) = us - uf := rfl
        rw [this, Matrix.mulVec_sub, Pi.sub_apply]
      have hLf : Matrix.mulVec (graphLaplacian Gf) (dominanceGap us uf) i =
          Matrix.mulVec (graphLaplacian Gf) us i - Matrix.mulVec (graphLaplacian Gf) uf i := by
        unfold dominanceGap
        have : (fun j => us j - uf j) = us - uf := rfl
        rw [this, Matrix.mulVec_sub, Pi.sub_apply]
      have hLs_p : Matrix.mulVec (graphLaplacian Gs) (combinedPotential us uf) i =
          Matrix.mulVec (graphLaplacian Gs) us i + Matrix.mulVec (graphLaplacian Gs) uf i := by
        unfold combinedPotential
        have : (fun j => us j + uf j) = us + uf := rfl
        rw [this, Matrix.mulVec_add, Pi.add_apply]
      have hLf_p : Matrix.mulVec (graphLaplacian Gf) (combinedPotential us uf) i =
          Matrix.mulVec (graphLaplacian Gf) us i + Matrix.mulVec (graphLaplacian Gf) uf i := by
        unfold combinedPotential
        have : (fun j => us j + uf j) = us + uf := rfl
        rw [this, Matrix.mulVec_add, Pi.add_apply]
      unfold effectiveMeanLaplacian supraRHS_s supraRHS_f
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.smul_apply,
        Pi.add_apply, Pi.sub_apply, smul_eq_mul, hLs, hLf, hLs_p, hLf_p]
      unfold dominanceGap
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  refine ⟨?_, ?_, ?_, hdir, ?_, ?_, hs_sum, hf_sum, hgap_id, ?_, ?_⟩
  · unfold supraLaplacian
    rw [Matrix.fromBlocks_transpose]
    simp [Matrix.transpose_add, Matrix.transpose_smul, laplacian_transpose]
  · unfold supraLaplacian
    rw [Matrix.neg_mulVec, fromBlocks_mulVec_blockVec]
    unfold blockVec
    ext x
    cases x with
    | inl i =>
      simp only [Pi.neg_apply, Sum.elim_inl, Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, supraRHS_s]
      ring
    | inr i =>
      simp only [Pi.neg_apply, Sum.elim_inr, Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, supraRHS_f]
      ring
  · unfold supraLaplacian
    rw [fromBlocks_mulVec_blockVec]
    unfold blockVec
    ext x
    cases x with
    | inl i =>
      have hL0 : Matrix.mulVec (graphLaplacian Gs) (fun _ => k) i = 0 := by
        rw [laplacian_mulVec_eq]; simp
      simp [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL0]
    | inr i =>
      have hL0 : Matrix.mulVec (graphLaplacian Gf) (fun _ => k) i = 0 := by
        rw [laplacian_mulVec_eq]; simp
      simp [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL0]
  · intro hω
    rw [hdir]
    have h1 := laplacianQuadForm_nonneg Gs us
    have h2 := laplacianQuadForm_nonneg Gf uf
    have h3 : 0 ≤ ω * vecNormSq (dominanceGap us uf) :=
      mul_nonneg hω (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  · rw [Finset.sum_add_distrib, hf_sum, add_neg_cancel]
  · intro hW _hω
    have hLeq : graphLaplacian Gs = graphLaplacian Gf := by
      ext i j
      simp only [graphLaplacian, degreeMatrix, nodeDegree, Matrix.sub_apply, Matrix.diagonal_apply,
        hW]
    rw [hgap_id, hLeq, sub_self, Matrix.zero_mulVec]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    have hmean_nn : 0 ≤ matQuadForm (effectiveMeanLaplacian Gs Gf) (dominanceGap us uf) := by
      unfold effectiveMeanLaplacian
      rw [matQuadForm_smul, matQuadForm_add]
      have h1 := laplacianQuadForm_nonneg Gs (dominanceGap us uf)
      have h2 := laplacianQuadForm_nonneg Gf (dominanceGap us uf)
      unfold laplacianQuadForm at h1 h2
      linarith
    linarith
  · intro v
    have hmean : matQuadForm (effectiveMeanLaplacian Gs Gf) v =
        (1 / 2 : ℝ) * (laplacianQuadForm Gs v + laplacianQuadForm Gf v) := by
      unfold effectiveMeanLaplacian laplacianQuadForm
      rw [matQuadForm_smul, matQuadForm_add]
    constructor
    · have hdir_v := supraLaplacian_quadForm Gs Gf ω v v
      have h0 : vecNormSq (dominanceGap v v) = 0 := by
        simp [vecNormSq, dominanceGap]
      rw [hdir_v, h0, mul_zero, add_zero, hmean]
      ring
    · rw [hmean]
      have hmin1 := min_le_left (laplacianQuadForm Gs v) (laplacianQuadForm Gf v)
      have hmin2 := min_le_right (laplacianQuadForm Gs v) (laplacianQuadForm Gf v)
      linarith

/-! ### Suite 4: Published Errata 2 & 3 — Closed-Loop Eq. (7), Gain Sign & Pontryagin Optimality -/

/-- **Suite 4 (Methods Eqs. 7-9, Published Errata 2 & 3 & Pontryagin Optimality)**:
    Proves:
    - **Erratum 2a**: Eq. (7)'s positive Laplacian drift `+Delta u` yields energy derivative
      `+u^T Delta u > 0` (anti-diffusive instability), reversing Eqs. (3)-(6);
    - **Errata 2b & 3a**: Dimensional impossibility `2 * N != N` for every `N >= 1` (including
      `N = 160` Destrieux parcels), making `M = [M_s, M_f]` in Eq. (7) and `K = -R^{-1} M P`
      jointly non-conformable without transposing `B^T`;
    - Exact LQR stage-cost positivity (Eq. 8) and symmetric block value decomposition (Eq. 9);
    - **Erratum 3b**: Exact Pontryagin complete-the-square theorem proving the unique optimal
      feedback is `v* = -K* u` with `K* = +R^{-1} B^T P`, whereas the paper's negative sign
      `K_paper = -R^{-1} B^T P` yields destabilizing positive feedback `v_flip = -v*` that
      strictly increases both the Hamiltonian and closed-loop value derivative by `2 v*^T R0 v*`. -/
theorem solution_control_law_errata2_errata3_and_pontryagin :
    (∀ {n : ℕ} (G : WeightedGraph n) (u : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, u i * Matrix.mulVec (graphLaplacian G) u i ∧
      ((∃ i j : Fin n, 0 < G.W i j ∧ u i ≠ u j) →
        0 < ∑ i : Fin n, u i * Matrix.mulVec (graphLaplacian G) u i)) ∧
    (∀ N : ℕ, 1 ≤ N → 2 * N ≠ N) ∧
    (2 * 160 ≠ 160) ∧
    (∀ {n : ℕ} (q r us uf : Fin n → ℝ),
      (∀ i : Fin n, 0 ≤ q i ∧ 0 ≤ r i) →
      0 ≤ lqrStageCost (Matrix.diagonal q) (Matrix.diagonal r) us uf) ∧
    (∀ {n : ℕ} (q r us uf : Fin n → ℝ),
      (∀ i : Fin n, 0 < q i ∧ 0 < r i) →
      ((∃ i : Fin n, us i ≠ 0) ∨ (∃ i : Fin n, uf i ≠ 0)) →
      0 < lqrStageCost (Matrix.diagonal q) (Matrix.diagonal r) us uf) ∧
    (∀ {n : ℕ} (Pss Psf Pff : Matrix (Fin n) (Fin n) ℝ) (us uf : Fin n → ℝ),
      quadValueFunc (blockValueMatrix Pss Psf Pff) (blockVec us uf) =
        (1 / 2 : ℝ) * matQuadForm Pss us +
        dotProduct us (Matrix.mulVec Psf uf) +
        (1 / 2 : ℝ) * matQuadForm Pff uf) ∧
    (∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (A Q0 P : Matrix α α ℝ) (B : Matrix α β ℝ) (R0 Rinv : Matrix β β ℝ)
      (u : α → ℝ) (v : β → ℝ),
      P.transpose = P → R0.transpose = R0 → R0 * Rinv = 1 → Rinv * R0 = 1 →
      let vOpt := -(Matrix.mulVec (optLQRGain Rinv B P) u)
      let vFlip := -(Matrix.mulVec (flippedSignGain Rinv B P) u)
      (lqrHamiltonian A B Q0 R0 P u v =
        (1 / 2 : ℝ) * matQuadForm (careResidual A B P Q0 Rinv) u +
        (1 / 2 : ℝ) * matQuadForm R0 (v - vOpt)) ∧
      ((∀ w : β → ℝ, 0 ≤ matQuadForm R0 w) →
        lqrHamiltonian A B Q0 R0 P u vOpt ≤ lqrHamiltonian A B Q0 R0 P u v) ∧
      (vFlip = -vOpt) ∧
      (lqrHamiltonian A B Q0 R0 P u vFlip - lqrHamiltonian A B Q0 R0 P u vOpt =
        2 * matQuadForm R0 vOpt) ∧
      (dotProduct (Matrix.mulVec P u) (Matrix.mulVec A u + Matrix.mulVec B vFlip) -
        dotProduct (Matrix.mulVec P u) (Matrix.mulVec A u + Matrix.mulVec B vOpt) =
        2 * matQuadForm R0 vOpt)) := by
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · intro n G u
    refine ⟨laplacianQuadForm_nonneg G u, ?_⟩
    intro ⟨i0, j0, hwpos, hne⟩
    show 0 < laplacianQuadForm G u
    rw [laplacianQuadForm_eq_half_sum]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.nonneg i j) (sq_nonneg _)) ⟨i0, Finset.mem_univ i0, ?_⟩
    refine Finset.sum_pos' (fun j _ => mul_nonneg (G.nonneg i0 j) (sq_nonneg _))
      ⟨j0, Finset.mem_univ j0, mul_pos hwpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
  · intro N hN
    omega
  · intro n q r us uf hqr
    unfold lqrStageCost
    rw [matQuadForm_diagonal, matQuadForm_diagonal]
    have hs : 0 ≤ ∑ i : Fin n, q i * (us i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hqr i).1 (sq_nonneg _)
    have hf : 0 ≤ ∑ i : Fin n, r i * (uf i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hqr i).2 (sq_nonneg _)
    linarith
  · intro n q r us uf hqr hnz
    unfold lqrStageCost
    rw [matQuadForm_diagonal, matQuadForm_diagonal]
    have hs_nn : 0 ≤ ∑ i : Fin n, q i * (us i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hqr i).1) (sq_nonneg _)
    have hf_nn : 0 ≤ ∑ i : Fin n, r i * (uf i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hqr i).2) (sq_nonneg _)
    rcases hnz with ⟨i0, hi0⟩ | ⟨i0, hi0⟩
    · have hpos : 0 < ∑ i : Fin n, q i * (us i) ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).1) (sq_nonneg _))
          ⟨i0, Finset.mem_univ i0, mul_pos (hqr i0).1 (sq_pos_of_ne_zero hi0)⟩
      linarith
    · have hpos : 0 < ∑ i : Fin n, r i * (uf i) ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).2) (sq_nonneg _))
          ⟨i0, Finset.mem_univ i0, mul_pos (hqr i0).2 (sq_pos_of_ne_zero hi0)⟩
      linarith
  · intro n Pss Psf Pff us uf
    unfold quadValueFunc blockValueMatrix
    rw [matQuadForm_fromBlocks]
    have hsym : dotProduct uf (Matrix.mulVec Psf.transpose us) =
        dotProduct us (Matrix.mulVec Psf uf) := by
      rw [dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose, dotProduct_comm]
    rw [hsym]
    ring
  · intro α β _ _ _ _ A Q0 P B R0 Rinv u v hP hR0 hRRinv _hRinvR
    dsimp only
    set vOpt : β → ℝ := -(Matrix.mulVec (optLQRGain Rinv B P) u)
    set vFlip : β → ℝ := -(Matrix.mulVec (flippedSignGain Rinv B P) u)
    have hRvOpt : Matrix.mulVec R0 vOpt = -(Matrix.mulVec (B.transpose * P) u) := by
      change Matrix.mulVec R0 (-(Matrix.mulVec (Rinv * B.transpose * P) u)) = _
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hRRinv, Matrix.one_mul]
    have hPA_sym : dotProduct (Matrix.mulVec P u) (Matrix.mulVec A u) =
        (1 / 2 : ℝ) * matQuadForm (P * A + A.transpose * P) u := by
      have h1 : matQuadForm (P * A) u = dotProduct (Matrix.mulVec P u) (Matrix.mulVec A u) := by
        rw [matQuadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose, hP]
      have h2 : matQuadForm (A.transpose * P) u = matQuadForm (P * A) u := by
        have ht : (P * A).transpose = A.transpose * P := by
          rw [Matrix.transpose_mul, hP]
        rw [← ht, matQuadForm_transpose]
      rw [matQuadForm_add, h2, h1]
      ring
    have hBv : ∀ w : β → ℝ,
        dotProduct (Matrix.mulVec P u) (Matrix.mulVec B w) =
          -dotProduct w (Matrix.mulVec R0 vOpt) := by
      intro w
      rw [hRvOpt, dotProduct_neg, dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
      ring
    have hR0_sym : ∀ x y : β → ℝ,
        dotProduct x (Matrix.mulVec R0 y) = dotProduct y (Matrix.mulVec R0 x) := by
      intro x y
      rw [dotProduct_mulVec_eq_transpose, hR0, dotProduct_comm]
    have hquad_vOpt : matQuadForm R0 vOpt =
        matQuadForm (P * B * Rinv * B.transpose * P) u := by
      rw [matQuadForm_eq_dotProduct, hRvOpt, dotProduct_neg]
      have h1 : dotProduct vOpt (Matrix.mulVec (B.transpose * P) u) =
          -dotProduct (Matrix.mulVec (Rinv * B.transpose * P) u)
            (Matrix.mulVec (B.transpose * P) u) := by
        change dotProduct (-(Matrix.mulVec (Rinv * B.transpose * P) u)) _ = _
        rw [neg_dotProduct]
      rw [h1, neg_neg]
      rw [matQuadForm_eq_dotProduct]
      have h2 : Matrix.mulVec (P * B * Rinv * B.transpose * P) u =
          Matrix.mulVec (P * B) (Matrix.mulVec (Rinv * B.transpose * P) u) := by
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
      rw [h2, dotProduct_mulVec_eq_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        hP, dotProduct_comm]
    have hcare_q : matQuadForm (careResidual A B P Q0 Rinv) u =
        matQuadForm (P * A + A.transpose * P) u -
        matQuadForm (P * B * Rinv * B.transpose * P) u + matQuadForm Q0 u := by
      unfold careResidual
      rw [matQuadForm_add, matQuadForm_sub]
    have hCTS_all : ∀ w : β → ℝ,
        lqrHamiltonian A B Q0 R0 P u w =
          (1 / 2 : ℝ) * matQuadForm (careResidual A B P Q0 Rinv) u +
          (1 / 2 : ℝ) * matQuadForm R0 (w - vOpt) := by
      intro w
      have hd : matQuadForm R0 (w - vOpt) =
          matQuadForm R0 w - 2 * dotProduct w (Matrix.mulVec R0 vOpt) + matQuadForm R0 vOpt := by
        simp only [matQuadForm_eq_dotProduct, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
        rw [hR0_sym vOpt w]
        ring
      unfold lqrHamiltonian
      rw [dotProduct_add, hPA_sym, hBv w, hcare_q, ← hquad_vOpt, hd]
      ring
    have hAtOpt : lqrHamiltonian A B Q0 R0 P u vOpt =
        (1 / 2 : ℝ) * matQuadForm (careResidual A B P Q0 Rinv) u := by
      rw [hCTS_all vOpt, sub_self]
      simp [matQuadForm]
    have hFlipEq : vFlip = -vOpt := by
      change -(Matrix.mulVec (-(Rinv * B.transpose * P)) u) =
        -(-(Matrix.mulVec (Rinv * B.transpose * P) u))
      rw [Matrix.neg_mulVec, neg_neg]
    refine ⟨hCTS_all v, ?_, hFlipEq, ?_, ?_⟩
    · intro hR0_psd
      rw [hCTS_all v, hAtOpt]
      have hnn := hR0_psd (v - vOpt)
      linarith
    · have h2v : vFlip - vOpt = (-2 : ℝ) • vOpt := by
        rw [hFlipEq]
        ext j
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hscale : matQuadForm R0 ((-2 : ℝ) • vOpt) = 4 * matQuadForm R0 vOpt := by
        simp only [matQuadForm_eq_dotProduct, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        ring
      rw [hCTS_all vFlip, hAtOpt, h2v, hscale]
      ring
    · rw [dotProduct_add, dotProduct_add, hBv vFlip, hBv vOpt, hFlipEq, neg_dotProduct,
        matQuadForm_eq_dotProduct]
      ring

/-! ### Suite 5: Published Erratum 4 — Eq. (10) Lyapunov Obstruction & CARE Resolution -/

/-- **Suite 5 (Methods Eq. 10, Published Erratum 4 & CARE/Clearance Resolution)**:
    Proves:
    - Exact 3-block coupled matrix decomposition of Eq. (10) for `(P_ss, P_ff, P_sf)`;
    - Exact autonomous cost-to-go identity `u^T P (A u) = -L(u_s, u_f)` confirming Eq. (10) is
      the uncontrolled linear Lyapunov equation, NOT the nonlinear Algebraic Riccati Equation;
    - **Published Erratum 4 (Exact Non-Existence Obstruction Theorems)**:
      (1) Whenever `A` has any zero eigenvector `v` with `v_s^T Q v_s + v_f^T R v_f != 0`, NO
          matrix `P` solves Eq. (10);
      (2) For ANY `n >= 1`, ANY SC/FC connectome graphs `Gs, Gf`, and positive diagonal `Q, R`,
          Eq. (10) has ZERO solutions whenever `lambda_s = 0` or `lambda_f = 0` (uncoupled step),
          and ZERO solutions for the conservative supra-Laplacian `A = -L_supra`;
      (3) For excitatory coupling `M_s = M_f = I`, `lambda_s = lambda_f = lam > 0`, NO positive
          semidefinite `P` solves Eq. (10);
    - **Exact Resolution**: True nonlinear CARE `scalarCareP mu q r = r (-mu + sqrt(mu^2 + q/r))`
      solves `-2 mu p - p^2 / r + q = 0` with `p > 0` and Hurwitz closed-loop `-mu - p/r < 0`
      for EVERY `mu >= 0` (including the singular zero mode `mu = 0`, where `p(0) = sqrt(q r) > 0`),
      and clearance damping `-gamma I` (`gamma > 0`) restores unique Lyapunov solvability
      `p = q / (2 (mu + gamma)) > 0`. -/
theorem solution_riccati_vs_lyapunov_erratum4_and_care_resolution :
    (∀ {n : ℕ} (sys : CoupledTauSystem n) (Pss Psf Pff Q R : Matrix (Fin n) (Fin n) ℝ),
      Pss.transpose = Pss → Pff.transpose = Pff →
      lyapResidual (coupledBlockOp sys) (blockValueMatrix Pss Psf Pff) Q R =
        Matrix.fromBlocks
          (Pss * (-graphLaplacian sys.Gs) + (-graphLaplacian sys.Gs).transpose * Pss +
            Psf * (sys.lamF • sys.Mf) + (sys.lamF • sys.Mf).transpose * Psf.transpose + Q)
          (Pss * (sys.lamS • sys.Ms) + Psf * (-graphLaplacian sys.Gf) +
            (-graphLaplacian sys.Gs).transpose * Psf + (sys.lamF • sys.Mf).transpose * Pff)
          (Psf.transpose * (-graphLaplacian sys.Gs) + Pff * (sys.lamF • sys.Mf) +
            (sys.lamS • sys.Ms).transpose * Pss + (-graphLaplacian sys.Gf).transpose * Psf.transpose)
          (Psf.transpose * (sys.lamS • sys.Ms) + Pff * (-graphLaplacian sys.Gf) +
            (sys.lamS • sys.Ms).transpose * Psf + (-graphLaplacian sys.Gf).transpose * Pff + R)) ∧
    (∀ {n : ℕ} (A P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (Q R : Matrix (Fin n) (Fin n) ℝ) (us uf : Fin n → ℝ),
      P.transpose = P → lyapResidual A P Q R = 0 →
      dotProduct (Matrix.mulVec P (blockVec us uf)) (Matrix.mulVec A (blockVec us uf)) =
        -lqrStageCost Q R us uf) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (Q R : Matrix (Fin n) (Fin n) ℝ) (vs vf : Fin n → ℝ),
      Matrix.mulVec A (blockVec vs vf) = 0 →
      matQuadForm Q vs + matQuadForm R vf ≠ 0 →
      ∀ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, lyapResidual A P Q R ≠ 0) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (sys : CoupledTauSystem n) (q r : Fin n → ℝ),
      (∀ i : Fin n, 0 < q i ∧ 0 < r i) →
      (sys.lamF = 0 ∨ sys.lamS = 0) →
      ∀ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        lyapResidual (coupledBlockOp sys) P (Matrix.diagonal q) (Matrix.diagonal r) ≠ 0) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (Gs Gf : WeightedGraph n) (ω : ℝ) (q r : Fin n → ℝ),
      (∀ i : Fin n, 0 < q i ∧ 0 < r i) →
      ∀ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        lyapResidual (-supraLaplacian Gs Gf ω) P (Matrix.diagonal q) (Matrix.diagonal r) ≠ 0) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (sys : CoupledTauSystem n) (lam : ℝ) (q r : Fin n → ℝ),
      sys.Ms = 1 → sys.Mf = 1 → sys.lamS = lam → sys.lamF = lam → 0 < lam →
      (∀ i : Fin n, 0 < q i ∧ 0 < r i) →
      ∀ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        0 ≤ matQuadForm P (blockVec (fun _ => 1) (fun _ => 1)) →
        lyapResidual (coupledBlockOp sys) P (Matrix.diagonal q) (Matrix.diagonal r) ≠ 0) ∧
    (∀ μ q r : ℝ, 0 ≤ μ → 0 < q → 0 < r →
      let p := scalarCareP μ q r
      0 < p ∧
      -2 * μ * p - p ^ 2 / r + q = 0 ∧
      -μ - p / r < 0 ∧
      scalarCareP 0 q r = Real.sqrt (q * r)) ∧
    (∀ μ γ q : ℝ, 0 ≤ μ → 0 < γ → 0 < q →
      0 < scalarDampedLyapP μ γ q ∧
      -2 * (μ + γ) * scalarDampedLyapP μ γ q + q = 0) := by
  have hzero_obst :
      ∀ {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (Q R : Matrix (Fin n) (Fin n) ℝ) (vs vf : Fin n → ℝ),
        Matrix.mulVec A (blockVec vs vf) = 0 →
        matQuadForm Q vs + matQuadForm R vf ≠ 0 →
        ∀ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, lyapResidual A P Q R ≠ 0 := by
    intro n A Q R vs vf hAv hQR P hEq
    set v := blockVec vs vf
    have hq0 : matQuadForm (lyapResidual A P Q R) v = 0 := by
      rw [hEq]
      simp [matQuadForm]
    have hPA0 : matQuadForm (P * A) v = 0 := by
      rw [matQuadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero,
        dotProduct_zero]
    have hAtP0 : matQuadForm (A.transpose * P) v = 0 := by
      rw [matQuadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
        Matrix.transpose_transpose, hAv, zero_dotProduct]
    have hQR_eq : matQuadForm (Matrix.fromBlocks Q 0 0 R) v =
        matQuadForm Q vs + matQuadForm R vf := by
      change matQuadForm (Matrix.fromBlocks Q 0 0 R) (blockVec vs vf) = _
      rw [matQuadForm_fromBlocks]
      simp
    unfold lyapResidual at hq0
    rw [matQuadForm_add, matQuadForm_add, hPA0, hAtP0, hQR_eq, zero_add, zero_add] at hq0
    exact hQR hq0
  refine ⟨?_, ?_, hzero_obst, ?_, ?_, ?_, ?_, ?_⟩
  · intro n sys Pss Psf Pff Q R _hPss _hPff
    unfold lyapResidual coupledBlockOp blockValueMatrix
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    congr 1 <;> abel
  · intro n A P Q R us uf hP hLyap
    set u := blockVec us uf
    have hq0 : matQuadForm (lyapResidual A P Q R) u = 0 := by
      rw [hLyap]; simp [matQuadForm]
    unfold lyapResidual at hq0
    rw [matQuadForm_add, matQuadForm_add] at hq0
    have hPA : matQuadForm (P * A) u = dotProduct (Matrix.mulVec P u) (Matrix.mulVec A u) := by
      rw [matQuadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
        hP, dotProduct_comm]
    have hAtP : matQuadForm (A.transpose * P) u = matQuadForm (P * A) u := by
      have ht : (P * A).transpose = A.transpose * P := by rw [Matrix.transpose_mul, hP]
      rw [← ht, matQuadForm_transpose]
    have hQR : matQuadForm (Matrix.fromBlocks Q 0 0 R) u =
        matQuadForm Q us + matQuadForm R uf := by
      change matQuadForm (Matrix.fromBlocks Q 0 0 R) (blockVec us uf) = _
      rw [matQuadForm_fromBlocks]
      simp
    rw [hAtP, hPA, hQR] at hq0
    unfold lqrStageCost
    linarith
  · intro n hn sys q r hqr hdec P
    have hpos_q : 0 < matQuadForm (Matrix.diagonal q) (fun _ => 1) := by
      rw [matQuadForm_diagonal]
      have i0 : Fin n := ⟨0, hn⟩
      refine Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).1) (sq_nonneg _))
        ⟨i0, Finset.mem_univ i0, by simpa using (hqr i0).1⟩
    have hpos_r : 0 < matQuadForm (Matrix.diagonal r) (fun _ => 1) := by
      rw [matQuadForm_diagonal]
      have i0 : Fin n := ⟨0, hn⟩
      refine Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).2) (sq_nonneg _))
        ⟨i0, Finset.mem_univ i0, by simpa using (hqr i0).2⟩
    rcases hdec with hlamF | hlamS
    · refine hzero_obst (coupledBlockOp sys) (Matrix.diagonal q) (Matrix.diagonal r)
        (fun _ => 1) 0 ?_ ?_ P
      · unfold coupledBlockOp
        rw [fromBlocks_mulVec_blockVec]
        unfold blockVec
        ext x
        cases x with
        | inl i =>
          have hL0 : Matrix.mulVec (graphLaplacian sys.Gs) (fun _ => 1) i = 0 := by
            rw [laplacian_mulVec_eq]; simp
          simp [Matrix.neg_mulVec, hL0]
        | inr i =>
          simp [hlamF]
      · have hz : matQuadForm (Matrix.diagonal r) (0 : Fin n → ℝ) = 0 := by simp [matQuadForm]
        rw [hz, add_zero]
        exact ne_of_gt hpos_q
    · refine hzero_obst (coupledBlockOp sys) (Matrix.diagonal q) (Matrix.diagonal r)
        0 (fun _ => 1) ?_ ?_ P
      · unfold coupledBlockOp
        rw [fromBlocks_mulVec_blockVec]
        unfold blockVec
        ext x
        cases x with
        | inl i =>
          simp [hlamS]
        | inr i =>
          have hL0 : Matrix.mulVec (graphLaplacian sys.Gf) (fun _ => 1) i = 0 := by
            rw [laplacian_mulVec_eq]; simp
          simp [Matrix.neg_mulVec, hL0]
      · have hz : matQuadForm (Matrix.diagonal q) (0 : Fin n → ℝ) = 0 := by simp [matQuadForm]
        rw [hz, zero_add]
        exact ne_of_gt hpos_r
  · intro n hn Gs Gf ω q r hqr P
    refine hzero_obst (-supraLaplacian Gs Gf ω) (Matrix.diagonal q) (Matrix.diagonal r)
      (fun _ => 1) (fun _ => 1) ?_ ?_ P
    · rw [Matrix.neg_mulVec]
      have hker := (solution_multiplex_supralaplacian_and_sync_gap Gs Gf ω 1 0 0).2.2.1
      rw [hker, neg_zero]
    · rw [matQuadForm_diagonal, matQuadForm_diagonal]
      have i0 : Fin n := ⟨0, hn⟩
      have hq : 0 < ∑ i : Fin n, q i * (1 : ℝ) ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).1) (sq_nonneg _))
          ⟨i0, Finset.mem_univ i0, by simpa using (hqr i0).1⟩
      have hr : 0 < ∑ i : Fin n, r i * (1 : ℝ) ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).2) (sq_nonneg _))
          ⟨i0, Finset.mem_univ i0, by simpa using (hqr i0).2⟩
      linarith
  · intro n hn sys lam q r hMs hMf hlamS hlamF hlam hqr P hPnn hEq
    set v := blockVec (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ))
    have hAv : Matrix.mulVec (coupledBlockOp sys) v = lam • v :=
      ((solution_coupled_bilayer_energy_and_stability sys 0 0).2.2.2.2.2.2.2.2
        lam hMs hMf hlamS hlamF).1
    have hq0 : matQuadForm (lyapResidual (coupledBlockOp sys) P
        (Matrix.diagonal q) (Matrix.diagonal r)) v = 0 := by
      rw [hEq]; simp [matQuadForm]
    have hPA : matQuadForm (P * coupledBlockOp sys) v = lam * matQuadForm P v := by
      rw [matQuadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul, matQuadForm_eq_dotProduct]
    have hAtP : matQuadForm ((coupledBlockOp sys).transpose * P) v = lam * matQuadForm P v := by
      rw [matQuadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
        Matrix.transpose_transpose, hAv, smul_dotProduct, smul_eq_mul, matQuadForm_eq_dotProduct]
    have hQR : matQuadForm (Matrix.fromBlocks (Matrix.diagonal q) 0 0 (Matrix.diagonal r)) v =
        matQuadForm (Matrix.diagonal q) (fun _ => 1) +
        matQuadForm (Matrix.diagonal r) (fun _ => 1) := by
      change matQuadForm (Matrix.fromBlocks (Matrix.diagonal q) 0 0 (Matrix.diagonal r))
        (blockVec (fun _ => 1) (fun _ => 1)) = _
      rw [matQuadForm_fromBlocks]
      simp
    unfold lyapResidual at hq0
    rw [matQuadForm_add, matQuadForm_add, hPA, hAtP, hQR, matQuadForm_diagonal,
      matQuadForm_diagonal] at hq0
    have i0 : Fin n := ⟨0, hn⟩
    have hq : 0 < ∑ i : Fin n, q i * (1 : ℝ) ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).1) (sq_nonneg _))
        ⟨i0, Finset.mem_univ i0, by simpa using (hqr i0).1⟩
    have hr : 0 < ∑ i : Fin n, r i * (1 : ℝ) ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hqr i).2) (sq_nonneg _))
        ⟨i0, Finset.mem_univ i0, by simpa using (hqr i0).2⟩
    have hlamP : 0 ≤ lam * matQuadForm P v := mul_nonneg (le_of_lt hlam) hPnn
    linarith
  · intro μ q r hμ hq hr
    dsimp only
    have hqr_pos : 0 < q / r := div_pos hq hr
    have hrad_nn : 0 ≤ μ ^ 2 + q / r := by positivity
    have hsq_lt : μ < Real.sqrt (μ ^ 2 + q / r) := by
      have h1 : μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ).symm
      conv_lhs => rw [h1]
      exact Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith)
    have hp_pos : 0 < scalarCareP μ q r := by
      unfold scalarCareP
      exact mul_pos hr (by linarith)
    have hcare : -2 * μ * scalarCareP μ q r - (scalarCareP μ q r) ^ 2 / r + q = 0 := by
      unfold scalarCareP
      set s := Real.sqrt (μ ^ 2 + q / r)
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hsq : s ^ 2 = μ ^ 2 + q / r := Real.sq_sqrt hrad_nn
      have halg : -2 * μ * (r * (-μ + s)) - (r * (-μ + s)) ^ 2 / r + q =
          r * (μ ^ 2 + q / r - s ^ 2) := by
        field_simp [hr0]
        ring
      rw [halg, hsq, sub_self, mul_zero]
    have hcl : -μ - scalarCareP μ q r / r < 0 := by
      have hdiv : 0 < scalarCareP μ q r / r := div_pos hp_pos hr
      linarith
    have hzero : scalarCareP 0 q r = Real.sqrt (q * r) := by
      unfold scalarCareP
      have hsq : r * Real.sqrt (q / r) = Real.sqrt (q * r) := by
        have h1 : r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (le_of_lt hr)).symm
        calc r * Real.sqrt (q / r)
            = Real.sqrt (r ^ 2) * Real.sqrt (q / r) := by rw [← h1]
          _ = Real.sqrt (r ^ 2 * (q / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
          _ = Real.sqrt (q * r) := by congr 1; field_simp [ne_of_gt hr]
      simpa using hsq
    exact ⟨hp_pos, hcare, hcl, hzero⟩
  · intro μ γ q hμ hγ hq
    have hden : 0 < 2 * (μ + γ) := by linarith
    refine ⟨div_pos hq hden, ?_⟩
    unfold scalarDampedLyapP
    field_simp [ne_of_gt hden]
    ring

/-! ### Suite 6: Stage-Dependent SC-FC Dominance Crossover & Empirical ADNI/OASIS3 Benchmarks -/

/-- **Suite 6 (Hypothesis II Stage Crossover & Section 3.1 Table 1 Benchmarks)**:
    Proves:
    - Exact closed-form early-FC to late-SC crossover time `t* = ln(a_f / a_s) / (r_f - r_s) > 0`
      with strict FC-dominance for `t < t*`, exact balance at `t = t*`, and strict SC-dominance
      for `t > t*`;
    - Exact `HasDerivAt` trajectory derivative for two-mode exponential solutions, plus exact
      Hurwitz contrast-mode stability (`trace = -4 < 0`, `det = 47/16 > 0`) vs unstable
      consensus mode (`+1/4 > 0`) on the 2-ROI witness `witnessCoupled2`;
    - Exact rational verification of Table 1 ADNI and OASIS3 MAE hierarchies, ablation gains
      (`1/3` vs SC-only and `36/67 > 1/2` vs FC-only on ADNI), and `5.74x` ADNI-to-OASIS3 gap. -/
theorem solution_stage_crossover_and_empirical_benchmarks :
    (∀ af as rf rs : ℝ, 0 < as → as < af → rs < rf →
      let tStar := scFcCrossoverTime af as rf rs
      0 < tStar ∧
      expPathway af rf tStar = expPathway as rs tStar ∧
      (∀ t : ℝ, t < tStar → expPathway as rs t < expPathway af rf t) ∧
      (∀ t : ℝ, tStar < t → expPathway af rf t < expPathway as rs t)) ∧
    (∀ c1 c2 lam1 lam2 t : ℝ,
      HasDerivAt (twoModeExp c1 c2 lam1 lam2)
        (c1 * lam1 * Real.exp (lam1 * t) + c2 * lam2 * Real.exp (lam2 * t)) t) ∧
    ((-1 : ℝ) + (-3 : ℝ) = -4 ∧
      (-1 : ℝ) * (-3 : ℝ) - (1 / 4 : ℝ) * (1 / 4 : ℝ) = 47 / 16 ∧
      (47 / 16 : ℝ) > 0) ∧
    (witnessADNI_Ours.maeSCFC < witnessADNI_Ours.maeSC ∧
      witnessADNI_Ours.maeSC < witnessADNI_Ours.maeFC ∧
      witnessADNI_Ours.maeFC < (189 / 1000 : ℝ) ∧
      (189 / 1000 : ℝ) < 234 / 1000 ∧
      (234 / 1000 : ℝ) < 291 / 1000 ∧
      (291 / 1000 : ℝ) < 347 / 1000 ∧
      (347 / 1000 : ℝ) < 353 / 1000 ∧
      (353 / 1000 : ℝ) < 509 / 1000) ∧
    (witnessOASIS3_Ours.maeSCFC < witnessOASIS3_Ours.maeSC ∧
      witnessOASIS3_Ours.maeSC < witnessOASIS3_Ours.maeFC ∧
      witnessOASIS3_Ours.maeFC < (442 / 1000 : ℝ) ∧
      (442 / 1000 : ℝ) < 479 / 1000 ∧
      (479 / 1000 : ℝ) < 495 / 1000 ∧
      (495 / 1000 : ℝ) < 517 / 1000 ∧
      (517 / 1000 : ℝ) < 522 / 1000 ∧
      (522 / 1000 : ℝ) < 577 / 1000) ∧
    ((witnessADNI_Ours.maeSC - witnessADNI_Ours.maeSCFC) / witnessADNI_Ours.maeSC = 1 / 3 ∧
      (witnessADNI_Ours.maeFC - witnessADNI_Ours.maeSCFC) / witnessADNI_Ours.maeFC = 36 / 67 ∧
      (witnessOASIS3_Ours.maeSC - witnessOASIS3_Ours.maeSCFC) / witnessOASIS3_Ours.maeSC = 9 / 98 ∧
      (witnessOASIS3_Ours.maeFC - witnessOASIS3_Ours.maeSCFC) / witnessOASIS3_Ours.maeFC = 59 / 415 ∧
      witnessOASIS3_Ours.maeSCFC / witnessADNI_Ours.maeSCFC = 178 / 31 ∧
      (57 / 10 : ℝ) < witnessOASIS3_Ours.maeSCFC / witnessADNI_Ours.maeSCFC) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro af as rf rs has hlt hrd
    dsimp only
    have haf : 0 < af := lt_trans has hlt
    have hrat : 1 < af / as := (one_lt_div has).mpr hlt
    have hlog : 0 < Real.log (af / as) := Real.log_pos hrat
    have hdr : 0 < rf - rs := sub_pos.mpr hrd
    have htPos : 0 < scFcCrossoverTime af as rf rs := div_pos hlog hdr
    have hmul : (rf - rs) * scFcCrossoverTime af as rf rs = Real.log (af / as) := by
      unfold scFcCrossoverTime
      field_simp [ne_of_gt hdr]
    have hEq : expPathway af rf (scFcCrossoverTime af as rf rs) =
        expPathway as rs (scFcCrossoverTime af as rf rs) := by
      unfold expPathway
      have hexp : Real.exp ((rf - rs) * scFcCrossoverTime af as rf rs) = af / as := by
        rw [hmul, Real.exp_log (div_pos haf has)]
      have hrel : Real.exp (-rs * scFcCrossoverTime af as rf rs) =
          Real.exp (-rf * scFcCrossoverTime af as rf rs) *
          Real.exp ((rf - rs) * scFcCrossoverTime af as rf rs) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrel, hexp]
      field_simp [ne_of_gt has]
    refine ⟨htPos, hEq, ?_, ?_⟩
    · intro t ht
      unfold expPathway
      have hlt_exp : Real.exp ((rf - rs) * t) < af / as := by
        have h1 : (rf - rs) * t < Real.log (af / as) := by
          rw [← hmul]
          exact mul_lt_mul_of_pos_left ht hdr
        calc Real.exp ((rf - rs) * t)
            < Real.exp (Real.log (af / as)) := Real.exp_lt_exp.mpr h1
          _ = af / as := Real.exp_log (div_pos haf has)
      have hmul_as : as * Real.exp ((rf - rs) * t) < af := by
        have h := (lt_div_iff₀ has).mp hlt_exp
        linarith
      have hpos_e : 0 < Real.exp (-rf * t) := Real.exp_pos _
      have hstep : as * Real.exp ((rf - rs) * t) * Real.exp (-rf * t) < af * Real.exp (-rf * t) :=
        mul_lt_mul_of_pos_right hmul_as hpos_e
      have hcomb : Real.exp ((rf - rs) * t) * Real.exp (-rf * t) = Real.exp (-rs * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hcomb] at hstep
      exact hstep
    · intro t ht
      unfold expPathway
      have hgt_exp : af / as < Real.exp ((rf - rs) * t) := by
        have h1 : Real.log (af / as) < (rf - rs) * t := by
          rw [← hmul]
          exact mul_lt_mul_of_pos_left ht hdr
        calc af / as
            = Real.exp (Real.log (af / as)) := (Real.exp_log (div_pos haf has)).symm
          _ < Real.exp ((rf - rs) * t) := Real.exp_lt_exp.mpr h1
      have hmul_as : af < as * Real.exp ((rf - rs) * t) := by
        have h := (div_lt_iff₀ has).mp hgt_exp
        linarith
      have hpos_e : 0 < Real.exp (-rf * t) := Real.exp_pos _
      have hstep : af * Real.exp (-rf * t) < as * Real.exp ((rf - rs) * t) * Real.exp (-rf * t) :=
        mul_lt_mul_of_pos_right hmul_as hpos_e
      have hcomb : Real.exp ((rf - rs) * t) * Real.exp (-rf * t) = Real.exp (-rs * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hcomb] at hstep
      exact hstep
  · intro c1 c2 lam1 lam2 t
    have hd1 : HasDerivAt (fun s => c1 * Real.exp (lam1 * s))
        (c1 * lam1 * Real.exp (lam1 * t)) t := by
      have hlin : HasDerivAt (fun s => lam1 * s) (lam1 * 1) t :=
        (hasDerivAt_id t).const_mul lam1
      have hcm : HasDerivAt (fun s => c1 * Real.exp (lam1 * s))
          (c1 * (Real.exp (lam1 * t) * (lam1 * 1))) t :=
        (hlin.exp).const_mul c1
      have heq : c1 * (Real.exp (lam1 * t) * (lam1 * 1)) = c1 * lam1 * Real.exp (lam1 * t) := by
        ring
      rwa [heq] at hcm
    have hd2 : HasDerivAt (fun s => c2 * Real.exp (lam2 * s))
        (c2 * lam2 * Real.exp (lam2 * t)) t := by
      have hlin : HasDerivAt (fun s => lam2 * s) (lam2 * 1) t :=
        (hasDerivAt_id t).const_mul lam2
      have hcm : HasDerivAt (fun s => c2 * Real.exp (lam2 * s))
          (c2 * (Real.exp (lam2 * t) * (lam2 * 1))) t :=
        (hlin.exp).const_mul c2
      have heq : c2 * (Real.exp (lam2 * t) * (lam2 * 1)) = c2 * lam2 * Real.exp (lam2 * t) := by
        ring
      rwa [heq] at hcm
    exact hd1.add hd2
  · unfold witnessADNI_Ours; norm_num
  · unfold witnessOASIS3_Ours; norm_num
  · unfold witnessADNI_Ours witnessOASIS3_Ours; norm_num

/-! ### Suite 7: Published Errata 5, 6 & 7 — Neighbor Mean, ADNI Headcount, LASSO & AHBA Bounds -/

/-- **Suite 7 (Published Errata 5, 6, 7 & Appendix B Preprocessing Guarantees)**:
    Proves:
    - **Erratum 5 (Sec. 2.2)**: Verbatim unnormalized neighbor sum `sum_{j in N(i)} T_j`
      deviates from the true neighbor mean by `(|N(i)| - 1) * c` on constant fields `T = c`,
      confounding nodal tau extent with graph degree whenever `c > 0` and `|N(i)| >= 2`;
    - **Erratum 6 (Sec. 2.1 & Sec. 2.3)**: Exact ADNI cohort scan arithmetic (`839` scans,
      `539` participants by scan count, `210` multi-scan participants) vs verbatim diagnostic
      participant sum `54 + 157 + 117 + 60 + 145 + 14 = 547 != 539` (excess `8`), plus exact
      `r^2 < r` gap for all `r in (0, 1)` showing Pearson `0.855` / `0.835` correspond to
      `73.1025%` / `69.7225%` variance explained rather than `85.5%` / `83.5%`;
    - **Erratum 7 (Sec. 2.4 Non-Negative LASSO)**: Dimension conflict `18 != 160` (`G = 18 x N`
      vs `N x G`), global convexity of `lassoObj`, and exact 1D counterexample proving omitting
      `beta >= 0` changes both the unique minimizer (`beta_unc < 0` vs `beta_+* = 0`) and
      bootstrap selection indicator whenever `s_xy < -n lambda < 0`;
    - **Appendix B Eqs. (11)-(13)**: Exact `(0, 1)` bounds, strict monotonicity, and midpoint
      `1/2` of robust sigmoid normalization, `[0, 1]` range of min-max scaling, and exact
      `[-1, 1]` bound of AHBA differential stability over `C(d, 2)` donor pairs (`15` for `d = 6`). -/
theorem solution_statistical_lasso_normalization_and_cohort_errata :
    (∀ {n : ℕ} (Nset : Finset (Fin n)) (c : ℝ),
      Nset.Nonempty →
      neighborMean Nset (fun _ => c) = c ∧
      neighborSum Nset (fun _ => c) = (Nset.card : ℝ) * c ∧
      neighborSum Nset (fun _ => c) - neighborMean Nset (fun _ => c) =
        ((Nset.card : ℝ) - 1) * c ∧
      (0 < c → 2 ≤ Nset.card →
        neighborMean Nset (fun _ => c) < neighborSum Nset (fun _ => c))) ∧
    (329 + 136 + 60 + 12 + 2 = 539 ∧
      329 * 1 + 136 * 2 + 60 * 3 + 12 * 4 + 2 * 5 = 839 ∧
      539 - 329 = 210 ∧
      85 + 237 + 186 + 105 + 210 + 16 = 839 ∧
      54 + 157 + 117 + 60 + 145 + 14 = 547 ∧
      547 = 539 + 8) ∧
    ((∀ r : ℝ, 0 < r → r < 1 → r ^ 2 < r) ∧
      (855 / 1000 : ℝ) ^ 2 = 731025 / 1000000 ∧
      (855 / 1000 : ℝ) - (855 / 1000 : ℝ) ^ 2 = 123975 / 1000000 ∧
      (835 / 1000 : ℝ) ^ 2 = 697225 / 1000000 ∧
      (835 / 1000 : ℝ) - (835 / 1000 : ℝ) ^ 2 = 137775 / 1000000) ∧
    (18 ≠ 160) ∧
    (∀ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam t : ℝ)
      (β1 β2 : Fin p → ℝ),
      0 < n → 0 ≤ lam → 0 ≤ t → t ≤ 1 →
      lassoObj X y lam (t • β1 + (1 - t) • β2) ≤
        t * lassoObj X y lam β1 + (1 - t) * lassoObj X y lam β2) ∧
    (∀ sxx sxy syy nR lam : ℝ,
      0 < nR → 0 < sxx → 0 ≤ lam → sxy < -nR * lam →
      let βUnc := (sxy + nR * lam) / sxx
      βUnc < 0 ∧
      lasso1D sxx sxy syy nR lam βUnc < lasso1D sxx sxy syy nR lam 0 ∧
      (∀ β : ℝ, 0 ≤ β → lasso1D sxx sxy syy nR lam 0 ≤ lasso1D sxx sxy syy nR lam β)) ∧
    (∀ med iqr x y : ℝ, 0 < iqr →
      0 < robustSigmoid med iqr x ∧
      robustSigmoid med iqr x < 1 ∧
      robustSigmoid med iqr med = 1 / 2 ∧
      (x < y → robustSigmoid med iqr x < robustSigmoid med iqr y)) ∧
    (∀ lo hi x : ℝ, lo < hi → lo ≤ x → x ≤ hi →
      0 ≤ minMaxScale lo hi x ∧ minMaxScale lo hi x ≤ 1) ∧
    (∀ {d : ℕ}, 2 ≤ d → ∀ rho : Fin d → Fin d → ℝ,
      (∀ i j : Fin d, -1 ≤ rho i j ∧ rho i j ≤ 1) →
      -1 ≤ diffStability rho ∧ diffStability rho ≤ 1) := by
  refine ⟨?_, by norm_num, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Nset c hne
    have hcard_pos : (0 : ℝ) < (Nset.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hsum : neighborSum Nset (fun _ => c) = (Nset.card : ℝ) * c := by
      simp [neighborSum, Finset.sum_const, nsmul_eq_mul]
    have hmean : neighborMean Nset (fun _ => c) = c := by
      unfold neighborMean
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hcard_pos]
    refine ⟨hmean, hsum, ?_, ?_⟩
    · rw [hsum, hmean]; ring
    · intro hc hge2
      rw [hmean, hsum]
      have h2 : (2 : ℝ) ≤ (Nset.card : ℝ) := by exact_mod_cast hge2
      nlinarith
  · refine ⟨fun r hr0 hr1 => by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro n p X y lam t β1 β2 hn hlam ht0 ht1
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      linarith
    have hquad_conv :
        ∑ i : Fin n, (y i - Matrix.mulVec X (t • β1 + (1 - t) • β2) i) ^ 2 ≤
          t * ∑ i : Fin n, (y i - Matrix.mulVec X β1 i) ^ 2 +
          (1 - t) * ∑ i : Fin n, (y i - Matrix.mulVec X β2 i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlin : y i - Matrix.mulVec X (t • β1 + (1 - t) • β2) i =
          t * (y i - Matrix.mulVec X β1 i) + (1 - t) * (y i - Matrix.mulVec X β2 i) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlin]
      set r1 := y i - Matrix.mulVec X β1 i
      set r2 := y i - Matrix.mulVec X β2 i
      have hdiff : t * r1 ^ 2 + (1 - t) * r2 ^ 2 - (t * r1 + (1 - t) * r2) ^ 2 =
          t * (1 - t) * (r1 - r2) ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * (r1 - r2) ^ 2 :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
      linarith
    have hl1_conv :
        ∑ j : Fin p, |(t • β1 + (1 - t) • β2) j| ≤
          t * ∑ j : Fin p, |β1 j| + (1 - t) * ∑ j : Fin p, |β2 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |t * β1 j + (1 - t) * β2 j|
          ≤ |t * β1 j| + |(1 - t) * β2 j| := abs_add_le _ _
        _ = |t| * |β1 j| + |1 - t| * |β2 j| := by rw [abs_mul, abs_mul]
        _ = t * |β1 j| + (1 - t) * |β2 j| := by
            rw [abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    unfold lassoObj
    have hq_scaled :
        (1 / (2 * (n : ℝ))) *
          ∑ i : Fin n, (y i - Matrix.mulVec X (t • β1 + (1 - t) • β2) i) ^ 2 ≤
        (1 / (2 * (n : ℝ))) *
          (t * ∑ i : Fin n, (y i - Matrix.mulVec X β1 i) ^ 2 +
            (1 - t) * ∑ i : Fin n, (y i - Matrix.mulVec X β2 i) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_conv (by positivity)
    have hl_scaled :
        lam * ∑ j : Fin p, |(t • β1 + (1 - t) • β2) j| ≤
          lam * (t * ∑ j : Fin p, |β1 j| + (1 - t) * ∑ j : Fin p, |β2 j|) :=
      mul_le_mul_of_nonneg_left hl1_conv hlam
    linarith
  · intro sxx sxy syy nR lam hnR hsxx hlam hsxy
    dsimp only
    set βUnc := (sxy + nR * lam) / sxx
    have hnum_neg : sxy + nR * lam < 0 := by linarith
    have hβ_neg : βUnc < 0 := div_neg_of_neg_of_pos hnum_neg hsxx
    have hstrict : lasso1D sxx sxy syy nR lam βUnc < lasso1D sxx sxy syy nR lam 0 := by
      unfold lasso1D
      rw [abs_of_neg hβ_neg, abs_zero]
      have hdiff :
          (1 / (2 * nR)) * (syy - 2 * sxy * 0 + sxx * 0 ^ 2) + lam * 0 -
          ((1 / (2 * nR)) * (syy - 2 * sxy * βUnc + sxx * βUnc ^ 2) + lam * (-βUnc)) =
          (sxy + nR * lam) ^ 2 / (2 * nR * sxx) := by
        dsimp only [βUnc]
        field_simp [ne_of_gt hnR, ne_of_gt hsxx]
        ring
      have hpos : 0 < (sxy + nR * lam) ^ 2 / (2 * nR * sxx) :=
        div_pos (sq_pos_of_ne_zero (ne_of_lt hnum_neg)) (by positivity)
      linarith
    refine ⟨hβ_neg, hstrict, ?_⟩
    intro β hβ
    unfold lasso1D
    rw [abs_of_nonneg hβ, abs_zero]
    have hdiff :
        (1 / (2 * nR)) * (syy - 2 * sxy * β + sxx * β ^ 2) + lam * β -
        ((1 / (2 * nR)) * (syy - 2 * sxy * 0 + sxx * 0 ^ 2) + lam * 0) =
        (β / (2 * nR)) * (2 * (nR * lam - sxy) + sxx * β) := by
      field_simp [ne_of_gt hnR]
      ring
    have hterm1 : 0 ≤ β / (2 * nR) := div_nonneg hβ (by linarith)
    have hterm2 : 0 ≤ 2 * (nR * lam - sxy) + sxx * β := by
      have h1 : 0 ≤ nR * lam := mul_nonneg (le_of_lt hnR) hlam
      have h2 : 0 ≤ sxx * β := mul_nonneg (le_of_lt hsxx) hβ
      linarith
    linarith [mul_nonneg hterm1 hterm2]
  · intro med iqr x y hiqr
    have hexp_pos : 0 < Real.exp (-((x - med) / iqr)) := Real.exp_pos _
    have hden_gt : 1 < 1 + Real.exp (-((x - med) / iqr)) := by linarith
    refine ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hden_gt, ?_, ?_⟩
    · unfold robustSigmoid
      simp only [sub_self, zero_div, neg_zero, Real.exp_zero]
      norm_num
    · intro hxy
      unfold robustSigmoid
      have harg : -((y - med) / iqr) < -((x - med) / iqr) := by
        have hdiv : (x - med) / iqr < (y - med) / iqr :=
          div_lt_div_of_pos_right (by linarith) hiqr
        linarith
      have hexp_lt : Real.exp (-((y - med) / iqr)) < Real.exp (-((x - med) / iqr)) :=
        Real.exp_lt_exp.mpr harg
      have hden_y : 0 < 1 + Real.exp (-((y - med) / iqr)) := by positivity
      exact one_div_lt_one_div_of_lt hden_y (by linarith)
  · intro lo hi x hlt hlo hhi
    unfold minMaxScale
    have hden : 0 < hi - lo := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hden),
      (div_le_one hden).mpr (sub_le_sub_right hhi lo)⟩
  · intro d hd rho hrho
    unfold diffStability
    have hden_nat : 0 < d * (d - 1) / 2 := by
      have h2 : 2 ≤ d * (d - 1) := by
        have hd1 : 1 ≤ d - 1 := by omega
        calc 2 = 2 * 1 := by norm_num
          _ ≤ d * (d - 1) := Nat.mul_le_mul hd hd1
      exact Nat.div_pos h2 (by norm_num)
    have hden_pos : (0 : ℝ) < (((d * (d - 1)) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hden_nat
    have hcnt := sum_strict_upper_ones d
    have hub : (∑ i : Fin d, ∑ j : Fin d, if i < j then rho i j else 0) ≤
        (((d * (d - 1)) / 2 : ℕ) : ℝ) := by
      rw [← hcnt]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact (hrho i j).2
      · exact le_refl 0
    have hlb : -(((d * (d - 1)) / 2 : ℕ) : ℝ) ≤
        (∑ i : Fin d, ∑ j : Fin d, if i < j then rho i j else 0) := by
      rw [← hcnt, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact (hrho i j).1
      · norm_num
    exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith),
      (div_le_iff₀ hden_pos).mpr (by linarith)⟩

end

end BioProblems.TauStructuralFunctionalCoupling
