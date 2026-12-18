import BioProblems.Statements.AlzheimerTauNetworkDiffusion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for Connectome Network Diffusion Modeling of Longitudinal Alzheimer's Tau PET Data

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
A. Schaefer, E. C. Mormino & E. Kuhl (2020),
*Network Diffusion Modeling Explains Longitudinal Tau PET Data*,
*Frontiers in Neuroscience* 14:566876, PMC7785976, PMID:33424532,
DOI:10.3389/fnins.2020.566876:

1. `solution_graph_laplacian_spectral_properties`
2. `solution_invariant_box_and_total_burden`
3. `solution_logistic_exact_and_clearance_blowup`
4. `solution_equilibria_linearized_and_global_lyapunov`
5. `solution_scale_invariance_and_connectome_vs_distance`
6. `solution_pet_scaling_least_squares_and_continuum_erratum1`
7. `solution_statistical_erratum3_and_cohort_audit`
-/

namespace BioProblems.AlzheimerTauNetworkDiffusion

noncomputable section

/-! ### Private Helper Lemmas for Graph Laplacians, Cuts, Entropic Identities & Statistics -/

/-- Entrywise action `(L x)_i = sum_j A_ij (x_i - x_j)` of the weighted graph Laplacian. -/
private lemma laplacian_mulVec_eq {n : ℕ} (G : WeightedGraph n) (x : Fin n → ℝ) (i : Fin n) :
    Matrix.mulVec (graphLaplacian G) x i = ∑ j : Fin n, G.A i j * (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct, graphLaplacian, Matrix.sub_apply, degreeMatrix,
    Matrix.diagonal_apply, nodeDegree]
  have hsplit : ∑ j : Fin n, ((if i = j then ∑ k : Fin n, G.A i k else 0) - G.A i j) * x j =
      (∑ j : Fin n, (if i = j then (∑ k : Fin n, G.A i k) * x j else 0)) -
      ∑ j : Fin n, G.A i j * x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The sum of all Laplacian fluxes vanishes identically: `sum_i (L x)_i = 0`. -/
private lemma laplacian_sum_mulVec_zero {n : ℕ} (G : WeightedGraph n) (x : Fin n → ℝ) :
    ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) x i = 0 := by
  have h1 : ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) x i =
      (∑ i : Fin n, ∑ j : Fin n, G.A i j * x i) -
      (∑ i : Fin n, ∑ j : Fin n, G.A i j * x j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [laplacian_mulVec_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, sub_eq_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.symm j i]

/-- Exact Dirichlet energy identity: `x^T L x = (1/2) sum_{i,j} A_ij (x_i - x_j)^2`. -/
private lemma laplacianQuadForm_eq_half_sum {n : ℕ} (G : WeightedGraph n) (x : Fin n → ℝ) :
    laplacianQuadForm G x = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.A i j * (x i - x j) ^ 2 := by
  have h1 : laplacianQuadForm G x = ∑ i : Fin n, ∑ j : Fin n, G.A i j * x i * (x i - x j) := by
    unfold laplacianQuadForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [laplacian_mulVec_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : laplacianQuadForm G x = ∑ i : Fin n, ∑ j : Fin n, G.A i j * x j * (x j - x i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm j i]
  have hadd : laplacianQuadForm G x + laplacianQuadForm G x =
      ∑ i : Fin n, ∑ j : Fin n, G.A i j * (x i - x j) ^ 2 := by
    conv_lhs => rw [h1]
    conv_lhs => arg 2; rw [← h1, h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- Positive semi-definiteness of the weighted graph Laplacian quadratic form. -/
private lemma laplacianQuadForm_nonneg {n : ℕ} (G : WeightedGraph n) (x : Fin n → ℝ) :
    0 ≤ laplacianQuadForm G x := by
  rw [laplacianQuadForm_eq_half_sum]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (G.nonneg i j) (sq_nonneg _)

/-- Exact entropic quotient identity for strictly nonzero nodal states `c`:
    `sum_i (L c)_i / c_i = -(1/2) sum_{i,j} A_ij (c_i - c_j)^2 / (c_i c_j)`. -/
private lemma laplacian_entropic_quotient_eq {n : ℕ} (G : WeightedGraph n) (c : Fin n → ℝ)
    (hc : ∀ i, c i ≠ 0) :
    ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) c i / c i =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.A i j * (c i - c j) ^ 2 / (c i * c j) := by
  have h1 : ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) c i / c i =
      ∑ i : Fin n, ∑ j : Fin n, G.A i j * (c i - c j) / c i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [laplacian_mulVec_eq, Finset.sum_div]
  have h2 : ∑ i : Fin n, Matrix.mulVec (graphLaplacian G) c i / c i =
      ∑ i : Fin n, ∑ j : Fin n, G.A i j * (c j - c i) / c j := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm j i]
  have hadd : (∑ i : Fin n, Matrix.mulVec (graphLaplacian G) c i / c i) +
      (∑ i : Fin n, Matrix.mulVec (graphLaplacian G) c i / c i) =
      -(∑ i : Fin n, ∑ j : Fin n, G.A i j * (c i - c j) ^ 2 / (c i * c j)) := by
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hc i
    have hj := hc j
    field_simp
    ring
  linarith

/-- Exact Laplacian shift under `c |-> 1 - c`: `(L (1 - c))_i = -(L c)_i`. -/
private lemma laplacian_one_sub {n : ℕ} (G : WeightedGraph n) (c : Fin n → ℝ) (i : Fin n) :
    Matrix.mulVec (graphLaplacian G) (fun j => 1 - c j) i =
      -Matrix.mulVec (graphLaplacian G) c i := by
  rw [laplacian_mulVec_eq, laplacian_mulVec_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Complete-graph Dirichlet sum equals `n` times the sum of squared deviations from the mean. -/
private lemma complete_dirichlet_eq_n_var {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, (x i - spatialMean x) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hL : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
      (n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2 := by
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
        (∑ i : Fin n, ∑ _j : Fin n, x i ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, x i * x j) +
        (∑ _i : Fin n, ∑ j : Fin n, x j ^ 2) := by
      have hsub : ∀ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
          (∑ _j : Fin n, x i ^ 2) - 2 * (∑ j : Fin n, x i * x j) + ∑ j : Fin n, x j ^ 2 := by
        intro i
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hexp]
    have hc1 : ∑ i : Fin n, ∑ _j : Fin n, x i ^ 2 = (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hc2 : ∑ _i : Fin n, ∑ j : Fin n, x j ^ 2 = (n : ℝ) * ∑ j : Fin n, x j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hc3 : ∑ i : Fin n, ∑ j : Fin n, x i * x j = (∑ i : Fin n, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hc1, hc2, hc3]
    ring
  have hR : (n : ℝ) * ∑ i : Fin n, (x i - spatialMean x) ^ 2 =
      (n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2 := by
    have hdev : ∑ i : Fin n, (x i - spatialMean x) ^ 2 =
        (∑ i : Fin n, x i ^ 2) - 2 * spatialMean x * (∑ i : Fin n, x i) +
        (n : ℝ) * (spatialMean x) ^ 2 := by
      have hterm : ∑ i : Fin n, (x i - spatialMean x) ^ 2 =
          (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, 2 * spatialMean x * x i) +
          (∑ _i : Fin n, (spatialMean x) ^ 2) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hdev, spatialMean]
    field_simp
    ring
  rw [hL, hR]

/-- Zero-sum property of the hemisphere bipartition contrast vector `hemiVec S`. -/
private lemma sum_hemiVec_zero {n : ℕ} (S : Finset (Fin n)) :
    ∑ i : Fin n, hemiVec S i = 0 := by
  have hsplit : ∑ i : Fin n, hemiVec S i =
      (∑ i ∈ S, hemiVec S i) + (∑ i ∈ Sᶜ, hemiVec S i) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hS : ∑ i ∈ S, hemiVec S i = (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) := by
    have hcongr : ∑ i ∈ S, hemiVec S i = ∑ _i ∈ S, ((n - S.card : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun i hi => by simp [hemiVec, hi]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hSc : ∑ i ∈ Sᶜ, hemiVec S i = ((n - S.card : ℕ) : ℝ) * (-(S.card : ℝ)) := by
    have hcongr : ∑ i ∈ Sᶜ, hemiVec S i = ∑ _i ∈ Sᶜ, (-(S.card : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hemiVec, hnot]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
  rw [hS, hSc]
  ring

/-- Exact squared Euclidean norm of the hemisphere contrast vector `hemiVec S`. -/
private lemma sum_hemiVec_sq {n : ℕ} (S : Finset (Fin n)) :
    ∑ i : Fin n, (hemiVec S i) ^ 2 = (n : ℝ) * (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) := by
  have hle : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) := Nat.cast_sub hle
  have hsplit : ∑ i : Fin n, (hemiVec S i) ^ 2 =
      (∑ i ∈ S, (hemiVec S i) ^ 2) + (∑ i ∈ Sᶜ, (hemiVec S i) ^ 2) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hS : ∑ i ∈ S, (hemiVec S i) ^ 2 = (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) ^ 2 := by
    have hcongr : ∑ i ∈ S, (hemiVec S i) ^ 2 = ∑ _i ∈ S, ((n - S.card : ℕ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp [hemiVec, hi]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hSc : ∑ i ∈ Sᶜ, (hemiVec S i) ^ 2 = ((n - S.card : ℕ) : ℝ) * (S.card : ℝ) ^ 2 := by
    have hcongr : ∑ i ∈ Sᶜ, (hemiVec S i) ^ 2 = ∑ _i ∈ Sᶜ, (-(S.card : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hemiVec, hnot]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
    ring
  rw [hS, hSc, hcast]
  ring

/-- Exact Dirichlet energy of the hemisphere contrast vector: `v^T L v = n^2 W(S, S^c)`. -/
private lemma laplacianQuadForm_hemiVec {n : ℕ} (G : WeightedGraph n) (S : Finset (Fin n)) :
    laplacianQuadForm G (hemiVec S) = (n : ℝ) ^ 2 * cutWeight G S := by
  have hle : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) := Nat.cast_sub hle
  rw [laplacianQuadForm_eq_half_sum]
  have houter : ∑ i : Fin n, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 =
      (∑ i ∈ S, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2) +
      (∑ i ∈ Sᶜ, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [houter]
  have h1 : ∑ i ∈ S, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 =
      (n : ℝ) ^ 2 * cutWeight G S := by
    have hinner : ∀ i ∈ S, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 =
        ∑ j ∈ Sᶜ, G.A i j * (n : ℝ) ^ 2 := by
      intro i hi
      rw [show (Finset.univ : Finset (Fin n)) = S ∪ Sᶜ from (Finset.union_compl S).symm,
        Finset.sum_union disjoint_compl_right]
      have hSS : ∑ j ∈ S, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp [hemiVec, hi, hj]
      rw [hSS, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjnot : j ∉ S := Finset.mem_compl.mp hj
      simp only [hemiVec, hi, hjnot, ↓reduceIte, hcast]
      ring
    rw [Finset.sum_congr rfl hinner, cutWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i ∈ Sᶜ, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 =
      (n : ℝ) ^ 2 * cutWeight G S := by
    have hinner : ∀ i ∈ Sᶜ, ∑ j : Fin n, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 =
        ∑ j ∈ S, G.A i j * (n : ℝ) ^ 2 := by
      intro i hi
      have hinot : i ∉ S := Finset.mem_compl.mp hi
      rw [show (Finset.univ : Finset (Fin n)) = S ∪ Sᶜ from (Finset.union_compl S).symm,
        Finset.sum_union disjoint_compl_right]
      have hScSc : ∑ j ∈ Sᶜ, G.A i j * (hemiVec S i - hemiVec S j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjnot : j ∉ S := Finset.mem_compl.mp hj
        simp [hemiVec, hinot, hjnot]
      rw [hScSc, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hemiVec, hinot, hj, ↓reduceIte, hcast]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, cutWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm j i]
    ring
  rw [h1, h2]
  ring

/-- Difference of Fisher `R`-to-`z` transforms as a single half-logarithm of cross-ratios. -/
private lemma fisherZ_sub_eq {r1 r2 : ℝ} (hr1a : -1 < r1) (hr1b : r1 < 1)
    (hr2a : -1 < r2) (hr2b : r2 < 1) :
    fisherZ r1 - fisherZ r2 =
      (1 / 2 : ℝ) * Real.log (((1 + r1) * (1 - r2)) / ((1 - r1) * (1 + r2))) := by
  have h1p : 0 < (1 + r1) / (1 - r1) := div_pos (by linarith) (by linarith)
  have h2p : 0 < (1 + r2) / (1 - r2) := div_pos (by linarith) (by linarith)
  unfold fisherZ
  rw [← mul_sub, ← Real.log_div h1p.ne' h2p.ne']
  congr 2
  have h1 : 1 - r1 ≠ 0 := by linarith
  have h2 : 1 - r2 ≠ 0 := by linarith
  have h3 : 1 + r2 ≠ 0 := by linarith
  field_simp

/-! ### Theorem Suite 1: Weighted Connectome Graph Laplacian & Published Erratum 2 (Eqs. 3-4) -/

/-- **Suite 1 (Eqs. 3-4, Sec. 2.3 & Published Erratum 2)**:
    For any symmetric nonnegative loopless weighted brain connectome `G` on `n` ROIs:
    1. `L = D - A` is symmetric (`L^T = L`);
    2. All row sums and column sums of `L` vanish identically;
    3. Constant vectors lie in `ker(L)` (`L (c * 1) = 0`);
    4. Exact Dirichlet edge quadratic form `x^T L x = (1/2) sum_{i,j} A_ij (x_i - x_j)^2`;
    5. `L` is positive semi-definite and `x^T L x = 0` iff `x` is constant across every positive-weight edge;
    6. Exact trace identity `tr(L) = sum_{i,j} A_ij` and max-degree Rayleigh bound
       `x^T L x <= 2 d_max ||x||^2`;
    7. **Published Erratum 2**: Eq. (3) (`D_ii = diag sum_{j != i} A_ij`) conflates scalar and
       matrix notation; moreover, for arbitrary `A`, `sum_j (D_offdiag - A)_ij = -A_ii`, so
       zero row-sum holds iff `A_ii = 0`, while Section 2.3's `A^dist_ij = 1 / d_ij` has
       `d_ii = 0` on the diagonal (requiring explicit `A^dist_ii := 0`). -/
theorem solution_graph_laplacian_spectral_properties {n : ℕ} (G : WeightedGraph n) :
    (graphLaplacian G).transpose = graphLaplacian G ∧
    ((∀ i : Fin n, ∑ j : Fin n, graphLaplacian G i j = 0) ∧
     (∀ j : Fin n, ∑ i : Fin n, graphLaplacian G i j = 0)) ∧
    (∀ c : ℝ, Matrix.mulVec (graphLaplacian G) (fun _ => c) = 0) ∧
    (∀ x : Fin n → ℝ,
      laplacianQuadForm G x = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.A i j * (x i - x j) ^ 2) ∧
    ((∀ x : Fin n → ℝ, 0 ≤ laplacianQuadForm G x) ∧
     (∀ x : Fin n → ℝ, laplacianQuadForm G x = 0 ↔ ∀ i j : Fin n, 0 < G.A i j → x i = x j)) ∧
    (Matrix.trace (graphLaplacian G) = ∑ i : Fin n, ∑ j : Fin n, G.A i j ∧
     ∀ (dMax : ℝ), (∀ i : Fin n, nodeDegree G i ≤ dMax) →
       ∀ x : Fin n → ℝ, laplacianQuadForm G x ≤ 2 * dMax * ∑ i : Fin n, (x i) ^ 2) ∧
    ((∀ (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
        ∑ j : Fin n, laplacianRawEq3 A i j = -A i i) ∧
     (∀ (pos : Fin n → Fin 3 → ℝ) (i : Fin n), euclidDistSq pos i i = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Symmetry
  · ext i j
    simp only [Matrix.transpose_apply, graphLaplacian, Matrix.sub_apply, degreeMatrix,
      Matrix.diagonal_apply]
    have hsym : G.A j i = G.A i j := G.symm j i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', hsym]
  -- 2. Zero row-sums and column-sums
  · constructor
    · intro i
      have hmul := laplacian_mulVec_eq G (fun _ => (1 : ℝ)) i
      have hsum : ∑ j : Fin n, graphLaplacian G i j =
          Matrix.mulVec (graphLaplacian G) (fun _ => (1 : ℝ)) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsum, hmul]
      simp
    · intro j
      have hmul := laplacian_mulVec_eq G (fun _ => (1 : ℝ)) j
      have hsum : ∑ i : Fin n, graphLaplacian G i j =
          ∑ i : Fin n, graphLaplacian G j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [graphLaplacian, Matrix.sub_apply, degreeMatrix, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h
          simp [h, h', G.symm i j]
      rw [hsum]
      have hsum2 : ∑ i : Fin n, graphLaplacian G j i =
          Matrix.mulVec (graphLaplacian G) (fun _ => (1 : ℝ)) j := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsum2, hmul]
      simp
  -- 3. Constant-vector kernel
  · intro c
    ext i
    rw [laplacian_mulVec_eq]
    simp
  -- 4. Dirichlet quadratic form
  · exact laplacianQuadForm_eq_half_sum G
  -- 5. Positive semi-definiteness & zero-energy characterization
  · refine ⟨laplacianQuadForm_nonneg G, fun x => ?_⟩
    rw [laplacianQuadForm_eq_half_sum]
    constructor
    · intro hzero i j hApos
      have hsum0 : ∑ a : Fin n, ∑ b : Fin n, G.A a b * (x a - x b) ^ 2 = 0 := by linarith
      have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (G.nonneg a b) (sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (G.nonneg i b) (sq_nonneg _)).mp houter j (Finset.mem_univ j)
      have hsq0 : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp hinner).resolve_left hApos.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro hconst
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, G.A i j * (x i - x j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rcases eq_or_lt_of_le (G.nonneg i j) with hA0 | hApos
        · rw [← hA0, zero_mul]
        · rw [hconst i j hApos, sub_self, sq, zero_mul, mul_zero]
      rw [hsum0, mul_zero]
  -- 6. Trace and max-degree Rayleigh bound
  · constructor
    · simp only [Matrix.trace, Matrix.diag, graphLaplacian, Matrix.sub_apply, degreeMatrix,
        Matrix.diagonal_apply, ↓reduceIte, nodeDegree, G.loopless, sub_zero]
    · intro dMax hdMax x
      rw [laplacianQuadForm_eq_half_sum]
      have hstep : ∑ i : Fin n, ∑ j : Fin n, G.A i j * (x i - x j) ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, G.A i j * (2 * (x i) ^ 2 + 2 * (x j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (G.nonneg i j)
        nlinarith [sq_nonneg (x i + x j)]
      have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, G.A i j * (2 * (x i) ^ 2 + 2 * (x j) ^ 2) =
          4 * ∑ i : Fin n, nodeDegree G i * (x i) ^ 2 := by
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, G.A i j * (2 * (x i) ^ 2 + 2 * (x j) ^ 2) =
            (∑ i : Fin n, ∑ j : Fin n, 2 * G.A i j * (x i) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, 2 * G.A i j * (x j) ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hsplit]
        have hp1 : ∑ i : Fin n, ∑ j : Fin n, 2 * G.A i j * (x i) ^ 2 =
            2 * ∑ i : Fin n, nodeDegree G i * (x i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [nodeDegree, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hp2 : ∑ i : Fin n, ∑ j : Fin n, 2 * G.A i j * (x j) ^ 2 =
            2 * ∑ i : Fin n, nodeDegree G i * (x i) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [nodeDegree, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [G.symm i j]
          ring
        rw [hp1, hp2]; ring
      have hdeg : ∑ i : Fin n, nodeDegree G i * (x i) ^ 2 ≤
          dMax * ∑ i : Fin n, (x i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (hdMax i) (sq_nonneg _)
      linarith
  -- 7. Published Erratum 2: Eq. (3) off-diagonal degree vs diagonal A_ii and Euclidean d_ii = 0
  · constructor
    · intro A i
      simp only [laplacianRawEq3, Matrix.sub_apply, degreeMatrixOffDiag, Matrix.diagonal_apply,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => A i j) (Finset.mem_univ i)
      linarith
    · intro pos i
      simp [euclidDistSq]

/-! ### Theorem Suite 2: `[0, 1]^N` Invariance, Total Tau-Burden & Spatial-Variance Penalty -/

/-- **Suite 2 (Eq. 2 & Sec. 2.6 Null Models 1 & 3)**:
    For any weighted brain connectome `G`, diffusion coefficient `kappa >= 0`, and arbitrary
    production/clearance rate `alpha in R`:
    1. Nagumo lower-face inward condition: `c in [0, 1]^n` and `c_i = 0` imply `F_i(c) >= 0`;
    2. Nagumo upper-face inward condition: `c in [0, 1]^n` and `c_i = 1` imply `F_i(c) <= 0`;
    3. Sharpness of `kappa >= 0`: if `kappa < 0` on any graph with an edge `A_ij > 0`, there
       exists `c in [0, 1]^n` with `c_i = 0` and `F_i(c) < 0` (violating non-negativity);
    4. Exact total tau-burden differential law: along any Eq. (2) trajectory `c`,
       `d/dt (sum_i c_i) = alpha sum_i c_i (1 - c_i)` (pure diffusion conserves total tau);
    5. Exact spatial mean-variance decomposition (for `0 < n`):
       `spatialMean (F(c)) = alpha * spatialMean c * (1 - spatialMean c) - alpha * spatialVar c`,
       proving that spatial heterogeneity strictly suppresses aggregate tau production relative
       to a homogenized brain (`<= alpha * cBar * (1 - cBar) <= alpha / 4` when `alpha >= 0`);
    6. Null Model 1 (pure diffusion, `alpha = 0`): exact mass conservation `dM/dt = 0` and
       exact `L^2` Lyapunov dissipation `d/dt ((1/2) sum c_i^2) = -kappa (c^T L c) <= 0`;
    7. Null Model 3 (static baseline, `kappa = 0, alpha = 0`): `F(c) = 0` identically. -/
theorem solution_invariant_box_and_total_burden {n : ℕ} (G : WeightedGraph n) :
    (∀ (κ α : ℝ) (c : Fin n → ℝ) (i : Fin n),
      0 ≤ κ → (∀ j, 0 ≤ c j ∧ c j ≤ 1) → c i = 0 → 0 ≤ fkppNetworkRHS G κ α c i) ∧
    (∀ (κ α : ℝ) (c : Fin n → ℝ) (i : Fin n),
      0 ≤ κ → (∀ j, 0 ≤ c j ∧ c j ≤ 1) → c i = 1 → fkppNetworkRHS G κ α c i ≤ 0) ∧
    (∀ (κ α : ℝ), κ < 0 → (∃ i j : Fin n, 0 < G.A i j) →
      ∃ (c : Fin n → ℝ) (i : Fin n),
        (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧ c i = 0 ∧ fkppNetworkRHS G κ α c i < 0) ∧
    (∀ (κ α t : ℝ) (c : ℝ → Fin n → ℝ),
      (∀ i, HasDerivAt (fun s => c s i) (fkppNetworkRHS G κ α (c t) i) t) →
      HasDerivAt (fun s => totalTauBurden (c s)) (α * ∑ i : Fin n, c t i * (1 - c t i)) t) ∧
    (0 < n → ∀ (κ α : ℝ) (c : Fin n → ℝ),
      spatialMean (fkppNetworkRHS G κ α c) =
        α * spatialMean c * (1 - spatialMean c) - α * spatialVar c ∧
      0 ≤ spatialVar c ∧
      (0 ≤ α → (∀ i, 0 ≤ c i ∧ c i ≤ 1) →
        0 ≤ spatialMean (fkppNetworkRHS G κ α c) ∧
        spatialMean (fkppNetworkRHS G κ α c) ≤ α * spatialMean c * (1 - spatialMean c) ∧
        α * spatialMean c * (1 - spatialMean c) ≤ α / 4)) ∧
    (∀ (κ t : ℝ) (c : ℝ → Fin n → ℝ), 0 ≤ κ →
      (∀ i, HasDerivAt (fun s => c s i) (fkppNetworkRHS G κ 0 (c t) i) t) →
      HasDerivAt (fun s => totalTauBurden (c s)) 0 t ∧
      HasDerivAt (fun s => l2Energy (c s)) (-κ * laplacianQuadForm G (c t)) t ∧
      -κ * laplacianQuadForm G (c t) ≤ 0) ∧
    (∀ c : Fin n → ℝ, fkppNetworkRHS G 0 0 c = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Lower boundary Nagumo condition
  · intro κ α c i hκ hc hi0
    unfold fkppNetworkRHS
    rw [laplacian_mulVec_eq, hi0]
    simp only [zero_sub, mul_neg, mul_zero, zero_mul, add_zero, Finset.sum_neg_distrib,
      neg_mul, neg_neg]
    exact mul_nonneg hκ (Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (hc j).1)
  -- 2. Upper boundary Nagumo condition
  · intro κ α c i hκ hc hi1
    unfold fkppNetworkRHS
    rw [laplacian_mulVec_eq, hi1]
    simp only [sub_self, mul_zero, add_zero, neg_mul]
    have hsum : 0 ≤ ∑ j : Fin n, G.A i j * (1 - c j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (by linarith [(hc j).2])
    nlinarith [mul_nonneg hκ hsum]
  -- 3. Necessity of kappa >= 0
  · intro κ α hκ ⟨i, j, hApos⟩
    have hij : i ≠ j := by
      intro heq; subst heq; linarith [G.loopless i]
    refine ⟨fun k => if k = j then 1 else 0, i, ?_, ?_, ?_⟩
    · intro k; dsimp only; split_ifs <;> norm_num
    · simp [hij]
    · unfold fkppNetworkRHS
      rw [laplacian_mulVec_eq]
      simp only [hij, ↓reduceIte, zero_sub, mul_zero, zero_mul, add_zero]
      have hterm : ∑ k : Fin n, G.A i k * -(if k = j then (1 : ℝ) else 0) = -G.A i j := by
        have hcongr : ∀ k : Fin n,
            G.A i k * -(if k = j then (1 : ℝ) else 0) = if k = j then -G.A i k else 0 := by
          intro k; split_ifs <;> ring
        simp_rw [hcongr]
        simp
      rw [hterm]
      nlinarith
  -- 4. Exact total tau-burden derivative
  · intro κ α t c hderiv
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => c s i) (A' := fun i => fkppNetworkRHS G κ α (c t) i) (x := t)
      (fun i _ => hderiv i)
    have hrhs : ∑ i : Fin n, fkppNetworkRHS G κ α (c t) i =
        α * ∑ i : Fin n, c t i * (1 - c t i) := by
      unfold fkppNetworkRHS
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, laplacian_sum_mulVec_zero, mul_zero,
        zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simpa [totalTauBurden, hrhs] using hsum
  -- 5. Exact spatial mean-variance decomposition & bounds
  · intro hn κ α c
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hvar_nonneg : 0 ≤ spatialVar c :=
      div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hnR.le
    have hmean_eq : spatialMean (fkppNetworkRHS G κ α c) =
        α * spatialMean c * (1 - spatialMean c) - α * spatialVar c := by
      have hsum_rhs : ∑ i : Fin n, fkppNetworkRHS G κ α c i =
          α * ∑ i : Fin n, c i * (1 - c i) := by
        unfold fkppNetworkRHS
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, laplacian_sum_mulVec_zero, mul_zero,
          zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hvar_id : ∑ i : Fin n, (c i - spatialMean c) ^ 2 =
          (∑ i : Fin n, (c i) ^ 2) - (n : ℝ) * (spatialMean c) ^ 2 := by
        have hcomp := complete_dirichlet_eq_n_var hn c
        have hdev : ∑ i : Fin n, (c i - spatialMean c) ^ 2 =
            (∑ i : Fin n, (c i) ^ 2) - 2 * spatialMean c * (∑ i : Fin n, c i) +
            (n : ℝ) * (spatialMean c) ^ 2 := by
          have ht : ∑ i : Fin n, (c i - spatialMean c) ^ 2 =
              (∑ i : Fin n, (c i) ^ 2) - (∑ i : Fin n, 2 * spatialMean c * c i) +
              ∑ _i : Fin n, (spatialMean c) ^ 2 := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [ht, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        have hsum_c : ∑ i : Fin n, c i = (n : ℝ) * spatialMean c := by
          unfold spatialMean
          field_simp [hnR.ne']
        rw [hdev, hsum_c]
        ring
      have hci : ∑ i : Fin n, c i * (1 - c i) =
          (∑ i : Fin n, c i) - ∑ i : Fin n, (c i) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hsum_c : ∑ i : Fin n, c i = (n : ℝ) * spatialMean c := by
        unfold spatialMean
        field_simp [hnR.ne']
      unfold spatialMean spatialVar
      rw [hsum_rhs, hci, hvar_id]
      have h1 : (∑ i : Fin n, c i) - ∑ i : Fin n, (c i) ^ 2 =
          (n : ℝ) * spatialMean c * (1 - spatialMean c) -
          ((∑ i : Fin n, (c i) ^ 2) - (n : ℝ) * (spatialMean c) ^ 2) := by
        rw [hsum_c]; ring
      rw [h1]
      unfold spatialMean
      field_simp [hnR.ne']
    refine ⟨hmean_eq, hvar_nonneg, fun hα hc => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have hsum_rhs : ∑ i : Fin n, fkppNetworkRHS G κ α c i =
          α * ∑ i : Fin n, c i * (1 - c i) := by
        unfold fkppNetworkRHS
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, laplacian_sum_mulVec_zero, mul_zero,
          zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      unfold spatialMean
      rw [hsum_rhs]
      exact div_nonneg (mul_nonneg hα (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hc i).1 (by linarith [(hc i).2]))) hnR.le
    · rw [hmean_eq]
      nlinarith [mul_nonneg hα hvar_nonneg]
    · have hq : spatialMean c * (1 - spatialMean c) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (spatialMean c - 1 / 2)]
      nlinarith
  -- 6. Null Model 1 (alpha = 0): mass conservation & L^2 Lyapunov dissipation
  · intro κ t c hκ hderiv
    refine ⟨?_, ?_, ?_⟩
    · have hsum := HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun i s => c s i) (A' := fun i => fkppNetworkRHS G κ 0 (c t) i) (x := t)
        (fun i _ => hderiv i)
      have hrhs : ∑ i : Fin n, fkppNetworkRHS G κ 0 (c t) i = 0 := by
        unfold fkppNetworkRHS
        simp only [zero_mul, add_zero, ← Finset.mul_sum, laplacian_sum_mulVec_zero, mul_zero]
      simpa [totalTauBurden, hrhs] using hsum
    · have hsq : ∀ i : Fin n,
          HasDerivAt (fun s => (c s i) ^ 2)
            (2 * c t i * fkppNetworkRHS G κ 0 (c t) i) t := by
        intro i
        have hp := (hderiv i).fun_pow 2
        simpa [pow_one] using hp
      have hsum := HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun i s => (c s i) ^ 2)
        (A' := fun i => 2 * c t i * fkppNetworkRHS G κ 0 (c t) i) (x := t)
        (fun i _ => hsq i)
      have hhalf := hsum.const_mul (1 / 2 : ℝ)
      have hrhs : (1 / 2 : ℝ) * ∑ i : Fin n, 2 * c t i * fkppNetworkRHS G κ 0 (c t) i =
          -κ * laplacianQuadForm G (c t) := by
        unfold fkppNetworkRHS laplacianQuadForm
        simp only [zero_mul, add_zero]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hrhs] at hhalf
      exact hhalf
    · nlinarith [mul_nonneg hκ (laplacianQuadForm_nonneg G (c t))]
  -- 7. Null Model 3 (static baseline)
  · intro c
    ext i
    simp [fkppNetworkRHS]

/-! ### Theorem Suite 3: Exact Logistic Dynamics, Inflection & `alpha < 0` Blow-Up Dichotomy -/

/-- **Suite 3 (Eq. 2, Secs. 2.6-2.7, 3.3, 3.5)**:
    Exact analysis of the closed-form logistic trajectory `u(t) = c0 / (c0 + (1 - c0) e^{-alpha t})`
    for both Null Model 2 (`kappa = 0`) and spatially uniform solutions of full Eq. (2):
    1. For `c0 in (0, 1)` and arbitrary `alpha`, `0 < u(t) < 1`, `u(0) = c0`,
       `u'(t) = alpha u(t) (1 - u(t))`, and `c_i(t) := u(t)` solves full `n`-node Eq. (2) for
       every graph `G` and diffusivity `kappa`;
    2. Pathological AD subgroup (`alpha > 0`, 21/46 subjects): `u` is strictly increasing,
       `u(t) -> 1` as `t -> +infty`, and `u(t_{1/2}) = 1/2` with peak rate `alpha / 4`;
    3. Clearance subgroup (`alpha < 0`, 25/46 subjects): `u` is strictly decreasing and
       `u(t) -> 0` as `t -> +infty`;
    4. Overshoot dichotomy (`c0 > 1`): when `alpha > 0`, `u(t)` exists globally on `[0, +infty)`
       with `1 < u(t) <= c0` and `u(t) -> 1`; when `alpha < 0`, `T_blow = (-1/alpha) ln(c0/(c0-1)) > 0`
       is an exact finite-time singularity (`denom(T_blow) = 0`, `denom(t) > 0` on `[0, T_blow)`,
       and `u(t) -> +infty` as `t -> T_blow^-`);
    5. Quantitative 15-year vs. 2-year horizon factors for cohort mean (`alpha = 21/100`) and
       Subject #12 (`alpha = 422/1000`). -/
theorem solution_logistic_exact_and_clearance_blowup :
    (∀ (α c0 t : ℝ), 0 < c0 → c0 < 1 →
      0 < logisticTau α c0 t ∧ logisticTau α c0 t < 1 ∧
      logisticTau α c0 0 = c0 ∧
      HasDerivAt (logisticTau α c0) (α * logisticTau α c0 t * (1 - logisticTau α c0 t)) t ∧
      ∀ {n : ℕ} (G : WeightedGraph n) (κ : ℝ) (i : Fin n),
        HasDerivAt (fun s => logisticTau α c0 s)
          (fkppNetworkRHS G κ α (fun _ => logisticTau α c0 t) i) t) ∧
    (∀ (α c0 : ℝ), 0 < α → 0 < c0 → c0 < 1 →
      StrictMono (logisticTau α c0) ∧
      Filter.Tendsto (logisticTau α c0) Filter.atTop (nhds 1) ∧
      logisticTau α c0 (halfSaturationTime α c0) = 1 / 2 ∧
      α * logisticTau α c0 (halfSaturationTime α c0) *
        (1 - logisticTau α c0 (halfSaturationTime α c0)) = α / 4) ∧
    (∀ (α c0 : ℝ), α < 0 → 0 < c0 → c0 < 1 →
      StrictAnti (logisticTau α c0) ∧
      Filter.Tendsto (logisticTau α c0) Filter.atTop (nhds 0)) ∧
    ((∀ (α c0 : ℝ), 0 < α → 1 < c0 →
        (∀ t : ℝ, 0 ≤ t → 1 ≤ logisticDenom α c0 t ∧
          1 < logisticTau α c0 t ∧ logisticTau α c0 t ≤ c0) ∧
        Filter.Tendsto (logisticTau α c0) Filter.atTop (nhds 1)) ∧
     (∀ (α c0 : ℝ), α < 0 → 1 < c0 →
        0 < clearanceBlowupTime α c0 ∧
        logisticDenom α c0 (clearanceBlowupTime α c0) = 0 ∧
        (∀ t : ℝ, t < clearanceBlowupTime α c0 → 0 < logisticDenom α c0 t) ∧
        Filter.Tendsto (logisticTau α c0)
          (nhdsWithin (clearanceBlowupTime α c0) (Set.Iio (clearanceBlowupTime α c0)))
          Filter.atTop)) ∧
    (15 * witnessCohortIntra.α = 63 / 20 ∧
     2 * witnessCohortIntra.α = 21 / 50 ∧
     15 * witnessSubject12Intra.α = 633 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. Exact ODE & uniform network solution on (0, 1)
  · intro α c0 t hc0 hc1
    have hexp : 0 < Real.exp (-α * t) := Real.exp_pos _
    have hden_pos : 0 < logisticDenom α c0 t := by
      unfold logisticDenom; nlinarith
    have hlt1 : logisticTau α c0 t < 1 := by
      unfold logisticTau
      rw [div_lt_one hden_pos]
      unfold logisticDenom
      nlinarith
    have hpos : 0 < logisticTau α c0 t := div_pos hc0 hden_pos
    have h0 : logisticTau α c0 0 = c0 := by
      simp [logisticTau, logisticDenom]
    have hderiv : HasDerivAt (logisticTau α c0)
        (α * logisticTau α c0 t * (1 - logisticTau α c0 t)) t := by
      have hlin : HasDerivAt (fun s => -α * s) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      have hexp_d : HasDerivAt (fun s => Real.exp (-α * s))
          (Real.exp (-α * t) * (-α)) t := hlin.exp
      have hden_d : HasDerivAt (fun s => logisticDenom α c0 s)
          ((1 - c0) * (Real.exp (-α * t) * (-α))) t :=
        (hexp_d.const_mul (1 - c0)).const_add c0
      have hq : HasDerivAt (fun s => c0 / logisticDenom α c0 s)
          ((0 * logisticDenom α c0 t - c0 * ((1 - c0) * (Real.exp (-α * t) * (-α)))) /
            (logisticDenom α c0 t) ^ 2) t :=
        (hasDerivAt_const t c0).fun_div hden_d hden_pos.ne'
      have hval : (0 * logisticDenom α c0 t - c0 * ((1 - c0) * (Real.exp (-α * t) * (-α)))) /
          (logisticDenom α c0 t) ^ 2 =
          α * logisticTau α c0 t * (1 - logisticTau α c0 t) := by
        unfold logisticTau
        have hdn : logisticDenom α c0 t ≠ 0 := hden_pos.ne'
        have hsub : logisticDenom α c0 t - c0 = (1 - c0) * Real.exp (-α * t) := by
          unfold logisticDenom; ring
        have h1 : 1 - c0 / logisticDenom α c0 t =
            (logisticDenom α c0 t - c0) / logisticDenom α c0 t := by
          rw [one_sub_div hdn]
        rw [h1, hsub]
        ring
      rw [hval] at hq
      exact hq
    refine ⟨hpos, hlt1, h0, hderiv, ?_⟩
    intro n G κ i
    have hL0 : Matrix.mulVec (graphLaplacian G) (fun _ => logisticTau α c0 t) i = 0 := by
      rw [laplacian_mulVec_eq]; simp
    have hrhs : fkppNetworkRHS G κ α (fun _ => logisticTau α c0 t) i =
        α * logisticTau α c0 t * (1 - logisticTau α c0 t) := by
      unfold fkppNetworkRHS; rw [hL0]; ring
    simpa [hrhs] using hderiv
  -- 2. Pathological AD regime (alpha > 0): strict increase, limit 1, inflection t_{1/2}
  · intro α c0 hα hc0 hc1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t1 t2 ht
      unfold logisticTau logisticDenom
      have hd1 : 0 < c0 + (1 - c0) * Real.exp (-α * t1) := by
        nlinarith [Real.exp_pos (-α * t1)]
      have hd2 : 0 < c0 + (1 - c0) * Real.exp (-α * t2) := by
        nlinarith [Real.exp_pos (-α * t2)]
      rw [div_lt_div_iff₀ hd1 hd2]
      have hexp_lt : Real.exp (-α * t2) < Real.exp (-α * t1) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hprod : 0 < c0 * (1 - c0) := mul_pos hc0 (by linarith)
      nlinarith
    · have hlin : Filter.Tendsto (fun t => -α * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      have hexp : Filter.Tendsto (fun t => Real.exp (-α * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hden : Filter.Tendsto (logisticDenom α c0) Filter.atTop (nhds c0) := by
        have h1 := (hexp.const_mul (1 - c0)).const_add c0
        have h2 : c0 + (1 - c0) * (0 : ℝ) = c0 := by ring
        rw [h2] at h1
        exact h1
      have hlim : Filter.Tendsto (fun t => c0 / logisticDenom α c0 t) Filter.atTop
          (nhds (c0 / c0)) := tendsto_const_nhds.div hden hc0.ne'
      rw [div_self hc0.ne'] at hlim
      exact hlim
    · unfold logisticTau logisticDenom halfSaturationTime
      have harg : -α * ((1 / α) * Real.log ((1 - c0) / c0)) = -Real.log ((1 - c0) / c0) := by
        have hne := hα.ne'
        field_simp [hne]
      rw [harg, Real.exp_neg, Real.exp_log (div_pos (by linarith) hc0)]
      have h1 : 1 - c0 ≠ 0 := by linarith
      field_simp [hc0.ne', h1]
      ring
    · have hhalf : logisticTau α c0 (halfSaturationTime α c0) = 1 / 2 := by
        unfold logisticTau logisticDenom halfSaturationTime
        have harg : -α * ((1 / α) * Real.log ((1 - c0) / c0)) = -Real.log ((1 - c0) / c0) := by
          have hne := hα.ne'
          field_simp [hne]
        rw [harg, Real.exp_neg, Real.exp_log (div_pos (by linarith) hc0)]
        have h1 : 1 - c0 ≠ 0 := by linarith
        field_simp [hc0.ne', h1]
        ring
      rw [hhalf]; ring
  -- 3. Clearance regime (alpha < 0): strict decrease & limit 0
  · intro α c0 hα hc0 hc1
    refine ⟨?_, ?_⟩
    · intro t1 t2 ht
      unfold logisticTau logisticDenom
      have hd1 : 0 < c0 + (1 - c0) * Real.exp (-α * t1) := by
        nlinarith [Real.exp_pos (-α * t1)]
      have hd2 : 0 < c0 + (1 - c0) * Real.exp (-α * t2) := by
        nlinarith [Real.exp_pos (-α * t2)]
      rw [div_lt_div_iff₀ hd2 hd1]
      have hexp_lt : Real.exp (-α * t1) < Real.exp (-α * t2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hprod : 0 < c0 * (1 - c0) := mul_pos hc0 (by linarith)
      nlinarith
    · have hlin : Filter.Tendsto (fun t => -α * t) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id
      have hexp : Filter.Tendsto (fun t => Real.exp (-α * t)) Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp hlin
      have hden : Filter.Tendsto (logisticDenom α c0) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop c0
          (Filter.Tendsto.const_mul_atTop (by linarith) hexp)
      exact tendsto_const_nhds.div_atTop hden
  -- 4. Overshoot dichotomy (c0 > 1): global stability (alpha > 0) vs finite-time blow-up (alpha < 0)
  · constructor
    · intro α c0 hα hc0
      refine ⟨fun t ht => ?_, ?_⟩
      · have hexp_le : Real.exp (-α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
        have hden_ge : 1 ≤ logisticDenom α c0 t := by
          unfold logisticDenom; nlinarith
        have hden_lt : logisticDenom α c0 t < c0 := by
          unfold logisticDenom; nlinarith
        have hden_pos : 0 < logisticDenom α c0 t := by linarith
        refine ⟨hden_ge, ?_, ?_⟩
        · unfold logisticTau
          exact (one_lt_div hden_pos).mpr hden_lt
        · unfold logisticTau
          exact (div_le_iff₀ hden_pos).mpr (by nlinarith)
      · have hlin : Filter.Tendsto (fun t => -α * t) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
        have hexp : Filter.Tendsto (fun t => Real.exp (-α * t)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp hlin
        have hden : Filter.Tendsto (logisticDenom α c0) Filter.atTop (nhds c0) := by
          have h1 := (hexp.const_mul (1 - c0)).const_add c0
          have h2 : c0 + (1 - c0) * (0 : ℝ) = c0 := by ring
          rw [h2] at h1
          exact h1
        have hc0_ne : c0 ≠ 0 := by linarith
        have hlim : Filter.Tendsto (fun t => c0 / logisticDenom α c0 t) Filter.atTop
            (nhds (c0 / c0)) := tendsto_const_nhds.div hden hc0_ne
        rw [div_self hc0_ne] at hlim
        exact hlim
    · intro α c0 hα hc0
      have hrat_gt1 : 1 < c0 / (c0 - 1) := (one_lt_div (by linarith)).mpr (by linarith)
      have hlog_pos : 0 < Real.log (c0 / (c0 - 1)) := Real.log_pos hrat_gt1
      have hT_pos : 0 < clearanceBlowupTime α c0 := by
        unfold clearanceBlowupTime
        exact mul_pos (div_pos_of_neg_of_neg (by norm_num) hα) hlog_pos
      have hden_T : logisticDenom α c0 (clearanceBlowupTime α c0) = 0 := by
        unfold logisticDenom clearanceBlowupTime
        have harg : -α * ((-1 / α) * Real.log (c0 / (c0 - 1))) = Real.log (c0 / (c0 - 1)) := by
          have hne := hα.ne'
          field_simp [hne]
        rw [harg, Real.exp_log (by linarith)]
        have hne : c0 - 1 ≠ 0 := by linarith
        field_simp
        ring
      have hden_pos : ∀ t : ℝ, t < clearanceBlowupTime α c0 → 0 < logisticDenom α c0 t := by
        intro t ht
        unfold logisticDenom
        have harg_lt : -α * t < Real.log (c0 / (c0 - 1)) := by
          have hmul : -α * t < -α * clearanceBlowupTime α c0 := by nlinarith
          have harg : -α * clearanceBlowupTime α c0 = Real.log (c0 / (c0 - 1)) := by
            unfold clearanceBlowupTime
            have hne := hα.ne'
            field_simp [hne]
          linarith
        have hexp_lt : Real.exp (-α * t) < c0 / (c0 - 1) := by
          simpa [Real.exp_log (show (0 : ℝ) < c0 / (c0 - 1) by linarith)] using
            Real.exp_lt_exp.mpr harg_lt
        have hprod : (c0 - 1) * Real.exp (-α * t) < c0 :=
          (lt_div_iff₀' (show (0 : ℝ) < c0 - 1 by linarith)).mp hexp_lt
        linarith
      refine ⟨hT_pos, hden_T, hden_pos, ?_⟩
      have hcont : Continuous (logisticDenom α c0) := by
        unfold logisticDenom
        fun_prop
      have htend_den : Filter.Tendsto (logisticDenom α c0)
          (nhdsWithin (clearanceBlowupTime α c0) (Set.Iio (clearanceBlowupTime α c0)))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hct := (hcont.tendsto (clearanceBlowupTime α c0)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (clearanceBlowupTime α c0)))
          rwa [hden_T] at hct
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact hden_pos t ht
      have hinv : Filter.Tendsto (fun t => (logisticDenom α c0 t)⁻¹)
          (nhdsWithin (clearanceBlowupTime α c0) (Set.Iio (clearanceBlowupTime α c0)))
          Filter.atTop := tendsto_inv_nhdsGT_zero.comp htend_den
      have hmul := Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < c0 by linarith) hinv
      exact hmul.congr fun t => (div_eq_mul_inv c0 (logisticDenom α c0 t)).symm
  -- 5. Quantitative 15-year vs. 2-year horizon factors
  · unfold witnessCohortIntra witnessSubject12Intra
    norm_num

/-! ### Theorem Suite 4: Equilibria, Linearized Stability & Global Nonlinear Entropic Lyapunov -/

/-- **Suite 4 (Eq. 2)**:
    Complete local and global nonlinear stability theory of the connectome network Fisher-KPP ODE:
    1. Both `0` (healthy) and `1` (saturated Alzheimer end-state) are exact equilibria of Eq. (2);
    2. Exact spectral shift of the Jacobians `J_0 = -kappa L + alpha I` and `J_1 = -kappa L - alpha I`:
       every Laplacian eigenpair `(v, lam)` (`v != 0`) satisfies `lam >= 0`, `J_0 v = (alpha - kappa lam) v`,
       `J_1 v = (-alpha - kappa lam) v`, and for the uniform mode `1`, `J_0 1 = alpha 1`, `J_1 1 = -alpha 1`;
    3. Exact stability exchange bifurcation at `alpha = 0`:
       for `alpha > 0`, `J_1` is strictly negative definite (`x^T J_1 x <= -alpha ||x||^2 < 0`)
       while `1^T J_0 1 = n alpha > 0` (`0` is unstable for all `kappa >= 0`);
       for `alpha < 0`, `J_0` is strictly negative definite (`x^T J_0 x <= alpha ||x||^2 < 0`)
       while `1^T J_1 1 = -n alpha > 0` (`1` is unstable);
    4. **Global nonlinear entropic Lyapunov functional for saturation (`alpha > 0`)**:
       `V_sat(c) = sum_i (-ln c_i)` satisfies `V_sat(c) >= 0` on `(0, 1]^n`, `V_sat(c) = 0 iff c = 1`,
       exact time derivative along Eq. (2)
       `dV_sat/dt = -(kappa/2) sum_{i,j} A_ij (c_i - c_j)^2 / (c_i c_j) - alpha sum_i (1 - c_i) <= 0`,
       and sharp exponential decay bound `dV_sat/dt <= -alpha delta V_sat(c)` whenever `c_i >= delta > 0`;
    5. **Global nonlinear entropic Lyapunov functional for clearance (`alpha < 0`)**:
       `V_clr(c) = sum_i (-ln(1 - c_i))` satisfies `V_clr(c) >= 0` on `[0, 1)^n`, `V_clr(c) = 0 iff c = 0`,
       exact time derivative along Eq. (2)
       `dV_clr/dt = -(kappa/2) sum_{i,j} A_ij (c_i - c_j)^2 / ((1 - c_i)(1 - c_j)) + alpha sum_i c_i <= 0`,
       and sharp exponential clearance bound `dV_clr/dt <= alpha delta V_clr(c)` whenever `c_i <= 1 - delta`. -/
theorem solution_equilibria_linearized_and_global_lyapunov {n : ℕ} (G : WeightedGraph n) :
    (∀ (κ α : ℝ),
      fkppNetworkRHS G κ α (fun _ => 0) = 0 ∧
      fkppNetworkRHS G κ α (fun _ => 1) = 0) ∧
    (∀ (κ α lam : ℝ) (v : Fin n → ℝ),
      Matrix.mulVec (graphLaplacian G) v = lam • v →
      Matrix.mulVec (jacAtZero G κ α) v = (α - κ * lam) • v ∧
      Matrix.mulVec (jacAtOne G κ α) v = (-α - κ * lam) • v ∧
      (v ≠ 0 → 0 ≤ lam)) ∧
    (∀ (κ α : ℝ), 0 ≤ κ →
      (0 < α →
        (∀ x : Fin n → ℝ, x ≠ 0 → matQuadForm (jacAtOne G κ α) x ≤ -α * ∑ i, (x i) ^ 2 ∧
          matQuadForm (jacAtOne G κ α) x < 0) ∧
        (0 < n → matQuadForm (jacAtZero G κ α) (fun _ => 1) = (n : ℝ) * α ∧
          0 < matQuadForm (jacAtZero G κ α) (fun _ => 1))) ∧
      (α < 0 →
        (∀ x : Fin n → ℝ, x ≠ 0 → matQuadForm (jacAtZero G κ α) x ≤ α * ∑ i, (x i) ^ 2 ∧
          matQuadForm (jacAtZero G κ α) x < 0) ∧
        (0 < n → matQuadForm (jacAtOne G κ α) (fun _ => 1) = -(n : ℝ) * α ∧
          0 < matQuadForm (jacAtOne G κ α) (fun _ => 1)))) ∧
    (∀ (κ α δ t : ℝ) (c : ℝ → Fin n → ℝ),
      0 ≤ κ → 0 < α → 0 < δ →
      (∀ i, δ ≤ c t i ∧ c t i ≤ 1) →
      (∀ i, HasDerivAt (fun s => c s i) (fkppNetworkRHS G κ α (c t) i) t) →
      0 ≤ lyapSat (c t) ∧
      (lyapSat (c t) = 0 ↔ c t = fun _ => 1) ∧
      HasDerivAt (fun s => lyapSat (c s))
        (-(κ / 2) * (∑ i : Fin n, ∑ j : Fin n, G.A i j * (c t i - c t j) ^ 2 / (c t i * c t j)) -
          α * ∑ i : Fin n, (1 - c t i)) t ∧
      -(κ / 2) * (∑ i : Fin n, ∑ j : Fin n, G.A i j * (c t i - c t j) ^ 2 / (c t i * c t j)) -
        α * ∑ i : Fin n, (1 - c t i) ≤ -α * δ * lyapSat (c t)) ∧
    (∀ (κ α δ t : ℝ) (c : ℝ → Fin n → ℝ),
      0 ≤ κ → α < 0 → 0 < δ →
      (∀ i, 0 ≤ c t i ∧ c t i ≤ 1 - δ) →
      (∀ i, HasDerivAt (fun s => c s i) (fkppNetworkRHS G κ α (c t) i) t) →
      0 ≤ lyapClear (c t) ∧
      (lyapClear (c t) = 0 ↔ c t = 0) ∧
      HasDerivAt (fun s => lyapClear (c s))
        (-(κ / 2) * (∑ i : Fin n, ∑ j : Fin n,
            G.A i j * (c t i - c t j) ^ 2 / ((1 - c t i) * (1 - c t j))) +
          α * ∑ i : Fin n, c t i) t ∧
      -(κ / 2) * (∑ i : Fin n, ∑ j : Fin n,
          G.A i j * (c t i - c t j) ^ 2 / ((1 - c t i) * (1 - c t j))) +
        α * ∑ i : Fin n, c t i ≤ α * δ * lyapClear (c t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. Uniform equilibria 0 and 1
  · intro κ α
    constructor
    · ext i; unfold fkppNetworkRHS; rw [laplacian_mulVec_eq]; simp
    · ext i; unfold fkppNetworkRHS; rw [laplacian_mulVec_eq]; simp
  -- 2. Eigenpair shift & nonnegativity of Laplacian eigenvalues
  · intro κ α lam v hv
    refine ⟨?_, ?_, ?_⟩
    · ext i
      simp only [jacAtZero, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
      ring
    · ext i
      simp only [jacAtOne, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
      ring
    · intro hvne
      have hsq_pos : 0 < ∑ i : Fin n, (v i) ^ 2 := by
        have hex : ∃ i : Fin n, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hvne (funext hall)
        rcases hex with ⟨i0, hi0⟩
        have hpos : 0 < (v i0) ^ 2 := sq_pos_of_ne_zero hi0
        have hle : (v i0) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i0)
        linarith
      have hq : laplacianQuadForm G v = lam * ∑ i : Fin n, (v i) ^ 2 := by
        unfold laplacianQuadForm
        rw [hv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      have hnn := laplacianQuadForm_nonneg G v
      rw [hq] at hnn
      nlinarith
  -- 3. Stability exchange bifurcation at alpha = 0
  · intro κ α hκ
    have hqZero : ∀ x : Fin n → ℝ,
        matQuadForm (jacAtZero G κ α) x = -κ * laplacianQuadForm G x + α * ∑ i, (x i) ^ 2 := by
      intro x
      unfold matQuadForm laplacianQuadForm jacAtZero
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hqOne : ∀ x : Fin n → ℝ,
        matQuadForm (jacAtOne G κ α) x = -κ * laplacianQuadForm G x - α * ∑ i, (x i) ^ 2 := by
      intro x
      unfold matQuadForm laplacianQuadForm jacAtOne
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hq1_lap : laplacianQuadForm G (fun _ => (1 : ℝ)) = 0 := by
      rw [laplacianQuadForm_eq_half_sum]; simp
    have hsum1 : ∑ _i : Fin n, ((1 : ℝ)) ^ 2 = (n : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hxsq_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i : Fin n, (x i) ^ 2 := by
      intro x hx
      have hex : ∃ i : Fin n, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      rcases hex with ⟨i0, hi0⟩
      linarith [sq_pos_of_ne_zero hi0,
        Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i0)]
    constructor
    · intro hα
      refine ⟨fun x hx => ?_, fun hn => ?_⟩
      · rw [hqOne]
        have h1 := mul_nonneg hκ (laplacianQuadForm_nonneg G x)
        have h2 := hxsq_pos x hx
        exact ⟨by linarith, by nlinarith⟩
      · rw [hqZero, hq1_lap, hsum1]
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        exact ⟨by ring, by nlinarith⟩
    · intro hα
      refine ⟨fun x hx => ?_, fun hn => ?_⟩
      · rw [hqZero]
        have h1 := mul_nonneg hκ (laplacianQuadForm_nonneg G x)
        have h2 := hxsq_pos x hx
        exact ⟨by linarith, by nlinarith⟩
      · rw [hqOne, hq1_lap, hsum1]
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        exact ⟨by ring, by nlinarith⟩
  -- 4. Global nonlinear entropic Lyapunov functional for saturation (alpha > 0)
  · intro κ α δ t c hκ hα hδ hc hderiv
    have hc_pos : ∀ i, 0 < c t i := fun i => lt_of_lt_of_le hδ (hc i).1
    have hneg_log_nn : ∀ i, 0 ≤ -Real.log (c t i) := fun i =>
      neg_nonneg.mpr (Real.log_nonpos (hc_pos i).le (hc i).2)
    have hV_nn : 0 ≤ lyapSat (c t) := Finset.sum_nonneg fun i _ => hneg_log_nn i
    have hV_zero : lyapSat (c t) = 0 ↔ c t = fun _ => 1 := by
      constructor
      · intro h0
        ext i
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hneg_log_nn j).mp h0 i
          (Finset.mem_univ i)
        have hlog0 : Real.log (c t i) = 0 := by linarith
        have hexp := congr_arg Real.exp hlog0
        rw [Real.exp_log (hc_pos i), Real.exp_zero] at hexp
        exact hexp
      · intro h1; rw [h1]; simp [lyapSat]
    have hterm_deriv : ∀ i : Fin n,
        HasDerivAt (fun s => -Real.log (c s i))
          (-(fkppNetworkRHS G κ α (c t) i / c t i)) t := fun i =>
      ((hderiv i).log (hc_pos i).ne').neg
    have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => -Real.log (c s i))
      (A' := fun i => -(fkppNetworkRHS G κ α (c t) i / c t i)) (x := t)
      (fun i _ => hterm_deriv i)
    have hrhs_eq : ∑ i : Fin n, -(fkppNetworkRHS G κ α (c t) i / c t i) =
        -(κ / 2) * (∑ i : Fin n, ∑ j : Fin n, G.A i j * (c t i - c t j) ^ 2 / (c t i * c t j)) -
        α * ∑ i : Fin n, (1 - c t i) := by
      have hsplit : ∑ i : Fin n, -(fkppNetworkRHS G κ α (c t) i / c t i) =
          κ * (∑ i : Fin n, Matrix.mulVec (graphLaplacian G) (c t) i / c t i) -
          α * ∑ i : Fin n, (1 - c t i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold fkppNetworkRHS
        have hne := (hc_pos i).ne'
        field_simp
        ring
      rw [hsplit, laplacian_entropic_quotient_eq G (c t) (fun i => (hc_pos i).ne')]
      ring
    have hdiss_le : -(κ / 2) *
          (∑ i : Fin n, ∑ j : Fin n, G.A i j * (c t i - c t j) ^ 2 / (c t i * c t j)) -
        α * ∑ i : Fin n, (1 - c t i) ≤ -α * δ * lyapSat (c t) := by
      have hdiff_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          G.A i j * (c t i - c t j) ^ 2 / (c t i * c t j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          div_nonneg (mul_nonneg (G.nonneg i j) (sq_nonneg _))
            (mul_pos (hc_pos i) (hc_pos j)).le
      have hlog_bound : δ * lyapSat (c t) ≤ ∑ i : Fin n, (1 - c t i) := by
        unfold lyapSat
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hinv_pos : 0 < (c t i)⁻¹ := inv_pos.mpr (hc_pos i)
        have h1 := Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv] at h1
        have h2 : c t i * (-Real.log (c t i)) ≤ 1 - c t i := by
          have hmul := mul_le_mul_of_nonneg_left h1 (hc_pos i).le
          have hne := (hc_pos i).ne'
          have hsimp : c t i * ((c t i)⁻¹ - 1) = 1 - c t i := by field_simp
          linarith
        have h3 : δ * (-Real.log (c t i)) ≤ c t i * (-Real.log (c t i)) :=
          mul_le_mul_of_nonneg_right (hc i).1 (hneg_log_nn i)
        linarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ κ / 2 by linarith) hdiff_nn]
    exact ⟨hV_nn, hV_zero, by simpa [lyapSat, hrhs_eq] using hsum_deriv, hdiss_le⟩
  -- 5. Global nonlinear entropic Lyapunov functional for clearance (alpha < 0)
  · intro κ α δ t c hκ hα hδ hc hderiv
    have hy_pos : ∀ i, 0 < 1 - c t i := fun i => by linarith [(hc i).2]
    have hy_le1 : ∀ i, 1 - c t i ≤ 1 := fun i => by linarith [(hc i).1]
    have hneg_log_nn : ∀ i, 0 ≤ -Real.log (1 - c t i) := fun i =>
      neg_nonneg.mpr (Real.log_nonpos (hy_pos i).le (hy_le1 i))
    have hW_nn : 0 ≤ lyapClear (c t) := Finset.sum_nonneg fun i _ => hneg_log_nn i
    have hW_zero : lyapClear (c t) = 0 ↔ c t = 0 := by
      constructor
      · intro h0
        ext i
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hneg_log_nn j).mp h0 i
          (Finset.mem_univ i)
        have hlog0 : Real.log (1 - c t i) = 0 := by linarith
        have hexp := congr_arg Real.exp hlog0
        rw [Real.exp_log (hy_pos i), Real.exp_zero] at hexp
        simp only [Pi.zero_apply]
        linarith
      · intro h0; rw [h0]; simp [lyapClear]
    have hterm_deriv : ∀ i : Fin n,
        HasDerivAt (fun s => -Real.log (1 - c s i))
          (fkppNetworkRHS G κ α (c t) i / (1 - c t i)) t := by
      intro i
      have h1 : HasDerivAt (fun s => 1 - c s i) (0 - fkppNetworkRHS G κ α (c t) i) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub (hderiv i)
      have h2 := (h1.log (hy_pos i).ne').fun_neg
      have hsimp : -((0 - fkppNetworkRHS G κ α (c t) i) / (1 - c t i)) =
          fkppNetworkRHS G κ α (c t) i / (1 - c t i) := by ring
      rw [hsimp] at h2
      exact h2
    have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => -Real.log (1 - c s i))
      (A' := fun i => fkppNetworkRHS G κ α (c t) i / (1 - c t i)) (x := t)
      (fun i _ => hterm_deriv i)
    have hrhs_eq : ∑ i : Fin n, fkppNetworkRHS G κ α (c t) i / (1 - c t i) =
        -(κ / 2) * (∑ i : Fin n, ∑ j : Fin n,
            G.A i j * (c t i - c t j) ^ 2 / ((1 - c t i) * (1 - c t j))) +
        α * ∑ i : Fin n, c t i := by
      set y : Fin n → ℝ := fun i => 1 - c t i
      have hsplit : ∑ i : Fin n, fkppNetworkRHS G κ α (c t) i / (1 - c t i) =
          κ * (∑ i : Fin n, Matrix.mulVec (graphLaplacian G) y i / y i) +
          α * ∑ i : Fin n, c t i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold fkppNetworkRHS
        have hLy : Matrix.mulVec (graphLaplacian G) y i =
            -Matrix.mulVec (graphLaplacian G) (c t) i := laplacian_one_sub G (c t) i
        have hne : 1 - c t i ≠ 0 := (hy_pos i).ne'
        simp only [y] at hLy ⊢
        rw [hLy]
        field_simp
      rw [hsplit, laplacian_entropic_quotient_eq G y (fun i => (hy_pos i).ne')]
      have hsq_eq : ∑ i : Fin n, ∑ j : Fin n, G.A i j * (y i - y j) ^ 2 / (y i * y j) =
          ∑ i : Fin n, ∑ j : Fin n,
            G.A i j * (c t i - c t j) ^ 2 / ((1 - c t i) * (1 - c t j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [y]
        ring
      rw [hsq_eq]
      ring
    have hdiss_le : -(κ / 2) * (∑ i : Fin n, ∑ j : Fin n,
            G.A i j * (c t i - c t j) ^ 2 / ((1 - c t i) * (1 - c t j))) +
        α * ∑ i : Fin n, c t i ≤ α * δ * lyapClear (c t) := by
      have hdiff_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          G.A i j * (c t i - c t j) ^ 2 / ((1 - c t i) * (1 - c t j)) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          div_nonneg (mul_nonneg (G.nonneg i j) (sq_nonneg _))
            (mul_pos (hy_pos i) (hy_pos j)).le
      have hlog_bound : δ * lyapClear (c t) ≤ ∑ i : Fin n, c t i := by
        unfold lyapClear
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hinv_pos : 0 < (1 - c t i)⁻¹ := inv_pos.mpr (hy_pos i)
        have h1 := Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv] at h1
        have h2 : (1 - c t i) * (-Real.log (1 - c t i)) ≤ c t i := by
          have hmul := mul_le_mul_of_nonneg_left h1 (hy_pos i).le
          have hne := (hy_pos i).ne'
          have hsimp : (1 - c t i) * ((1 - c t i)⁻¹ - 1) = c t i := by field_simp; ring
          linarith
        have h3 : δ * (-Real.log (1 - c t i)) ≤ (1 - c t i) * (-Real.log (1 - c t i)) :=
          mul_le_mul_of_nonneg_right (by linarith [(hc i).2]) (hneg_log_nn i)
        linarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ κ / 2 by linarith) hdiff_nn]
    exact ⟨hW_nn, hW_zero, by simpa [lyapClear, hrhs_eq] using hsum_deriv, hdiss_le⟩

/-! ### Theorem Suite 5: Scale-Invariance & Intracellular vs. Extracellular Mixing Dichotomy -/

/-- **Suite 5 (Secs. 2.3-2.4, 3.3, 3.5, Figs. 2, 8-11)**:
    Explains analytically both the `34x` cohort / `19x` Subject #12 diffusivity ratio
    `kappa^con / kappa^dist` and the 15-year spatial-heterogeneity divergence between the sparse
    connectome and complete distance-weighted graphs:
    1. Exact `(A, kappa)` scale-invariance: scaling `A |-> s A` (`s > 0`) leaves Eq. (2)
       identical iff `kappa |-> kappa / s`, so entry-wise max-normalization does not identify `kappa`;
    2. Max-normalization (`A_ij <= 1`) degree and trace upper bounds (`D_ii <= n - 1`, `tr(L) <= n(n - 1)`);
    3. Complete distance-weighted extracellular spectral mixing lower bound: if `A_ij >= wMin` for
       all `i != j`, then `D_ii >= (n - 1) wMin` and `x^T L x >= wMin * n * sum_i (x_i - xBar)^2`,
       enforcing Fiedler lower bound `lambda_2(L^dist) >= n wMin`;
    4. Modular two-hemisphere connectome cut Rayleigh identity: for any nontrivial bipartition `S`,
       the zero-sum hemisphere contrast vector `hemiVec S` has exact Rayleigh quotient
       `v^T L v / ||v||^2 = n W(S, S^c) / (|S| |S^c|)` (so sparse inter-hemispheric connectivity
       preserves asymmetric, staggered regional spread over 15 years);
    5. Concrete 4-node max-normalized network witness (`witnessModular4` vs `witnessDistance4`):
       exact hemisphere Rayleigh quotient is `1/10` for the modular connectome versus `2` for the
       distance-weighted graph (`20x` mixing slowdown at equal max edge weight `1`!). -/
theorem solution_scale_invariance_and_connectome_vs_distance :
    (∀ {n : ℕ} (G : WeightedGraph n) (s κ α : ℝ) (hs : 0 < s) (c : Fin n → ℝ),
      graphLaplacian (scaleGraph G s hs.le) = s • graphLaplacian G ∧
      fkppNetworkRHS (scaleGraph G s hs.le) (κ / s) α c = fkppNetworkRHS G κ α c) ∧
    (∀ {n : ℕ} (G : WeightedGraph n), 1 ≤ n → (∀ i j : Fin n, G.A i j ≤ 1) →
      (∀ i : Fin n, nodeDegree G i ≤ (n : ℝ) - 1) ∧
      Matrix.trace (graphLaplacian G) ≤ (n : ℝ) * ((n : ℝ) - 1)) ∧
    (∀ {n : ℕ} (G : WeightedGraph n) (wMin : ℝ), 0 < n → 0 ≤ wMin →
      (∀ i j : Fin n, i ≠ j → wMin ≤ G.A i j) →
      (∀ i : Fin n, ((n : ℝ) - 1) * wMin ≤ nodeDegree G i) ∧
      (∀ x : Fin n → ℝ,
        wMin * (n : ℝ) * ∑ i : Fin n, (x i - spatialMean x) ^ 2 ≤ laplacianQuadForm G x)) ∧
    (∀ {n : ℕ} (G : WeightedGraph n) (S : Finset (Fin n)),
      0 < S.card → S.card < n →
      ∑ i : Fin n, hemiVec S i = 0 ∧
      ∑ i : Fin n, (hemiVec S i) ^ 2 = (n : ℝ) * (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) ∧
      laplacianQuadForm G (hemiVec S) = (n : ℝ) ^ 2 * cutWeight G S ∧
      laplacianQuadForm G (hemiVec S) / (∑ i : Fin n, (hemiVec S i) ^ 2) =
        (n : ℝ) * cutWeight G S / ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ))) ∧
    (laplacianQuadForm witnessModular4 (hemiVec leftHemi4) /
        (∑ i : Fin 4, (hemiVec leftHemi4 i) ^ 2) = 1 / 10 ∧
     laplacianQuadForm witnessDistance4 (hemiVec leftHemi4) /
        (∑ i : Fin 4, (hemiVec leftHemi4 i) ^ 2) = 2 ∧
     (laplacianQuadForm witnessDistance4 (hemiVec leftHemi4) /
        (∑ i : Fin 4, (hemiVec leftHemi4 i) ^ 2)) /
      (laplacianQuadForm witnessModular4 (hemiVec leftHemi4) /
        (∑ i : Fin 4, (hemiVec leftHemi4 i) ^ 2)) = 20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. Scale invariance
  · intro n G s κ α hs c
    have hL : graphLaplacian (scaleGraph G s hs.le) = s • graphLaplacian G := by
      ext i j
      simp only [graphLaplacian, scaleGraph, degreeMatrix, nodeDegree, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      split_ifs <;> ring
    refine ⟨hL, ?_⟩
    ext i
    unfold fkppNetworkRHS
    rw [hL, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hsne := hs.ne'
    field_simp
  -- 2. Max-normalization degree & trace upper bounds
  · intro n G hn hA1
    have hdeg : ∀ i : Fin n, nodeDegree G i ≤ (n : ℝ) - 1 := by
      intro i
      unfold nodeDegree
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), G.loopless i, zero_add]
      have hle : ∑ j ∈ Finset.univ.erase i, G.A i j ≤
          ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hA1 i j
      have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hle
      rwa [Nat.cast_sub hn, Nat.cast_one] at hle
    refine ⟨hdeg, ?_⟩
    have htr : Matrix.trace (graphLaplacian G) = ∑ i : Fin n, nodeDegree G i := by
      simp only [Matrix.trace, Matrix.diag, graphLaplacian, Matrix.sub_apply, degreeMatrix,
        Matrix.diagonal_apply, ↓reduceIte, G.loopless, sub_zero]
    rw [htr]
    calc ∑ i : Fin n, nodeDegree G i
        ≤ ∑ _i : Fin n, ((n : ℝ) - 1) := Finset.sum_le_sum fun i _ => hdeg i
      _ = (n : ℝ) * ((n : ℝ) - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  -- 3. Complete distance-weighted extracellular spectral lower bound
  · intro n G wMin hn hwMin hA
    have hn1 : 1 ≤ n := hn
    constructor
    · intro i
      unfold nodeDegree
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), G.loopless i, zero_add]
      have hge : ∑ _j ∈ Finset.univ.erase i, wMin ≤ ∑ j ∈ Finset.univ.erase i, G.A i j :=
        Finset.sum_le_sum fun j hj => hA i j (Ne.symm (Finset.ne_of_mem_erase hj))
      have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hge
      rwa [Nat.cast_sub hn1, Nat.cast_one] at hge
    · intro x
      rw [laplacianQuadForm_eq_half_sum, mul_assoc, ← complete_dirichlet_eq_n_var hn x]
      have hsum_le : wMin * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, G.A i j * (x i - x j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · exact mul_le_mul_of_nonneg_right (hA i j hij) (sq_nonneg _)
      linarith
  -- 4. Two-hemisphere modular connectome Rayleigh quotient
  · intro n G S hSpos hSlt
    have hsum0 := sum_hemiVec_zero S
    have hnorm := sum_hemiVec_sq S
    have hquad := laplacianQuadForm_hemiVec G S
    refine ⟨hsum0, hnorm, hquad, ?_⟩
    rw [hquad, hnorm]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSc_ne : ((n - S.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  -- 5. Concrete 4-node witness: modular Rayleigh = 1/10 vs distance Rayleigh = 2 (20x gap)
  · have hcard : leftHemi4.card = 2 := by decide
    have hnorm4 : ∑ i : Fin 4, (hemiVec leftHemi4 i) ^ 2 = 16 := by
      rw [sum_hemiVec_sq leftHemi4, hcard]; norm_num
    have hcut_mod : cutWeight witnessModular4 leftHemi4 = 1 / 10 := nonvacuous.2.2.2.2.1
    have hcut_dist : cutWeight witnessDistance4 leftHemi4 = 2 := nonvacuous.2.2.2.2.2.1
    have hq_mod : laplacianQuadForm witnessModular4 (hemiVec leftHemi4) = 8 / 5 := by
      rw [laplacianQuadForm_hemiVec, hcut_mod]; norm_num
    have hq_dist : laplacianQuadForm witnessDistance4 (hemiVec leftHemi4) = 32 := by
      rw [laplacianQuadForm_hemiVec, hcut_dist]; norm_num
    rw [hnorm4, hq_mod, hq_dist]
    norm_num

/-! ### Theorem Suite 6: PET Scaling, Least-Squares Objective (Eq. 5) & Continuum PDE Erratum 1 -/

/-- **Suite 6 (Eqs. 1 & 5, Secs. 2.4-2.6 & Published Erratum 1)**:
    1. Piecewise thresholded PET SUVR normalization (`tau_th = 1.1`, Sec. 2.5): maps
       `{cRaw < 1.1} union [cMin, cMax]` into `[0, 1]`, maps `cMin |-> 0` and `cMax |-> 1`,
       is strictly increasing on `[cMin, cMax]`, and naive affine scaling at `0` produces strictly
       negative leakage `-cMin / (cMax - cMin) < 0`;
    2. Least-squares objective Eq. (5): non-negative for `beta > 0`, vanishes iff exact match
       `cSim = cPet`, satisfies exact homogeneity `err(beta) = beta * err(1)` proving strict
       `beta`-invariance of global minimizers despite unspecified `beta` in Sec. 2.5;
    3. Exact logit-space convexity & unique closed-form global minimizer `alpha*` for Null Model 2
       (`kappa = 0`) via exact square completion;
    4. Nested null-model residual error monotonicity (`err_full <= err_{kappa=0} <= err_static`
       and `err_full <= err_{alpha=0} <= err_static`) plus verification of all empirical Section 3.4
       residual inequalities (`2.3861 < 2.4618 < 2.7269 < 4.2912 < 4.3736 < 4.5624`);
    5. Continuum Fisher-KPP PDE (Eq. 1) minimal traveling-wave speed `2 sqrt(alpha e^T D e)`
       and **Published Erratum 1**: Eq. (1) writes total/material derivative `dc/dt` instead of
       partial derivative `partial c / partial t`, differing by the convective drift `v . grad c`
       on deforming/atrophying brain tissue (agreeing iff `v . grad c = 0`). -/
theorem solution_pet_scaling_least_squares_and_continuum_erratum1 :
    (∀ (cMin cMax : ℝ), (11 / 10 : ℝ) ≤ cMin → cMin < cMax →
      petScale (11 / 10) cMin cMax cMin = 0 ∧
      petScale (11 / 10) cMin cMax cMax = 1 ∧
      (∀ cRaw : ℝ, cRaw < 11 / 10 ∨ (cMin ≤ cRaw ∧ cRaw ≤ cMax) →
        0 ≤ petScale (11 / 10) cMin cMax cRaw ∧ petScale (11 / 10) cMin cMax cRaw ≤ 1) ∧
      (∀ x y : ℝ, cMin ≤ x → x < y →
        petScale (11 / 10) cMin cMax x < petScale (11 / 10) cMin cMax y) ∧
      petAffineRaw cMin cMax 0 < 0) ∧
    (∀ {nRoi nVisit : ℕ} (β : ℝ) (cSim cSim₂ cPet : Fin nRoi → Fin nVisit → ℝ), 0 < β →
      0 ≤ leastSquaresErr β cSim cPet ∧
      (leastSquaresErr β cSim cPet = 0 ↔ ∀ i t, cSim i t = cPet i t) ∧
      leastSquaresErr β cSim cPet = β * leastSquaresErr 1 cSim cPet ∧
      (leastSquaresErr β cSim cPet ≤ leastSquaresErr β cSim₂ cPet ↔
        leastSquaresErr 1 cSim cPet ≤ leastSquaresErr 1 cSim₂ cPet)) ∧
    (∀ {nRoi nVisit : ℕ} (β : ℝ) (y0 : Fin nRoi → ℝ) (yPet : Fin nRoi → Fin nVisit → ℝ)
        (times : Fin nVisit → ℝ) (α : ℝ),
      0 < β → 0 < (∑ _i : Fin nRoi, ∑ t : Fin nVisit, (times t) ^ 2) →
      logitLeastSquaresErr β y0 yPet times α =
        logitLeastSquaresErr β y0 yPet times (logitAlphaOpt y0 yPet times) +
        β * (∑ _i : Fin nRoi, ∑ t : Fin nVisit, (times t) ^ 2) *
          (α - logitAlphaOpt y0 yPet times) ^ 2 ∧
      logitLeastSquaresErr β y0 yPet times (logitAlphaOpt y0 yPet times) ≤
        logitLeastSquaresErr β y0 yPet times α ∧
      (α ≠ logitAlphaOpt y0 yPet times →
        logitLeastSquaresErr β y0 yPet times (logitAlphaOpt y0 yPet times) <
          logitLeastSquaresErr β y0 yPet times α)) ∧
    ((∀ (E : ℝ → ℝ → ℝ) (κs αs α0 κ0 : ℝ),
        (∀ κ α, E κs αs ≤ E κ α) →
        (∀ α, E 0 α0 ≤ E 0 α) →
        (∀ κ, E κ0 0 ≤ E κ 0) →
        E κs αs ≤ E 0 α0 ∧ E 0 α0 ≤ E 0 0 ∧ E κs αs ≤ E κ0 0 ∧ E κ0 0 ≤ E 0 0) ∧
     ((23861 / 10000 : ℝ) < 24618 / 10000 ∧ (24618 / 10000 : ℝ) < 27269 / 10000 ∧
      (27269 / 10000 : ℝ) < 42912 / 10000 ∧ (42912 / 10000 : ℝ) < 43736 / 10000 ∧
      (43736 / 10000 : ℝ) < 45624 / 10000)) ∧
    ((∀ (α d : ℝ) (e : Fin 3 → ℝ), 0 < α → 0 < d → (∑ k : Fin 3, (e k) ^ 2 = 1) →
        continuumFKPPMinSpeed α (d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) e = 2 * Real.sqrt (α * d) ∧
        0 < continuumFKPPMinSpeed α (d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) e) ∧
     (∀ (dcdt : ℝ) (v gradC : Fin 3 → ℝ),
        materialTimeDeriv dcdt v gradC - dcdt = ∑ k : Fin 3, v k * gradC k ∧
        (materialTimeDeriv dcdt v gradC = dcdt ↔ ∑ k : Fin 3, v k * gradC k = 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. PET SUVR scaling
  · intro cMin cMax hcMin hlt
    have hdiff : 0 < cMax - cMin := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold petScale
      have hnot : ¬ cMin < 11 / 10 := by linarith
      simp [hnot]
    · unfold petScale
      have hnot : ¬ cMax < 11 / 10 := by linarith
      simp [hnot, div_self hdiff.ne']
    · intro cRaw hcRaw
      unfold petScale
      rcases hcRaw with hlt_th | ⟨hge, hle⟩
      · simp [hlt_th]
      · have hnot : ¬ cRaw < 11 / 10 := by linarith
        simp only [hnot, ↓reduceIte]
        exact ⟨div_nonneg (by linarith) hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩
    · intro x y hx hxy
      unfold petScale
      have hxnot : ¬ x < 11 / 10 := by linarith
      have hynot : ¬ y < 11 / 10 := by linarith
      simp only [hxnot, hynot, ↓reduceIte]
      exact (div_lt_div_iff_of_pos_right hdiff).mpr (by linarith)
    · unfold petAffineRaw
      exact div_neg_of_neg_of_pos (by linarith) hdiff
  -- 2. Least-squares objective Eq. (5) properties
  · intro nRoi nVisit β cSim cSim₂ cPet hβ
    have hhom : ∀ c : Fin nRoi → Fin nVisit → ℝ,
        leastSquaresErr β c cPet = β * leastSquaresErr 1 c cPet := by
      intro c
      unfold leastSquaresErr
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    have hnn : 0 ≤ leastSquaresErr β cSim cPet :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg hβ.le (sq_nonneg _)
    refine ⟨hnn, ?_, hhom cSim, ?_⟩
    · constructor
      · intro h0 i t
        have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => mul_nonneg hβ.le (sq_nonneg _)).mp h0 i (Finset.mem_univ i)
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          mul_nonneg hβ.le (sq_nonneg _)).mp houter t (Finset.mem_univ t)
        have hsq0 := (mul_eq_zero.mp hinner).resolve_left hβ.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro heq
        unfold leastSquaresErr
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
        rw [heq i t, sub_self, sq, zero_mul, mul_zero]
    · rw [hhom cSim, hhom cSim₂]
      exact mul_le_mul_iff_right₀ hβ
  -- 3. Logit-space exact square completion & unique closed-form minimizer for kappa = 0
  · intro nRoi nVisit β y0 yPet times α hβ hSpos
    set S : ℝ := ∑ _i : Fin nRoi, ∑ t : Fin nVisit, (times t) ^ 2
    set N : ℝ := ∑ i : Fin nRoi, ∑ t : Fin nVisit, times t * (yPet i t - y0 i)
    set αOpt : ℝ := logitAlphaOpt y0 yPet times
    have hαOpt_def : αOpt = N / S := rfl
    have hcross : ∑ i : Fin nRoi, ∑ t : Fin nVisit,
        times t * (y0 i + αOpt * times t - yPet i t) = 0 := by
      have hsplit : ∑ i : Fin nRoi, ∑ t : Fin nVisit,
          times t * (y0 i + αOpt * times t - yPet i t) = αOpt * S - N := by
        simp only [S, N]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      rw [hsplit, hαOpt_def]
      field_simp [hSpos.ne']
      ring
    have hcomp : logitLeastSquaresErr β y0 yPet times α =
        logitLeastSquaresErr β y0 yPet times αOpt + β * S * (α - αOpt) ^ 2 := by
      unfold logitLeastSquaresErr
      have hdiff : ∑ i : Fin nRoi, ∑ t : Fin nVisit, β * (y0 i + α * times t - yPet i t) ^ 2 =
          (∑ i : Fin nRoi, ∑ t : Fin nVisit, β * (y0 i + αOpt * times t - yPet i t) ^ 2) +
          2 * β * (α - αOpt) * (∑ i : Fin nRoi, ∑ t : Fin nVisit,
            times t * (y0 i + αOpt * times t - yPet i t)) +
          β * (α - αOpt) ^ 2 * S := by
        simp only [S]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      rw [hdiff, hcross]
      ring
    refine ⟨hcomp, ?_, ?_⟩
    · rw [hcomp]
      have hnn : 0 ≤ β * S * (α - αOpt) ^ 2 :=
        mul_nonneg (mul_pos hβ hSpos).le (sq_nonneg _)
      linarith
    · intro hne
      rw [hcomp]
      have hpos : 0 < β * S * (α - αOpt) ^ 2 :=
        mul_pos (mul_pos hβ hSpos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
  -- 4. Nested model error hierarchy & empirical Section 3.4 verification
  · constructor
    · intro E κs αs α0 κ0 hfull hα0 hκ0
      exact ⟨hfull 0 α0, hα0 0, hfull κ0 0, hκ0 0⟩
    · norm_num
  -- 5. Continuum Fisher-KPP minimal wave speed & Published Erratum 1
  · constructor
    · intro α d e hα hd he
      have hq : quadForm3 (d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) e = d := by
        unfold quadForm3
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Fin.sum_univ_three, Fin.isValue] at he ⊢
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
        nlinarith
      unfold continuumFKPPMinSpeed
      rw [hq]
      exact ⟨rfl, mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hα hd))⟩
    · intro dcdt v gradC
      unfold materialTimeDeriv
      exact ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ### Theorem Suite 7: Published Erratum 3 (Fisher R-to-z Audit) & ADNI Cohort Diagnostics -/

/-- **Suite 7 (Secs. 3.3-3.5 & Published Erratum 3)**:
    Rigorous formal audit of Section 3.4's Fisher `R`-to-`z` statistical test and empirical ADNI
    cohort parameters:
    1. Exact rational-logarithm Fisher `R`-to-`z` differences for Section 3.4's correlations:
       - extracellular (`0.9756`) vs. pure production (`0.9740`): `(1/2) ln(64207 / 60207)`;
       - intracellular (`0.9752`) vs. pure production (`0.9740`): `(1/2) ln(10699 / 10199)`;
       - extracellular (`0.9756`) vs. intracellular (`0.9752`): `(1/2) ln(153109 / 150609)`;
    2. Elementary sharp bounds via `ln x <= x - 1`:
       `0 < z(0.9756) - z(0.9740) <= 2000 / 60207` and
       `0 < z(0.9752) - z(0.9740) <= 250 / 10199`;
    3. **Published Erratum 3 (Sample-Size Impossibility & Verbatim Threshold Contradiction)**:
       - Across the `21`-subject `alpha > 0` cohort (`n <= 21 * 66 * 3 = 4158`), two-sample Fisher
         `Z^2 < (1.96)^2` (`|Z| < 1.96`) for BOTH extracellular and intracellular vs. pure
         production (genuinely not significant at 5%);
       - Even across the entire `46`-subject 4-scan ceiling (`n <= 46 * 66 * 4 = 12144`),
         `Z^2 < 3^2 = 9` (`|Z| < 3 < 3.035`), proving standard two-sample Fisher `R`-to-`z`
         CANNOT produce the printed `p_R = 0.0012`;
       - Verbatim threshold contradiction: `p_R = 0.0012` satisfies `p_R <= p_err` against all
         reported significant p-values (`0.0051, 0.002, 0.0015, 0.0012`) in the same paragraph,
         contradicting the textual statement not significantly lower;
    4. ADNI cohort & Subject #12 parameter diagnostics: cohort partition `21 + 25 = 46`,
       amyloid-positive fraction `16 / 21 > 3 / 4`, intracellular diffusivity overdispersion
       `kappa - sigma = -9/100 < 0` (`CV = 43/34 > 1`, heavy right-skewness under `kappa >= 0`),
       and diffusivity compensation ratios `34` (cohort) and `19` (Subject #12). -/
theorem solution_statistical_erratum3_and_cohort_audit :
    (fisherZ (9756 / 10000) - fisherZ (9740 / 10000) = (1 / 2 : ℝ) * Real.log (64207 / 60207) ∧
     fisherZ (9752 / 10000) - fisherZ (9740 / 10000) = (1 / 2 : ℝ) * Real.log (10699 / 10199) ∧
     fisherZ (9756 / 10000) - fisherZ (9752 / 10000) = (1 / 2 : ℝ) * Real.log (153109 / 150609)) ∧
    ((0 < fisherZ (9756 / 10000) - fisherZ (9740 / 10000) ∧
      fisherZ (9756 / 10000) - fisherZ (9740 / 10000) ≤ 2000 / 60207) ∧
     (0 < fisherZ (9752 / 10000) - fisherZ (9740 / 10000) ∧
      fisherZ (9752 / 10000) - fisherZ (9740 / 10000) ≤ 250 / 10199)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 21 * 66 * 3 →
      fisherZStatSq (9756 / 10000) (9740 / 10000) n < (196 / 100 : ℝ) ^ 2 ∧
      fisherZStatSq (9752 / 10000) (9740 / 10000) n < (12 / 10 : ℝ) ^ 2) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 46 * 66 * 4 →
      fisherZStatSq (9756 / 10000) (9740 / 10000) n < (3 : ℝ) ^ 2 ∧
      fisherZStatSq (9752 / 10000) (9740 / 10000) n < (196 / 100 : ℝ) ^ 2) ∧
    ((12 / 10000 : ℝ) < 5 / 100 ∧
     (12 / 10000 : ℝ) ≤ 12 / 10000 ∧
     (12 / 10000 : ℝ) < 15 / 10000 ∧
     (12 / 10000 : ℝ) < 20 / 10000 ∧
     (12 / 10000 : ℝ) < 51 / 10000) ∧
    (21 + 25 = 46 ∧
     (3 / 4 : ℝ) < 16 / 21 ∧
     witnessCohortIntra.κ - (43 / 100 : ℝ) = -(9 / 100) ∧
     (1 : ℝ) < (43 / 100 : ℝ) / witnessCohortIntra.κ ∧
     witnessCohortIntra.κ / witnessCohortExtra.κ = 34 ∧
     witnessSubject12Intra.κ / witnessSubject12Extra.κ = 19) := by
  have hdiff1 : fisherZ (9756 / 10000) - fisherZ (9740 / 10000) =
      (1 / 2 : ℝ) * Real.log (64207 / 60207) := by
    rw [fisherZ_sub_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hdiff2 : fisherZ (9752 / 10000) - fisherZ (9740 / 10000) =
      (1 / 2 : ℝ) * Real.log (10699 / 10199) := by
    rw [fisherZ_sub_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hdiff3 : fisherZ (9756 / 10000) - fisherZ (9752 / 10000) =
      (1 / 2 : ℝ) * Real.log (153109 / 150609) := by
    rw [fisherZ_sub_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hpos1 : 0 < fisherZ (9756 / 10000) - fisherZ (9740 / 10000) := by
    rw [hdiff1]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hub1 : fisherZ (9756 / 10000) - fisherZ (9740 / 10000) ≤ 2000 / 60207 := by
    rw [hdiff1]
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64207 / 60207 by norm_num)
    linarith
  have hpos2 : 0 < fisherZ (9752 / 10000) - fisherZ (9740 / 10000) := by
    rw [hdiff2]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hub2 : fisherZ (9752 / 10000) - fisherZ (9740 / 10000) ≤ 250 / 10199 := by
    rw [hdiff2]
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10699 / 10199 by norm_num)
    linarith
  have hsq1 : (fisherZ (9756 / 10000) - fisherZ (9740 / 10000)) ^ 2 ≤ (2000 / 60207 : ℝ) ^ 2 := by
    nlinarith
  have hsq2 : (fisherZ (9752 / 10000) - fisherZ (9740 / 10000)) ^ 2 ≤ (250 / 10199 : ℝ) ^ 2 := by
    nlinarith
  refine ⟨⟨hdiff1, hdiff2, hdiff3⟩, ⟨⟨hpos1, hub1⟩, ⟨hpos2, hub2⟩⟩, ?_, ?_, ?_, ?_⟩
  -- 3. 21-subject alpha > 0 cohort ceiling (n <= 4158)
  · intro n hn3 hnle
    have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hnRle : (n : ℝ) ≤ 4158 := by exact_mod_cast hnle
    unfold fisherZStatSq
    constructor <;> nlinarith
  -- 4. Full 46-subject 4-scan ceiling (n <= 12144)
  · intro n hn3 hnle
    have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hnRle : (n : ℝ) ≤ 12144 := by exact_mod_cast hnle
    unfold fisherZStatSq
    constructor <;> nlinarith
  -- 5. Verbatim threshold contradiction in Section 3.4
  · norm_num
  -- 6. ADNI cohort & Subject #12 parameter diagnostics
  · unfold witnessCohortIntra witnessCohortExtra witnessSubject12Intra witnessSubject12Extra
    norm_num

end

end BioProblems.AlzheimerTauNetworkDiffusion
