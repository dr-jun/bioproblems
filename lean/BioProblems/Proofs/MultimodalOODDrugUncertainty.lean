import BioProblems.Statements.MultimodalOODDrugUncertainty

/-!
# Formal Proofs for eMOSAIC: Multimodal Out-of-Distribution Individual Uncertainty Quantification for Polypharmacology Binding Affinity Prediction

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering Eq. (1), k-means local-vs-global OOD anomaly detection, individual UQ sparsification/AUSE,
TrustAffinityNet invariants and Tanimoto OOD geometry, multilabel polypharmacology metrics,
complete Table 1 quantitative audit, and all 4 verbatim published errata audited directly against
`PMC12798713.xml` for:

Amitesh Badkul, Li Xie, Shuo Zhang, and Lei Xie (2025),
*Multimodal out-of-distribution individual uncertainty quantification enhances binding affinity
prediction for polypharmacology*,
*Nature Machine Intelligence* 7(12), 1985-1995,
DOI:10.1038/s42256-025-01151-2, PMID:41537122, PMCID:PMC12798713.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.MultimodalOODDrugUncertainty

noncomputable section

open Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma log_ten_pos : (0 : ℝ) < Real.log 10 :=
  Real.log_pos (by norm_num)

private lemma log_ten_ne_zero : Real.log (10 : ℝ) ≠ 0 :=
  ne_of_gt log_ten_pos

private lemma symm_bilinear_comm {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hSym : P.IsSymm) (u v : Fin d → ℝ) :
    dotProduct u (P.mulVec v) = dotProduct v (P.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : P j i = P i j := hSym.apply i j
  rw [hij]
  ring

private lemma symPosDef_nonneg {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsSymPosDef P) (v : Fin d → ℝ) :
    0 ≤ dotProduct v (P.mulVec v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (hP.2 v hv)

private lemma psd_quad_expand {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hSym : P.IsSymm) (u v : Fin d → ℝ) (t : ℝ) :
    dotProduct (u + t • v) (P.mulVec (u + t • v)) =
      dotProduct u (P.mulVec u) + 2 * t * dotProduct u (P.mulVec v) +
        t ^ 2 * dotProduct v (P.mulVec v) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    symm_bilinear_comm hSym v u]
  simp only [smul_eq_mul]
  ring

private lemma psd_cauchy_schwarz {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPSD : IsSymPosSemidef P) (u v : Fin d → ℝ) :
    (dotProduct u (P.mulVec v)) ^ 2 ≤
      dotProduct u (P.mulVec u) * dotProduct v (P.mulVec v) := by
  set a := dotProduct u (P.mulVec u)
  set b := dotProduct u (P.mulVec v)
  set c := dotProduct v (P.mulVec v)
  have ha : 0 ≤ a := hPSD.2 u
  have hc : 0 ≤ c := hPSD.2 v
  have hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t => by
    have := hPSD.2 (u + t • v)
    rwa [psd_quad_expand hPSD.1 u v t] at this
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have hbad := hq (-(a + 1) / (2 * b))
      rw [hc0] at hbad
      have h2b : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hne
      have hsimp : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [h2b]
        ring
      linarith
    rw [hb0, hc0]
    norm_num
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hmin := hq (-b / c)
    have hident : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hc0]
      ring
    rw [hident, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma mahalDist_triangle_aux {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPSD : IsSymPosSemidef P) (x y z : Fin d → ℝ) :
    mahalDist P z x ≤ mahalDist P y x + mahalDist P z y := by
  unfold mahalDist mahalSq
  set u : Fin d → ℝ := x - y
  set v : Fin d → ℝ := y - z
  have huv : x - z = u + v := by ext i; simp [u, v]
  rw [huv]
  have h1 := psd_quad_expand hPSD.1 u v 1
  simp only [one_smul, mul_one, one_pow] at h1
  have hcs := psd_cauchy_schwarz hPSD u v
  have hu : 0 ≤ dotProduct u (P.mulVec u) := hPSD.2 u
  have hv : 0 ≤ dotProduct v (P.mulVec v) := hPSD.2 v
  have hprod : dotProduct u (P.mulVec v) ≤
      Real.sqrt (dotProduct u (P.mulVec u)) * Real.sqrt (dotProduct v (P.mulVec v)) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hbound : dotProduct (u + v) (P.mulVec (u + v)) ≤
      (Real.sqrt (dotProduct u (P.mulVec u)) + Real.sqrt (dotProduct v (P.mulVec v))) ^ 2 := by
    rw [h1]
    have hsq :
        (Real.sqrt (dotProduct u (P.mulVec u)) + Real.sqrt (dotProduct v (P.mulVec v))) ^ 2 =
          dotProduct u (P.mulVec u) +
            2 * (Real.sqrt (dotProduct u (P.mulVec u)) * Real.sqrt (dotProduct v (P.mulVec v))) +
            dotProduct v (P.mulVec v) := by
      ring_nf
      rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  have hnn : 0 ≤ Real.sqrt (dotProduct u (P.mulVec u)) + Real.sqrt (dotProduct v (P.mulVec v)) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (dotProduct (u + v) (P.mulVec (u + v)))
        ≤ Real.sqrt ((Real.sqrt (dotProduct u (P.mulVec u)) +
            Real.sqrt (dotProduct v (P.mulVec v))) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (dotProduct u (P.mulVec u)) + Real.sqrt (dotProduct v (P.mulVec v)) :=
          Real.sqrt_sq hnn

private lemma sum_sub_sampleMean1D {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i : Fin n, (v i - sampleMean1D v) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  unfold sampleMean1D
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]
  ring

private lemma sampleCov1D_double_sum {n : ℕ} (hn : 0 < n) (u r : Fin n → ℝ) :
    2 * (n : ℝ) ^ 2 * sampleCov1D u r =
      ∑ i : Fin n, ∑ j : Fin n, (u i - u j) * (r i - r j) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  set μu := sampleMean1D u
  set μr := sampleMean1D r
  have hsu : ∑ i : Fin n, (u i - μu) = 0 := sum_sub_sampleMean1D hn u
  have hsr : ∑ i : Fin n, (r i - μr) = 0 := sum_sub_sampleMean1D hn r
  have hpair : ∀ i j : Fin n,
      (u i - u j) * (r i - r j) =
        (u i - μu) * (r i - μr) - (u i - μu) * (r j - μr) -
          (u j - μu) * (r i - μr) + (u j - μu) * (r j - μr) := fun i j => by ring
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, ∑ _j : Fin n, (u i - μu) * (r i - μr) =
      (n : ℝ) * ∑ i : Fin n, (u i - μu) * (r i - μr) := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (u i - μu) * (r j - μr) = 0 := by
    simp_rw [← Finset.mul_sum, hsr, mul_zero, Finset.sum_const_zero]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (u j - μu) * (r i - μr) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsr, mul_zero, Finset.sum_const_zero]
  have h4 : ∑ _i : Fin n, ∑ j : Fin n, (u j - μu) * (r j - μr) =
      (n : ℝ) * ∑ j : Fin n, (u j - μu) * (r j - μr) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2, h3, h4]
  unfold sampleCov1D
  change 2 * (n : ℝ) ^ 2 * ((1 / (n : ℝ)) * ∑ i : Fin n, (u i - μu) * (r i - μr)) = _
  field_simp [hn_ne]
  ring

/-! ### Theorem Suite 1: Mahalanobis Distance Metric, Affine Invariance & Regularized Covariance -/

/-- **Suite 1 (`Eq. 1`, `Methods -> eMOSAIC algorithm`)**:
    Formalizes the complete mathematical structure of eMOSAIC's Mahalanobis distance:
    (1) Exact row-column bilinear equivalence `(x - mu) P (x - mu)^T = (x - mu)^T P (x - mu)`;
    (2) Full metric axioms for symmetric positive-definite `P = Sigma^-1` (nonnegativity,
        identity of indiscernibles `MD(x) = 0 <-> x = mu`, symmetry, triangle inequality);
    (3) Exact affine invariance under invertible linear transforms `x |-> A x + b` with
        precision `P' = (A^-1)^T P A^-1`;
    (4) Diagonal variance z-score formula `MD^2 = sum ((x_i - mu_i) / sigma_i)^2`;
    (5) Empirical cluster covariance `sampleCov Z mu` is always symmetric PSD;
    (6) Rank-deficient singular cluster obstruction (`collinearCluster2` has nonzero kernel vector
        `![0, 1]` and admits no inverse `P` with `Sigma * P = 1`);
    (7) Tikhonov regularization `Sigma + lambda I` (`lambda > 0`) restores strict positive
        definiteness for every PSD cluster covariance `Sigma`. -/
theorem solution_mahalanobis_metric_and_regularization :
    (∀ {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (μ x : Fin d → ℝ),
      mahalRowSq P μ x = mahalSq P μ x) ∧
    (∀ {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (_hP : IsSymPosDef P) (μ x y z : Fin d → ℝ),
      0 ≤ mahalDist P μ x ∧
      (mahalDist P μ x = 0 ↔ x = μ) ∧
      mahalDist P y x = mahalDist P x y ∧
      mahalDist P z x ≤ mahalDist P y x + mahalDist P z y) ∧
    (∀ {d : ℕ} (P A B : Matrix (Fin d) (Fin d) ℝ) (_hBA : B * A = 1) (b μ x : Fin d → ℝ),
      mahalDist (B.transpose * P * B) (A.mulVec μ + b) (A.mulVec x + b) = mahalDist P μ x) ∧
    (∀ {d : ℕ} (σ μ x : Fin d → ℝ),
      (∀ i, σ i ≠ 0) →
      mahalSq (Matrix.diagonal fun i => 1 / (σ i) ^ 2) μ x =
        ∑ i : Fin d, ((x i - μ i) / σ i) ^ 2) ∧
    (∀ {m d : ℕ} (_hm : 0 < m) (Z : Fin m → Fin d → ℝ) (μ : Fin d → ℝ),
      IsSymPosSemidef (sampleCov Z μ)) ∧
    ((sampleCov collinearCluster2 ![1, 0]).mulVec ![0, 1] = 0 ∧
      ¬∃ P : Matrix (Fin 2) (Fin 2) ℝ, sampleCov collinearCluster2 ![1, 0] * P = 1) ∧
    (∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ),
      IsSymPosSemidef S → 0 < lam → IsSymPosDef (ridgeCov S lam)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Row-column bilinear equivalence
    intro d P μ x
    exact (Matrix.dotProduct_mulVec (x - μ) P (x - μ)).symm
  · -- (2) Full metric axioms under symmetric positive-definite P
    intro d P hP μ x y z
    have hPSD : IsSymPosSemidef P := ⟨hP.1, symPosDef_nonneg hP⟩
    refine ⟨Real.sqrt_nonneg _, ?_, ?_, mahalDist_triangle_aux hPSD x y z⟩
    · constructor
      · intro h0
        unfold mahalDist mahalSq at h0
        have hnn : 0 ≤ dotProduct (x - μ) (P.mulVec (x - μ)) := hPSD.2 (x - μ)
        have hsq0 : dotProduct (x - μ) (P.mulVec (x - μ)) = 0 :=
          (Real.sqrt_eq_zero hnn).mp h0
        by_contra hne
        have hsub : x - μ ≠ 0 := sub_ne_zero.mpr hne
        linarith [hP.2 (x - μ) hsub]
      · intro heq
        subst heq
        unfold mahalDist mahalSq
        simp
    · unfold mahalDist mahalSq
      congr 1
      have hneg : y - x = -(x - y) := by ext i; simp
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  · -- (3) Exact affine invariance
    intro d P A B hBA b μ x
    unfold mahalDist mahalSq
    congr 1
    have hdiff : (A.mulVec x + b) - (A.mulVec μ + b) = A.mulVec (x - μ) := by
      ext i
      simp [Matrix.mulVec_sub]
    rw [hdiff]
    have hBAv : B.mulVec (A.mulVec (x - μ)) = x - μ := by
      rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    calc
      dotProduct (A.mulVec (x - μ)) ((B.transpose * P * B).mulVec (A.mulVec (x - μ)))
          = dotProduct (A.mulVec (x - μ)) (B.transpose.mulVec ((P * B).mulVec (A.mulVec (x - μ)))) := by
              rw [Matrix.mul_assoc B.transpose P B, ← Matrix.mulVec_mulVec]
      _ = dotProduct (Matrix.vecMul (A.mulVec (x - μ)) B.transpose)
            ((P * B).mulVec (A.mulVec (x - μ))) := by
              rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (B.mulVec (A.mulVec (x - μ))) (P.mulVec (B.mulVec (A.mulVec (x - μ)))) := by
              rw [Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      _ = dotProduct (x - μ) (P.mulVec (x - μ)) := by rw [hBAv]
  · -- (4) Diagonal precision z-score formula
    intro d σ μ x hσ
    unfold mahalSq
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hσ i
    field_simp [hi]
  · -- (5) Empirical cluster covariance is symmetric PSD
    intro m d hm Z μ
    constructor
    · ext r c
      simp only [Matrix.transpose_apply, sampleCov, Matrix.of_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro v
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hquad : dotProduct v ((sampleCov Z μ).mulVec v) =
          (1 / (m : ℝ)) * ∑ i : Fin m, (∑ r : Fin d, (Z i r - μ r) * v r) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, sampleCov, Matrix.of_apply]
        have hlhs :
            ∑ r : Fin d, v r * ∑ c : Fin d,
              ((1 / (m : ℝ)) * ∑ i : Fin m, (Z i r - μ r) * (Z i c - μ c)) * v c =
            (1 / (m : ℝ)) * ∑ i : Fin m,
              (∑ r : Fin d, (Z i r - μ r) * v r) * (∑ c : Fin d, (Z i c - μ c) * v c) := by
          have hL :
              ∑ r : Fin d, v r * ∑ c : Fin d,
                ((1 / (m : ℝ)) * ∑ i : Fin m, (Z i r - μ r) * (Z i c - μ c)) * v c =
              ∑ r : Fin d, ∑ c : Fin d, ∑ i : Fin m,
                (1 / (m : ℝ)) * ((Z i r - μ r) * v r * ((Z i c - μ c) * v c)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hR :
              (1 / (m : ℝ)) * ∑ i : Fin m,
                (∑ r : Fin d, (Z i r - μ r) * v r) * (∑ c : Fin d, (Z i c - μ c) * v c) =
              ∑ i : Fin m, ∑ r : Fin d, ∑ c : Fin d,
                (1 / (m : ℝ)) * ((Z i r - μ r) * v r * ((Z i c - μ c) * v c)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [hL, hR]
          conv_lhs =>
            arg 2; ext r
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hlhs]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [sq]
      rw [hquad]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · -- (6) Rank-deficient singular 2D cluster covariance obstruction
    have hker : (sampleCov collinearCluster2 ![1, 0]).mulVec ![0, 1] = 0 := by
      ext i
      fin_cases i <;>
        simp [sampleCov, collinearCluster2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨hker, ?_⟩
    rintro ⟨P, hinv⟩
    have hsym : (sampleCov collinearCluster2 ![1, 0]).IsSymm := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [sampleCov, collinearCluster2, Fin.sum_univ_two]
    have hmul : (sampleCov collinearCluster2 ![1, 0]).vecMul ![0, 1] = 0 := by
      rw [← hsym.eq, Matrix.vecMul_transpose, hker]
    have h1 : Matrix.vecMul ![0, 1] (sampleCov collinearCluster2 ![1, 0] * P) = ![0, 1] := by
      rw [hinv, Matrix.vecMul_one]
    have h0 : Matrix.vecMul ![0, 1] (sampleCov collinearCluster2 ![1, 0] * P) = 0 := by
      rw [← Matrix.vecMul_vecMul, hmul, Matrix.zero_vecMul]
    have hcontra : (![0, 1] : Fin 2 → ℝ) 1 = (0 : Fin 2 → ℝ) 1 := by
      rw [← h1, h0]
    simp at hcontra
  · -- (7) Tikhonov regularization restores strict positive definiteness
    intro d S lam hS hlam
    constructor
    · unfold ridgeCov
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hS.1.eq]
    · intro v hv
      unfold ridgeCov
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul]
      simp only [smul_eq_mul]
      have h1 : 0 ≤ dotProduct v (S.mulVec v) := hS.2 v
      have hvv : 0 < dotProduct v v := by
        have hex : ∃ i : Fin d, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv (funext hall)
        rcases hex with ⟨i0, hi0⟩
        unfold dotProduct
        have hpos_i0 : 0 < v i0 * v i0 := mul_self_pos.mpr hi0
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨i0, Finset.mem_univ i0, hpos_i0⟩
      nlinarith

/-! ### Theorem Suite 2: k-Means Clustering & Multimodal Local vs. Global Anomaly Separation -/

/-- **Suite 2 (`Methods -> eMOSAIC algorithm`, `P7`)**:
    (1) Exact parallel-axis decomposition proving `clusterMean Z` uniquely minimizes within-cluster
        sum of squares (WCSS);
    (2) Lloyd nearest-centroid reassignment monotonically decreases WCSS;
    (3) Explicit multimodal 2-cluster embedding witness (`bimodalEmbeddings 10`) proving that an
        OOD embedding at the origin `x_OOD = (0, 0)` has `MD_global(x_OOD) = 0 < MD_global(x_ID)`
        (invisible to global unimodal OOD detection) yet `min_k MD_k(x_OOD) = 10 > 1 = min_k MD_k(x_ID)`. -/
theorem solution_kmeans_clustering_and_local_emosaic :
    (∀ {m d : ℕ} (_hm : 0 < m) (Z : Fin m → Fin d → ℝ) (μ : Fin d → ℝ),
      ∑ i : Fin m, euclidSq (Z i) μ =
        (∑ i : Fin m, euclidSq (Z i) (clusterMean Z)) +
          (m : ℝ) * euclidSq (clusterMean Z) μ) ∧
    (∀ {m d : ℕ} (_hm : 0 < m) (Z : Fin m → Fin d → ℝ) (μ : Fin d → ℝ),
      ∑ i : Fin m, euclidSq (Z i) (clusterMean Z) ≤ ∑ i : Fin m, euclidSq (Z i) μ) ∧
    (∀ {n K d : ℕ} (Z : Fin n → Fin d → ℝ) (c c' : Fin n → Fin K) (μ : Fin K → Fin d → ℝ),
      (∀ i, euclidSq (Z i) (μ (c' i)) ≤ euclidSq (Z i) (μ (c i))) →
      wcss Z c' μ ≤ wcss Z c μ) ∧
    (let Z := bimodalEmbeddings 10
     let μGlob : Fin 2 → ℝ := ![0, 0]
     let μ1 : Fin 2 → ℝ := ![-10, 0]
     let μ2 : Fin 2 → ℝ := ![10, 0]
     let PGlob : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 102, 1]
     let PLoc : Matrix (Fin 2) (Fin 2) ℝ := 1
     let xOOD : Fin 2 → ℝ := ![0, 0]
     let xID : Fin 2 → ℝ := ![11, 0]
     clusterMean Z = μGlob ∧
     mahalDist PGlob μGlob xOOD = 0 ∧
     0 < mahalDist PGlob μGlob xID ∧
     min (mahalDist PLoc μ1 xOOD) (mahalDist PLoc μ2 xOOD) = 10 ∧
     min (mahalDist PLoc μ1 xID) (mahalDist PLoc μ2 xID) = 1) := by
  have hparallel : ∀ {m d : ℕ} (_hm : 0 < m) (Z : Fin m → Fin d → ℝ) (μ : Fin d → ℝ),
      ∑ i : Fin m, euclidSq (Z i) μ =
        (∑ i : Fin m, euclidSq (Z i) (clusterMean Z)) +
          (m : ℝ) * euclidSq (clusterMean Z) μ := by
    intro m d hm Z μ
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    unfold euclidSq
    rw [Finset.sum_comm]
    conv_rhs =>
      arg 1
      rw [Finset.sum_comm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmean_sum : ∑ i : Fin m, (Z i j - clusterMean Z j) = 0 := by
      unfold clusterMean
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
      ring
    have hexp : ∀ i : Fin m, (Z i j - μ j) ^ 2 =
        (Z i j - clusterMean Z j) ^ 2 +
          2 * (clusterMean Z j - μ j) * (Z i j - clusterMean Z j) +
          (clusterMean Z j - μ j) ^ 2 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hparallel, ?_, ?_, ?_⟩
  · intro m d hm Z μ
    rw [hparallel hm Z μ]
    have hnn : 0 ≤ (m : ℝ) * euclidSq (clusterMean Z) μ :=
      mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · intro n K d Z c c' μ hle
    exact Finset.sum_le_sum fun i _ => hle i
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext j
      fin_cases j
      · simp [clusterMean, bimodalEmbeddings, Fin.sum_univ_four]
        norm_num
      · simp [clusterMean, bimodalEmbeddings, Fin.sum_univ_four]
    · unfold mahalDist mahalSq
      simp [dotProduct, Matrix.mulVec_diagonal]
    · unfold mahalDist mahalSq
      apply Real.sqrt_pos.mpr
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · have h1 : mahalDist (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-10, 0] ![0, 0] = 10 := by
        unfold mahalDist mahalSq
        simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : (0 - -10 : ℝ) * (0 - -10) + (0 - 0) * (0 - 0) = 10 ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      have h2 : mahalDist (1 : Matrix (Fin 2) (Fin 2) ℝ) ![10, 0] ![0, 0] = 10 := by
        unfold mahalDist mahalSq
        simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : (0 - 10 : ℝ) * (0 - 10) + (0 - 0) * (0 - 0) = 10 ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      rw [h1, h2, min_self]
    · have h1 : mahalDist (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-10, 0] ![11, 0] = 21 := by
        unfold mahalDist mahalSq
        simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : (11 - -10 : ℝ) * (11 - -10) + (0 - 0) * (0 - 0) = 21 ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      have h2 : mahalDist (1 : Matrix (Fin 2) (Fin 2) ℝ) ![10, 0] ![11, 0] = 1 := by
        unfold mahalDist mahalSq
        simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : (11 - 10 : ℝ) * (11 - 10) + (0 - 0) * (0 - 0) = 1 ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      rw [h1, h2]
      norm_num

/-! ### Theorem Suite 3: Individual UQ, Confidence Gating, Sparsification & AUSE -/

/-- **Suite 3 (`Results -> UQ & Fig. 4`, `P10`, `P23-P24`, `P32`)**:
    (1) Calibrated confidence-gating guarantee: if `|u_i - |e_i|| <= eps` on the retained
        high-confidence set `S = {i | u_i < tau}` (`S.Nonempty`, `tau > 0`, `eps >= 0`), then
        `subsetMAE S e < tau + eps` and `subsetRMSE S e < tau + eps` (and `< 1/2` at `tau = 1/2, eps = 0`);
    (2) Oracle sparsification optimality: any `k`-subset `S_opt` (`k > 0`) retaining the `k`
        smallest absolute residuals minimizes both `subsetMSE` and `subsetRMSE` over all `k`-subsets,
        implying `auseMetric >= 0`;
    (3) Strict RMSE reduction when removing a disjoint high-uncertainty subset `R` with
        `subsetMSE S e < subsetMSE R e`;
    (4) Uniform conformal baseline degeneracy (`u_i = c` implies `sampleCov1D u r = 0`) versus
        strictly positive covariance for comonotone instance-specific UQ scores. -/
theorem solution_individual_uq_sparsification_and_confidence_gating :
    (∀ {n : ℕ} (u e : Fin n → ℝ) (τ ε : ℝ),
      0 < τ → 0 ≤ ε → (highConfSet u τ).Nonempty →
      (∀ i ∈ highConfSet u τ, abs (u i - |e i|) ≤ ε) →
      subsetMAE (highConfSet u τ) e < τ + ε ∧ subsetRMSE (highConfSet u τ) e < τ + ε) ∧
    (∀ {n : ℕ} (Sopt S : Finset (Fin n)) (e : Fin n → ℝ),
      Sopt.Nonempty → S.card = Sopt.card →
      (∀ i ∈ Sopt, ∀ j ∉ Sopt, |e i| ≤ |e j|) →
      subsetMSE Sopt e ≤ subsetMSE S e ∧ subsetRMSE Sopt e ≤ subsetRMSE S e) ∧
    (∀ {M : ℕ} (rmseU rmseO : Fin M → ℝ),
      (∀ k, rmseO k ≤ rmseU k) → 0 ≤ auseMetric rmseU rmseO) ∧
    (∀ {n : ℕ} (S R : Finset (Fin n)) (e : Fin n → ℝ),
      Disjoint S R → S.Nonempty → R.Nonempty →
      subsetMSE S e < subsetMSE R e →
      subsetRMSE S e < subsetRMSE (S ∪ R) e) ∧
    (∀ {n : ℕ} (_hn : 0 < n) (c : ℝ) (r : Fin n → ℝ),
      sampleCov1D (fun _ => c) r = 0) ∧
    (∀ {n : ℕ} (_hn : 0 < n) (u r : Fin n → ℝ),
      (∀ i j, 0 ≤ (u i - u j) * (r i - r j)) →
      (∃ i j, u i < u j ∧ r i < r j) →
      0 < sampleCov1D u r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Calibrated confidence-gating error bound
    intro n u e τ ε hτ hε hne hcal
    set S := highConfSet u τ
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hpt : ∀ i ∈ S, |e i| < τ + ε := fun i hi => by
      have hui : u i < τ := (Finset.mem_filter.mp hi).2
      have hci : abs (u i - |e i|) ≤ ε := hcal i hi
      have hle : |e i| - u i ≤ ε := by linarith [(abs_le.mp hci).1]
      linarith
    have hmae : subsetMAE S e < τ + ε := by
      unfold subsetMAE
      have hsum : ∑ i ∈ S, |e i| < ∑ _i ∈ S, (τ + ε) :=
        Finset.sum_lt_sum_of_nonempty hne hpt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hdiv : (1 / (S.card : ℝ)) * ∑ i ∈ S, |e i| <
          (1 / (S.card : ℝ)) * ((S.card : ℝ) * (τ + ε)) :=
        mul_lt_mul_of_pos_left hsum (by positivity)
      have hne0 : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      have hcancel : (1 / (S.card : ℝ)) * ((S.card : ℝ) * (τ + ε)) = τ + ε := by
        field_simp [hne0]
      linarith
    have hrmse : subsetRMSE S e < τ + ε := by
      unfold subsetRMSE subsetMSE
      have hsq_pt : ∀ i ∈ S, (e i) ^ 2 < (τ + ε) ^ 2 := fun i hi => by
        have h1 : |e i| < τ + ε := hpt i hi
        have h2 : (|e i|) ^ 2 < (τ + ε) ^ 2 := by nlinarith [abs_nonneg (e i)]
        rwa [sq_abs] at h2
      have hsum : ∑ i ∈ S, (e i) ^ 2 < ∑ _i ∈ S, (τ + ε) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne hsq_pt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hdiv : (1 / (S.card : ℝ)) * ∑ i ∈ S, (e i) ^ 2 < (τ + ε) ^ 2 := by
        have hne0 : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
        calc
          (1 / (S.card : ℝ)) * ∑ i ∈ S, (e i) ^ 2
              < (1 / (S.card : ℝ)) * ((S.card : ℝ) * (τ + ε) ^ 2) :=
                mul_lt_mul_of_pos_left hsum (by positivity)
          _ = (τ + ε) ^ 2 := by field_simp [hne0]
      have hpos : 0 < τ + ε := by linarith
      calc
        Real.sqrt ((1 / (S.card : ℝ)) * ∑ i ∈ S, (e i) ^ 2)
            < Real.sqrt ((τ + ε) ^ 2) := Real.sqrt_lt_sqrt (by
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hdiv
        _ = τ + ε := Real.sqrt_sq (le_of_lt hpos)
    exact ⟨hmae, hrmse⟩
  · -- (2) Oracle sparsification optimality
    intro n Sopt S e _hne hcard hopt
    have hmse : subsetMSE Sopt e ≤ subsetMSE S e := by
      unfold subsetMSE
      rw [hcard]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsplit_opt : ∑ i ∈ Sopt, (e i) ^ 2 =
          ∑ i ∈ Sopt ∩ S, (e i) ^ 2 + ∑ i ∈ Sopt \ S, (e i) ^ 2 := by
        have hd : Disjoint (Sopt ∩ S) (Sopt \ S) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hu : (Sopt ∩ S) ∪ (Sopt \ S) = Sopt := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [← Finset.sum_union hd, hu]
      have hsplit_S : ∑ i ∈ S, (e i) ^ 2 =
          ∑ i ∈ Sopt ∩ S, (e i) ^ 2 + ∑ i ∈ S \ Sopt, (e i) ^ 2 := by
        have hd : Disjoint (S ∩ Sopt) (S \ Sopt) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hu : (S ∩ Sopt) ∪ (S \ Sopt) = S := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [Finset.inter_comm, ← Finset.sum_union hd, hu]
      rw [hsplit_opt, hsplit_S]
      have hdiff_card : (Sopt \ S).card = (S \ Sopt).card := by
        have h1 := Finset.card_inter_add_card_sdiff Sopt S
        have h2 := Finset.card_inter_add_card_sdiff S Sopt
        rw [Finset.inter_comm] at h2
        omega
      by_cases hemp : (Sopt \ S).Nonempty
      · obtain ⟨imax, himax, hmax⟩ := Finset.exists_max_image (Sopt \ S) (fun i => (e i) ^ 2) hemp
        have hle_left : ∑ i ∈ Sopt \ S, (e i) ^ 2 ≤ ((Sopt \ S).card : ℝ) * (e imax) ^ 2 := by
          calc
            ∑ i ∈ Sopt \ S, (e i) ^ 2 ≤ ∑ _i ∈ Sopt \ S, (e imax) ^ 2 :=
              Finset.sum_le_sum fun i hi => hmax i hi
            _ = ((Sopt \ S).card : ℝ) * (e imax) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        have hle_right : ((S \ Sopt).card : ℝ) * (e imax) ^ 2 ≤ ∑ j ∈ S \ Sopt, (e j) ^ 2 := by
          calc
            ((S \ Sopt).card : ℝ) * (e imax) ^ 2 = ∑ _j ∈ S \ Sopt, (e imax) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ S \ Sopt, (e j) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              have habs : |e imax| ≤ |e j| :=
                hopt imax (Finset.mem_sdiff.mp himax).1 j (Finset.mem_sdiff.mp hj).2
              have hsq : (|e imax|) ^ 2 ≤ (|e j|) ^ 2 := by nlinarith [abs_nonneg (e imax)]
              simpa [sq_abs] using hsq
        rw [hdiff_card] at hle_left
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hemp2 : S \ Sopt = ∅ := by
          rw [← Finset.card_eq_zero, ← hdiff_card, hemp, Finset.card_empty]
        rw [hemp, hemp2]
    exact ⟨hmse, Real.sqrt_le_sqrt hmse⟩
  · -- (3) AUSE nonnegativity
    intro M rmseU rmseO hle
    unfold auseMetric
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hle k))
  · -- (4) Strict RMSE reduction when removing higher-MSE subset R
    intro n S R e hdisj hSne hRne hlt
    unfold subsetRMSE
    apply Real.sqrt_lt_sqrt
    · unfold subsetMSE
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · unfold subsetMSE at hlt ⊢
      have hSc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have hRc : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
      have hcard_u : ((S ∪ R).card : ℝ) = (S.card : ℝ) + (R.card : ℝ) := by
        rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      rw [hcard_u, Finset.sum_union hdisj]
      set sS := ∑ i ∈ S, (e i) ^ 2
      set sR := ∑ i ∈ R, (e i) ^ 2
      have hcross : sS * (R.card : ℝ) < sR * (S.card : ℝ) := by
        have h1 : sS / (S.card : ℝ) < sR / (R.card : ℝ) := by simpa [one_div, div_eq_inv_mul] using hlt
        rwa [div_lt_div_iff₀ hSc hRc] at h1
      have hSRpos : (0 : ℝ) < (S.card : ℝ) + (R.card : ℝ) := by linarith
      have hgoal : sS / (S.card : ℝ) < (sS + sR) / ((S.card : ℝ) + (R.card : ℝ)) := by
        rw [div_lt_div_iff₀ hSc hSRpos]
        linarith
      simpa [one_div, div_eq_inv_mul] using hgoal
  · -- (5) Uniform conformal baseline has zero covariance with residuals
    intro n hn c r
    have hmean : sampleMean1D (fun _ : Fin n => c) = c := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      unfold sampleMean1D
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
    unfold sampleCov1D
    simp [hmean]
  · -- (6) Comonotone instance-specific UQ has strictly positive covariance
    intro n hn u r hmono ⟨i0, j0, hui, hri⟩
    have hds := sampleCov1D_double_sum hn u r
    have hpos_pair : 0 < (u i0 - u j0) * (r i0 - r j0) := by nlinarith
    have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, (u i - u j) * (r i - r j) := by
      apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hmono i j)
      refine ⟨i0, Finset.mem_univ i0, ?_⟩
      exact Finset.sum_pos' (fun j _ => hmono i0 j) ⟨j0, Finset.mem_univ j0, hpos_pair⟩
    have hn2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    nlinarith

/-! ### Theorem Suite 4: TrustAffinityNet Invariants, OOD Tanimoto Geometry & Screening Scale -/

private lemma jaccard_tri_alg (a b c x y z w : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hpAB : 0 < a + b + x + y + z + w)
    (hpBC : 0 < b + c + x + y + z + w)
    (hpAC : 0 < a + c + x + y + z + w) :
    (a + x + (c + z)) / (a + c + x + y + z + w) ≤
      (a + y + (b + z)) / (a + b + x + y + z + w) +
      (b + x + (c + y)) / (b + c + x + y + z + w) := by
  have h1 : (a + z) / (a + c + x + y + z + w) ≤
      (a + y + (b + z)) / (a + b + x + y + z + w) := by
    rw [div_le_div_iff₀ hpAC hpAB]
    have hdiff : (a + y + (b + z)) * (a + c + x + y + z + w) -
        (a + z) * (a + b + x + y + z + w) =
        b * (c + x + y + w) + y * (a + c + x + y + z + w) + c * (a + z) := by ring
    have hnn : 0 ≤ b * (c + x + y + w) + y * (a + c + x + y + z + w) + c * (a + z) := by
      positivity
    linarith
  have h2 : (c + x) / (a + c + x + y + z + w) ≤
      (b + x + (c + y)) / (b + c + x + y + z + w) := by
    rw [div_le_div_iff₀ hpAC hpBC]
    have hdiff : (b + x + (c + y)) * (a + c + x + y + z + w) -
        (c + x) * (b + c + x + y + z + w) =
        b * (a + y + z + w) + y * (a + c + x + y + z + w) + a * (c + x) := by ring
    have hnn : 0 ≤ b * (a + y + z + w) + y * (a + c + x + y + z + w) + a * (c + x) := by
      positivity
    linarith
  have hsum : (a + x + (c + z)) / (a + c + x + y + z + w) =
      (a + z) / (a + c + x + y + z + w) + (c + x) / (a + c + x + y + z + w) := by
    rw [← add_div]; ring_nf
  linarith

private lemma jaccard_triangle_aux {α : Type*} [DecidableEq α] (A B C : Finset α)
    (hAB : (A ∪ B).Nonempty) (hBC : (B ∪ C).Nonempty) (hAC : (A ∪ C).Nonempty) :
    jaccardDist A C ≤ jaccardDist A B + jaccardDist B C := by
  set a : ℝ := ((A \ (B ∪ C)).card : ℝ)
  set b : ℝ := ((B \ (A ∪ C)).card : ℝ)
  set c : ℝ := ((C \ (A ∪ B)).card : ℝ)
  set x : ℝ := (((A ∩ B) \ C).card : ℝ)
  set y : ℝ := (((A ∩ C) \ B).card : ℝ)
  set z : ℝ := (((B ∩ C) \ A).card : ℝ)
  set w : ℝ := ((A ∩ B ∩ C).card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hcard_union : ∀ X Y : Finset α,
      ((X ∪ Y).card : ℝ) - ((X ∩ Y).card : ℝ) = ((X \ Y).card : ℝ) + ((Y \ X).card : ℝ) := by
    intro X Y
    have h1 := Finset.card_union_add_card_inter X Y
    have h2 := Finset.card_inter_add_card_sdiff X Y
    have h3 := Finset.card_inter_add_card_sdiff Y X
    rw [Finset.inter_comm] at h3
    have hnat : (X ∪ Y).card = (X ∩ Y).card + (X \ Y).card + (Y \ X).card := by omega
    have hcast : ((X ∪ Y).card : ℝ) = ((X ∩ Y).card : ℝ) + ((X \ Y).card : ℝ) + ((Y \ X).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- Decompose intersections and differences into the 7 disjoint Venn atoms
  have hdisj_nat : ∀ P Q R : Finset α, (P ∩ Q).card = ((P ∩ Q) \ R).card + (P ∩ Q ∩ R).card := by
    intro P Q R
    have h := Finset.card_inter_add_card_sdiff (P ∩ Q) R
    omega
  have hsdiff_decomp : ∀ P Q R : Finset α, (P \ Q).card = (P \ (Q ∪ R)).card + ((P ∩ R) \ Q).card := by
    intro P Q R
    have hd : Disjoint (P \ (Q ∪ R)) ((P ∩ R) \ Q) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := Finset.mem_sdiff.mp ht1
      have h2 := Finset.mem_sdiff.mp ht2
      exact h1.2 (Finset.mem_union_right Q (Finset.mem_inter.mp h2.1).2)
    have hu : P \ Q = (P \ (Q ∪ R)) ∪ ((P ∩ R) \ Q) := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    rw [hu, Finset.card_union_of_disjoint hd]
  have h_AB_int : ((A ∩ B).card : ℝ) = x + w := by
    dsimp only [x, w]; exact_mod_cast hdisj_nat A B C
  have h_BC_int : ((B ∩ C).card : ℝ) = z + w := by
    have h := hdisj_nat B C A
    have hEq : B ∩ C ∩ A = A ∩ B ∩ C := by ext t; simp only [Finset.mem_inter]; tauto
    rw [hEq] at h
    dsimp only [z, w]; exact_mod_cast h
  have h_AC_int : ((A ∩ C).card : ℝ) = y + w := by
    have h := hdisj_nat A C B
    have hEq : A ∩ C ∩ B = A ∩ B ∩ C := by ext t; simp only [Finset.mem_inter]; tauto
    rw [hEq] at h
    dsimp only [y, w]; exact_mod_cast h
  have h_AsB : ((A \ B).card : ℝ) = a + y := by
    have h := hsdiff_decomp A B C
    dsimp only [a, y]; exact_mod_cast h
  have h_BsA : ((B \ A).card : ℝ) = b + z := by
    have h := hsdiff_decomp B A C
    dsimp only [b, z]; exact_mod_cast h
  have h_BsC : ((B \ C).card : ℝ) = b + x := by
    have h := hsdiff_decomp B C A
    have hEq1 : C ∪ A = A ∪ C := Finset.union_comm C A
    have hEq2 : B ∩ A = A ∩ B := Finset.inter_comm B A
    rw [hEq1, hEq2] at h
    dsimp only [b, x]; exact_mod_cast h
  have h_CsB : ((C \ B).card : ℝ) = c + y := by
    have h := hsdiff_decomp C B A
    have hEq1 : B ∪ A = A ∪ B := Finset.union_comm B A
    have hEq2 : C ∩ A = A ∩ C := Finset.inter_comm C A
    rw [hEq1, hEq2] at h
    dsimp only [c, y]; exact_mod_cast h
  have h_AsC : ((A \ C).card : ℝ) = a + x := by
    have h := hsdiff_decomp A C B
    have hEq1 : C ∪ B = B ∪ C := Finset.union_comm C B
    rw [hEq1] at h
    dsimp only [a, x]; exact_mod_cast h
  have h_CsA : ((C \ A).card : ℝ) = c + z := by
    have h := hsdiff_decomp C A B
    have hEq2 : C ∩ B = B ∩ C := Finset.inter_comm C B
    rw [hEq2] at h
    dsimp only [c, z]; exact_mod_cast h
  have huAB : ((A ∪ B).card : ℝ) = a + b + x + y + z + w := by
    linarith [hcard_union A B, h_AB_int, h_AsB, h_BsA]
  have huBC : ((B ∪ C).card : ℝ) = b + c + x + y + z + w := by
    linarith [hcard_union B C, h_BC_int, h_BsC, h_CsB]
  have huAC : ((A ∪ C).card : ℝ) = a + c + x + y + z + w := by
    linarith [hcard_union A C, h_AC_int, h_AsC, h_CsA]
  have hpAB : 0 < a + b + x + y + z + w := by
    rw [← huAB]; exact Nat.cast_pos.mpr hAB.card_pos
  have hpBC : 0 < b + c + x + y + z + w := by
    rw [← huBC]; exact Nat.cast_pos.mpr hBC.card_pos
  have hpAC : 0 < a + c + x + y + z + w := by
    rw [← huAC]; exact Nat.cast_pos.mpr hAC.card_pos
  have hd_eq : ∀ X Y : Finset α, (X ∪ Y).Nonempty →
      jaccardDist X Y = (((X \ Y).card : ℝ) + ((Y \ X).card : ℝ)) / ((X ∪ Y).card : ℝ) := by
    intro X Y hne
    unfold jaccardDist tanimoto
    have h0 : (X ∪ Y).card ≠ 0 := ne_of_gt hne.card_pos
    rw [if_neg h0]
    have hpos : ((X ∪ Y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hdiff := hcard_union X Y
    field_simp [hpos]
    linarith
  rw [hd_eq A C hAC, hd_eq A B hAB, hd_eq B C hBC,
    huAC, huAB, huBC, h_AsC, h_CsA, h_AsB, h_BsA, h_BsC, h_CsB]
  exact jaccard_tri_alg a b c x y z w ha hb hc hx hy hz hw hpAB hpBC hpAC

/-- **Suite 4 (`Methods -> TrustAffinityNet & Dataset`, `Results -> Structure-based screening`)**:
    (1) GIN graph-level sum pooling is strictly invariant under any atom permutation `sigma`;
    (2) Softmax attention weights are strictly positive, sum to `1`, are shift-invariant, and keep
        the attention-pooled output inside `[-M, M]` whenever `|v_i| <= M`;
    (3) Tanimoto similarity satisfies `[0, 1]`, symmetry, self-identity, full Jaccard metric
        triangle inequality, and `T <= 0.4 <-> d_J >= 0.6`;
    (4) Docking-score affine z-score alignment strictly preserves ordering, exact target mean/variance,
        and Pearson correlation `pearsonR`;
    (5) Sharp Enrichment Factor upper bound `EF <= min(N/nTop, N/hitsTotal)` (`<= 1000` at `0.1%`)
        and exact screening speedups (`100x` vs. KarmaDock, `3000x` vs. AutoDock Vina, `< 3 h`
        for `10^6` pairs). -/
theorem solution_trustaffinity_architecture_and_ood_split :
    (∀ {V d : ℕ} (σ : Equiv.Perm (Fin V)) (h : Fin V → Fin d → ℝ),
      ginSumPool (fun v => h (σ v)) = ginSumPool h) ∧
    (∀ {L : ℕ} (_hL : 0 < L) (s v : Fin L → ℝ) (c M : ℝ),
      (∀ i, 0 < softmaxWeight s i) ∧
      (∑ i : Fin L, softmaxWeight s i = 1) ∧
      (∀ i, softmaxWeight (fun j => s j + c) i = softmaxWeight s i) ∧
      ((∀ i, |v i| ≤ M) → |∑ i : Fin L, softmaxWeight s i * v i| ≤ M)) ∧
    (∀ {α : Type*} [DecidableEq α] (A B C : Finset α),
      0 ≤ tanimoto A B ∧ tanimoto A B ≤ 1 ∧
      tanimoto A B = tanimoto B A ∧ tanimoto A A = 1 ∧
      ((A ∪ B).Nonempty → (B ∪ C).Nonempty → (A ∪ C).Nonempty →
        jaccardDist A C ≤ jaccardDist A B + jaccardDist B C) ∧
      (tanimoto A B ≤ 4 / 10 ↔ 6 / 10 ≤ jaccardDist A B)) ∧
    (∀ {n : ℕ} (_hn : 0 < n) (μy σy : ℝ) (s y : Fin n → ℝ),
      0 < σy → 0 < sampleVar1D s → 0 < sampleVar1D y →
      let μs := sampleMean1D s
      let σs := Real.sqrt (sampleVar1D s)
      let s' : Fin n → ℝ := fun i => alignScore μy σy μs σs (s i)
      (∀ i j, s' i < s' j ↔ s i < s j) ∧
      sampleMean1D s' = μy ∧
      sampleVar1D s' = σy ^ 2 ∧
      pearsonR s' y = pearsonR s y) ∧
    (∀ (hitsTop nTop hitsTotal N : ℝ),
      0 ≤ hitsTop → hitsTop ≤ nTop → hitsTop ≤ hitsTotal →
      0 < nTop → nTop ≤ N → 0 < hitsTotal →
      0 ≤ enrichmentFactor hitsTop nTop hitsTotal N ∧
      enrichmentFactor hitsTop nTop hitsTotal N ≤ min (N / nTop) (N / hitsTotal)) ∧
    (witnessBadkul2025.karmaDockSecPerPair / witnessBadkul2025.emosaicSecPerPair = 100 ∧
      witnessBadkul2025.autoDockSecPerPair / witnessBadkul2025.emosaicSecPerPair = 3000 ∧
      (1000000 : ℝ) * witnessBadkul2025.emosaicSecPerPair < 3 * 3600) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) GIN sum-pooling permutation invariance
    intro V d σ h
    ext j
    unfold ginSumPool
    exact Equiv.sum_comp σ (fun v => h v j)
  · -- (2) Softmax attention simplex, shift invariance, and convex-hull bound
    intro L hL s v c M
    have hZ : 0 < ∑ j : Fin L, Real.exp (s j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos (s j)) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    have hZne : ∑ j : Fin L, Real.exp (s j) ≠ 0 := ne_of_gt hZ
    have hpos : ∀ i, 0 < softmaxWeight s i := fun i => div_pos (Real.exp_pos (s i)) hZ
    have hsum1 : ∑ i : Fin L, softmaxWeight s i = 1 := by
      unfold softmaxWeight
      rw [← Finset.sum_div, div_self hZne]
    refine ⟨hpos, hsum1, ?_, ?_⟩
    · intro i
      unfold softmaxWeight
      simp_rw [Real.exp_add]
      rw [← Finset.sum_mul]
      have hec : Real.exp c ≠ 0 := ne_of_gt (Real.exp_pos c)
      field_simp [hZne, hec]
    · intro hM
      calc
        |∑ i : Fin L, softmaxWeight s i * v i|
            ≤ ∑ i : Fin L, |softmaxWeight s i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin L, softmaxWeight s i * |v i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_of_pos (hpos i)]
        _ ≤ ∑ i : Fin L, softmaxWeight s i * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (le_of_lt (hpos i))
        _ = (∑ i : Fin L, softmaxWeight s i) * M := by rw [← Finset.sum_mul]
        _ = M := by rw [hsum1, one_mul]
  · -- (3) Tanimoto & Jaccard metric properties
    intro α _ A B C
    refine ⟨?_, ?_, ?_, ?_, jaccard_triangle_aux A B C, ?_⟩
    · unfold tanimoto
      split_ifs <;> positivity
    · unfold tanimoto
      split_ifs with h0
      · norm_num
      · have hpos : (0 : ℝ) < ((A ∪ B).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [div_le_one hpos]
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
    · unfold tanimoto
      rw [Finset.union_comm, Finset.inter_comm]
    · unfold tanimoto
      rw [Finset.union_idempotent, Finset.inter_self]
      split_ifs with h0
      · rfl
      · exact div_self (Nat.cast_ne_zero.mpr h0)
    · unfold jaccardDist
      constructor <;> intro h <;> linarith
  · -- (4) Docking-score affine z-score alignment invariants
    intro n hn μy σy s y hσy hVs hVy
    dsimp only
    set μs := sampleMean1D s
    set σs := Real.sqrt (sampleVar1D s)
    have hσs : 0 < σs := Real.sqrt_pos.mpr hVs
    have hratio : 0 < σy / σs := div_pos hσy hσs
    have hmean' : sampleMean1D (fun i => alignScore μy σy μs σs (s i)) = μy := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      unfold sampleMean1D alignScore
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_sub_sampleMean1D hn s]
      field_simp [hn_ne]
      ring
    have hdev : ∀ i : Fin n, alignScore μy σy μs σs (s i) - μy = (σy / σs) * (s i - μs) := by
      intro i; unfold alignScore; ring
    have hvar' : sampleVar1D (fun i => alignScore μy σy μs σs (s i)) = σy ^ 2 := by
      unfold sampleVar1D sampleCov1D
      simp_rw [hmean', hdev]
      have hpull : ∑ i : Fin n, ((σy / σs) * (s i - μs)) * ((σy / σs) * (s i - μs)) =
          (σy / σs) ^ 2 * ∑ i : Fin n, (s i - μs) * (s i - μs) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      have hVs_eq : (1 / (n : ℝ)) * ∑ i : Fin n, (s i - μs) * (s i - μs) = sampleVar1D s := rfl
      have hsq : σs ^ 2 = sampleVar1D s := Real.sq_sqrt (le_of_lt hVs)
      have hσs_ne : σs ≠ 0 := ne_of_gt hσs
      calc
        (1 / (n : ℝ)) * ((σy / σs) ^ 2 * ∑ i : Fin n, (s i - μs) * (s i - μs))
            = (σy / σs) ^ 2 * sampleVar1D s := by rw [← hVs_eq]; ring
        _ = (σy / σs) ^ 2 * σs ^ 2 := by rw [hsq]
        _ = σy ^ 2 := by field_simp [hσs_ne]
    refine ⟨?_, hmean', hvar', ?_⟩
    · intro i j
      unfold alignScore
      constructor <;> intro h <;> nlinarith
    · unfold pearsonR
      have hcov' : sampleCov1D (fun i => alignScore μy σy μs σs (s i)) y =
          (σy / σs) * sampleCov1D s y := by
        unfold sampleCov1D
        simp_rw [hmean', hdev]
        have hpull : ∑ i : Fin n, ((σy / σs) * (s i - μs)) * (y i - sampleMean1D y) =
            (σy / σs) * ∑ i : Fin n, (s i - μs) * (y i - sampleMean1D y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull]
        ring
      rw [hcov', hvar', Real.sqrt_mul (sq_nonneg σy), Real.sqrt_sq (le_of_lt hσy),
        Real.sqrt_mul (le_of_lt hVs)]
      have hσy_ne : σy ≠ 0 := ne_of_gt hσy
      have hσs_ne : σs ≠ 0 := ne_of_gt hσs
      have hVy_ne : Real.sqrt (sampleVar1D y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hVy)
      change (σy / σs) * sampleCov1D s y / (σy * Real.sqrt (sampleVar1D y)) =
        sampleCov1D s y / (σs * Real.sqrt (sampleVar1D y))
      field_simp [hσy_ne, hσs_ne, hVy_ne]
  · -- (5) Enrichment factor sharp upper bound
    intro hitsTop nTop hitsTotal N hht0 hht_n hht_tot hnTop hnN htot
    unfold enrichmentFactor
    have hN : 0 < N := lt_of_lt_of_le hnTop hnN
    refine ⟨by positivity, le_min ?_ ?_⟩
    · have h1 : hitsTop / hitsTotal ≤ 1 := (div_le_one htot).mpr hht_tot
      have hrew : (hitsTop / nTop) / (hitsTotal / N) = (hitsTop / hitsTotal) * (N / nTop) := by
        field_simp [ne_of_gt hnTop, ne_of_gt htot, ne_of_gt hN]
      rw [hrew]
      nlinarith [div_pos hN hnTop]
    · have h1 : hitsTop / nTop ≤ 1 := (div_le_one hnTop).mpr hht_n
      have hrew : (hitsTop / nTop) / (hitsTotal / N) = (hitsTop / nTop) * (N / hitsTotal) := by
        field_simp [ne_of_gt hnTop, ne_of_gt htot, ne_of_gt hN]
      rw [hrew]
      nlinarith [div_pos hN htot]
  · -- (6) Screening throughput speedups and 10^6-pair runtime
    unfold witnessBadkul2025
    norm_num

/-! ### Theorem Suite 5: Multilabel Polypharmacology Metrics & Macro-vs-Micro Divergence -/

private lemma harmonicMean_mono {P1 P2 R1 R2 : ℝ}
    (hP1 : 0 < P1) (hR1 : 0 < R1) (hP : P1 ≤ P2) (hR : R1 ≤ R2) :
    harmonicMean P1 R1 ≤ harmonicMean P2 R2 := by
  unfold harmonicMean
  have hP2 : 0 < P2 := lt_of_lt_of_le hP1 hP
  have hR2 : 0 < R2 := lt_of_lt_of_le hR1 hR
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hdiff : 2 * P2 * R2 * (P1 + R1) - 2 * P1 * R1 * (P2 + R2) =
      2 * P1 * P2 * (R2 - R1) + 2 * R1 * R2 * (P2 - P1) := by ring
  nlinarith [mul_pos hP1 hP2, mul_pos hR1 hR2]

/-- **Suite 5 (`Methods -> Evaluation`, `Table 1`)**:
    (1) Exact algebraic identity `microF1 TP FP FN = harmonicMean (microPrecision TP FP) (microRecall TP FN)`;
    (2) Sharp harmonic-mean sandwich `min P R <= harmonicMean P R <= max P R` and AM-HM bound `<= (P + R) / 2`;
    (3) Monotonicity of harmonic mean in both arguments;
    (4) Exact elementwise complementarity `elemAccuracy + hammingLoss = 1` and `0 <= hammingLoss <= 1`;
    (5) Universal `< 100%` bound on relative reduction of any nonnegative loss (`relReduction <= 1`, `< 1` if `hNew > 0`);
    (6) Explicit macro-F1 Jensen witness `(9/10, 1/10)` and `(1/10, 9/10)` where macro-averaged
        `F1_macro = 9/50 < 1/2 = min(P_macro, R_macro)`, explaining the Table 1 discrepancy. -/
theorem solution_multilabel_polypharmacology_metrics :
    (∀ tp fp fn : ℝ, 0 < tp → 0 ≤ fp → 0 ≤ fn →
      microF1 tp fp fn = harmonicMean (microPrecision tp fp) (microRecall tp fn)) ∧
    (∀ P R : ℝ, 0 < P → 0 < R →
      min P R ≤ harmonicMean P R ∧ harmonicMean P R ≤ max P R ∧
      harmonicMean P R ≤ (P + R) / 2) ∧
    (∀ P1 P2 R1 R2 : ℝ, 0 < P1 → 0 < R1 → P1 ≤ P2 → R1 ≤ R2 →
      harmonicMean P1 R1 ≤ harmonicMean P2 R2) ∧
    (∀ tp fp fn tn : ℝ, 0 ≤ tp → 0 ≤ fp → 0 ≤ fn → 0 ≤ tn → 0 < tp + fp + fn + tn →
      elemAccuracy tp fp fn tn + hammingLoss tp fp fn tn = 1 ∧
      0 ≤ hammingLoss tp fp fn tn ∧ hammingLoss tp fp fn tn ≤ 1) ∧
    (∀ hBase hNew : ℝ, 0 < hBase → 0 ≤ hNew →
      relReduction hBase hNew ≤ 1 ∧ (0 < hNew → relReduction hBase hNew < 1)) ∧
    (let p1 : ℝ := 9 / 10; let r1 : ℝ := 1 / 10
     let p2 : ℝ := 1 / 10; let r2 : ℝ := 9 / 10
     let macroP := (p1 + p2) / 2
     let macroR := (r1 + r2) / 2
     let macroF1 := (harmonicMean p1 r1 + harmonicMean p2 r2) / 2
     macroP = 1 / 2 ∧ macroR = 1 / 2 ∧
     macroF1 = 9 / 50 ∧ macroF1 < min macroP macroR) := by
  refine ⟨?_, ?_, fun _ _ _ _ h1 h2 h3 h4 => harmonicMean_mono h1 h2 h3 h4, ?_, ?_, ?_⟩
  · -- (1) Micro-F1 = harmonic mean of micro-precision and micro-recall
    intro tp fp fn htp hfp hfn
    unfold microF1 harmonicMean microPrecision microRecall
    have h1 : tp + fp ≠ 0 := ne_of_gt (by linarith)
    have h2 : tp + fn ≠ 0 := ne_of_gt (by linarith)
    have h3 : 2 * tp + fp + fn ≠ 0 := ne_of_gt (by linarith)
    have h4 : tp / (tp + fp) + tp / (tp + fn) ≠ 0 :=
      ne_of_gt (add_pos (div_pos htp (by linarith)) (div_pos htp (by linarith)))
    field_simp [h1, h2, h3, h4]
    ring
  · -- (2) Sharp harmonic-mean sandwich & AM-HM
    intro P R hP hR
    unfold harmonicMean
    have hPR : 0 < P + R := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hPR]
      rcases le_total P R with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    · rw [div_le_iff₀ hPR]
      rcases le_total P R with hle | hle
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hle]; nlinarith
    · rw [div_le_div_iff₀ hPR (by norm_num)]
      nlinarith [sq_nonneg (P - R)]
  · -- (4) Complementarity & bounds of Hamming loss
    intro tp fp fn tn htp hfp hfn htn htot
    unfold elemAccuracy hammingLoss
    have hne : tp + fp + fn + tn ≠ 0 := ne_of_gt htot
    refine ⟨?_, by positivity, ?_⟩
    · field_simp [hne]
      ring
    · rw [div_le_one htot]
      linarith
  · -- (5) Universal <= 1 (< 1 if hNew > 0) relative reduction bound
    intro hBase hNew hB hN
    unfold relReduction
    refine ⟨?_, fun hpos => ?_⟩
    · rw [div_le_one hB]; linarith
    · rw [div_lt_one hB]; linarith
  · -- (6) Macro-F1 concavity / Jensen witness
    dsimp only
    unfold harmonicMean
    norm_num

/-! ### Theorem Suite 6: Quantitative Audit of Table 1 (All 16 GPCR & Kinase Rows) -/

/-- **Suite 6 (`Table 1`, `P27`)**:
    Complete exact audit of all 16 rows in Table 1:
    (1) On GPCRs, `eMOSAIC_T` strictly outperforms all 7 other models across all 5 metrics;
    (2) Exact GPCR relative improvements over second-best `BIND` (`Acc: 7/38`, `Prec: 12/77`,
        `Rec: 4/25 = 16%`, `F1: 11/76`, `HL true reduction: 5/8 = 62.5%`);
    (3) On Kinases, `eMOSAIC_T` strictly leads Accuracy (`0.76`) and Hamming loss (`0.24`, true
        reduction `1/13` vs. `BIND`), while `AutoDock` leads Recall (`0.79`), `BACPI` leads
        Precision (`0.68`), and `BIND` leads F1 (`0.63`);
    (4) Exact `Acc + HL <= 1` across all 16 rows (`= 1` on 13 rows, `0.99` on GPCR `eMOSAIC_T`
        and Kinase `KarmaDock`, `0.98` on Kinase `BIND`). -/
theorem solution_table1_polypharmacology_quantitative_audit :
    (∀ m : Model8, m ≠ .emosaicT →
      (gpcrRow m).acc < (gpcrRow .emosaicT).acc ∧
      (gpcrRow m).precVal < (gpcrRow .emosaicT).precVal ∧
      (gpcrRow m).recVal < (gpcrRow .emosaicT).recVal ∧
      (gpcrRow m).f1 < (gpcrRow .emosaicT).f1 ∧
      (gpcrRow .emosaicT).hl < (gpcrRow m).hl) ∧
    (((gpcrRow .emosaicT).acc - (gpcrRow .bind).acc) / (gpcrRow .bind).acc = 7 / 38 ∧
      ((gpcrRow .emosaicT).precVal - (gpcrRow .bind).precVal) / (gpcrRow .bind).precVal = 12 / 77 ∧
      ((gpcrRow .emosaicT).recVal - (gpcrRow .bind).recVal) / (gpcrRow .bind).recVal = 4 / 25 ∧
      ((gpcrRow .emosaicT).f1 - (gpcrRow .bind).f1) / (gpcrRow .bind).f1 = 11 / 76 ∧
      relReduction (gpcrRow .bind).hl (gpcrRow .emosaicT).hl = 5 / 8) ∧
    ((∀ m : Model8, m ≠ .emosaicT →
        (kinaseRow m).acc < (kinaseRow .emosaicT).acc ∧
        (kinaseRow .emosaicT).hl < (kinaseRow m).hl) ∧
      (∀ m : Model8, m ≠ .autoDock → (kinaseRow m).recVal < (kinaseRow .autoDock).recVal) ∧
      (∀ m : Model8, m ≠ .bacpi → (kinaseRow m).precVal < (kinaseRow .bacpi).precVal) ∧
      (∀ m : Model8, m ≠ .bind → (kinaseRow m).f1 < (kinaseRow .bind).f1) ∧
      relReduction (kinaseRow .bind).hl (kinaseRow .emosaicT).hl = 1 / 13) ∧
    ((∀ m : Model8, (gpcrRow m).acc + (gpcrRow m).hl ≤ 1 ∧
        (kinaseRow m).acc + (kinaseRow m).hl ≤ 1) ∧
      (gpcrRow .emosaicT).acc + (gpcrRow .emosaicT).hl = 99 / 100 ∧
      (kinaseRow .karmaDock).acc + (kinaseRow .karmaDock).hl = 99 / 100 ∧
      (kinaseRow .bind).acc + (kinaseRow .bind).hl = 98 / 100) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro m hm
    cases m <;> first | exact absurd rfl hm | (unfold gpcrRow; norm_num)
  · unfold gpcrRow relReduction; norm_num
  · intro m hm
    cases m <;> first | exact absurd rfl hm | (unfold kinaseRow; norm_num)
  · intro m hm
    cases m <;> first | exact absurd rfl hm | (unfold kinaseRow; norm_num)
  · intro m hm
    cases m <;> first | exact absurd rfl hm | (unfold kinaseRow; norm_num)
  · intro m hm
    cases m <;> first | exact absurd rfl hm | (unfold kinaseRow; norm_num)
  · unfold kinaseRow relReduction; norm_num
  · intro m
    cases m <;> (unfold gpcrRow kinaseRow; norm_num)
  · unfold gpcrRow; norm_num
  · unfold kinaseRow; norm_num
  · unfold kinaseRow; norm_num

/-! ### Theorem Suite 7: Verbatim Published Errata Audit (`PMC12798713.xml`) -/

private lemma microF1_rounding_impossibility {r : Table1Row}
    (hP : 1 / 200 < r.precVal) (hR : 1 / 200 < r.recVal)
    (hincon : roundedMicroF1Inconsistent r) :
    ¬∃ tp fp fn : ℝ, 0 < tp ∧ 0 ≤ fp ∧ 0 ≤ fn ∧
      |microPrecision tp fp - r.precVal| ≤ 1 / 200 ∧
      |microRecall tp fn - r.recVal| ≤ 1 / 200 ∧
      |microF1 tp fp fn - r.f1| ≤ 1 / 200 := by
  rintro ⟨tp, fp, fn, htp, hfp, hfn, hPerr, hRerr, hFerr⟩
  have hPlo : r.precVal - 1 / 200 ≤ microPrecision tp fp := by linarith [(abs_le.mp hPerr).1]
  have hRlo : r.recVal - 1 / 200 ≤ microRecall tp fn := by linarith [(abs_le.mp hRerr).1]
  have hFhi : microF1 tp fp fn ≤ r.f1 + 1 / 200 := by linarith [(abs_le.mp hFerr).2]
  have hmicro : microF1 tp fp fn = harmonicMean (microPrecision tp fp) (microRecall tp fn) :=
    solution_multilabel_polypharmacology_metrics.1 tp fp fn htp hfp hfn
  have hmono : harmonicMean (r.precVal - 1 / 200) (r.recVal - 1 / 200) ≤
      harmonicMean (microPrecision tp fp) (microRecall tp fn) :=
    harmonicMean_mono (by linarith) (by linarith) hPlo hRlo
  unfold roundedMicroF1Inconsistent at hincon
  linarith

/-- **Suite 7 (Verbatim Published Errata Audit Directly Verified in `PMC12798713.xml`)**:
    Proves all 4 genuine verbatim mathematical/statistical errata in Badkul et al. (2025):
    - **Erratum 1 (`P27`, `Table 1`)**: Impossible `166.7%` Hamming-loss reduction on GPCR
      (`relReduction (24/100) hNew <= 1 < 1667/1000` for every `hNew >= 0`; `166.7%` reduction
      forces negative loss `-4002/25000 < 0`), exact true GPCR reduction `5/8 = 62.5%` vs.
      inverted-denominator formula `invertedReduction (24/100) (9/100) = 5/3 in (16666/10000, 16667/10000)`,
      and exact parallel Kinase denominator inversion `1/13` (`7.69%`) vs. `1/12` (`8.33%`).
    - **Erratum 2 (`P26`, `P43`, `Table 1`)**: General rounding-impossibility theorem plus exact
      verification that all 13 violating rows of Table 1 fail `roundedMicroF1Inconsistent` (so no
      true micro-averaged counts can round within `± 0.005` to those 13 rows) and all 9
      strict-min-violating rows satisfy `roundedMinPRInconsistent`.
    - **Erratum 3 (`P27` vs. `Table 1`)**: `(kinaseRow .emosaicT).f1 = 62/100 < 63/100 = (kinaseRow .bind).f1`,
      directly refuting the text claim that `eMOSAIC_T` achieves the best Kinase F1 score.
    - **Erratum 4 (`P39` vs. `P41` & `P17`)**: Exact 1,000-fold (`10^3`, `+3` log-unit) `Ki -> pKi`
      unit shift `pKiLog10 K_uM - pKiLog10 (1000 * K_uM) = 3` and exact threshold mismatch
      (`pKiLog10 1000 = -3 != 0`, `pKiLog10 10000 = -4 != -1`, `pKiLog10 100000 = -5 != -2`,
      and `pKiLog10 K_nM > 0 <-> K_nM < 1`, `> -1 <-> K_nM < 10`, `> -2 <-> K_nM < 100`). -/
theorem solution_verbatim_published_errata_audit :
    -- Erratum 1: Impossible 166.7% Hamming-loss reduction & denominator inversion
    ((∀ hNew : ℝ, 0 ≤ hNew → relReduction (24 / 100) hNew < 1667 / 1000) ∧
      (24 / 100 : ℝ) * (1 - 1667 / 1000) < 0 ∧
      relReduction (gpcrRow .bind).hl (gpcrRow .emosaicT).hl = 5 / 8 ∧
      invertedReduction (gpcrRow .bind).hl (gpcrRow .emosaicT).hl = 5 / 3 ∧
      relReduction (kinaseRow .bind).hl (kinaseRow .emosaicT).hl = 1 / 13 ∧
      invertedReduction (kinaseRow .bind).hl (kinaseRow .emosaicT).hl = 1 / 12) ∧
    -- Erratum 2: Micro-F1 harmonic-mean impossibility across 13/16 Table 1 rows (9/16 below min)
    ((∀ r : Table1Row, 1 / 200 < r.precVal → 1 / 200 < r.recVal → roundedMicroF1Inconsistent r →
        ¬∃ tp fp fn : ℝ, 0 < tp ∧ 0 ≤ fp ∧ 0 ≤ fn ∧
          |microPrecision tp fp - r.precVal| ≤ 1 / 200 ∧
          |microRecall tp fn - r.recVal| ≤ 1 / 200 ∧
          |microF1 tp fp fn - r.f1| ≤ 1 / 200) ∧
      (roundedMicroF1Inconsistent (gpcrRow .autoDock) ∧
       roundedMicroF1Inconsistent (gpcrRow .karmaDock) ∧
       roundedMicroF1Inconsistent (gpcrRow .ehign) ∧
       roundedMicroF1Inconsistent (gpcrRow .deepPurpose) ∧
       roundedMicroF1Inconsistent (gpcrRow .deepDTA) ∧
       roundedMicroF1Inconsistent (gpcrRow .bacpi) ∧
       roundedMicroF1Inconsistent (kinaseRow .autoDock) ∧
       roundedMicroF1Inconsistent (kinaseRow .karmaDock) ∧
       roundedMicroF1Inconsistent (kinaseRow .ehign) ∧
       roundedMicroF1Inconsistent (kinaseRow .deepPurpose) ∧
       roundedMicroF1Inconsistent (kinaseRow .deepDTA) ∧
       roundedMicroF1Inconsistent (kinaseRow .bacpi) ∧
       roundedMicroF1Inconsistent (kinaseRow .emosaicT)) ∧
      (roundedMinPRInconsistent (gpcrRow .karmaDock) ∧
       roundedMinPRInconsistent (gpcrRow .ehign) ∧
       roundedMinPRInconsistent (gpcrRow .bacpi) ∧
       roundedMinPRInconsistent (kinaseRow .karmaDock) ∧
       roundedMinPRInconsistent (kinaseRow .ehign) ∧
       roundedMinPRInconsistent (kinaseRow .deepPurpose) ∧
       roundedMinPRInconsistent (kinaseRow .deepDTA) ∧
       roundedMinPRInconsistent (kinaseRow .bacpi) ∧
       roundedMinPRInconsistent (kinaseRow .emosaicT))) ∧
    -- Erratum 3: Self-contradictory Kinase best-F1 text claim vs. Table 1
    ((kinaseRow .emosaicT).f1 < (kinaseRow .bind).f1) ∧
    -- Erratum 4: 1,000-fold (3 log-unit) Ki -> pKi unit contradiction (nM vs uM vs M)
    ((∀ KuM : ℝ, 0 < KuM → pKiLog10 KuM - pKiLog10 (1000 * KuM) = 3) ∧
      (∀ KnM : ℝ, 0 < KnM → pKiLog10 (KnM / 10 ^ 9) - pKiLog10 KnM = 9) ∧
      pKiLog10 1000 = -3 ∧ pKiLog10 10000 = -4 ∧ pKiLog10 100000 = -5 ∧
      (∀ KnM : ℝ, 0 < KnM →
        (pKiLog10 KnM > 0 ↔ KnM < 1) ∧
        (pKiLog10 KnM > -1 ↔ KnM < 10) ∧
        (pKiLog10 KnM > -2 ↔ KnM < 100))) := by
  refine ⟨?_, ⟨fun r h1 h2 h3 => microF1_rounding_impossibility h1 h2 h3, ?_, ?_⟩, ?_, ?_⟩
  · -- Erratum 1
    refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro hNew hnn
      have hle : relReduction (24 / 100) hNew ≤ 1 :=
        (solution_multilabel_polypharmacology_metrics.2.2.2.2.1 (24 / 100) hNew
          (by norm_num) hnn).1
      linarith
    · unfold relReduction gpcrRow; norm_num
    · unfold invertedReduction gpcrRow; norm_num
    · unfold relReduction kinaseRow; norm_num
    · unfold invertedReduction kinaseRow; norm_num
  · -- Erratum 2a: all 13 harmonic-mean violating rows
    unfold roundedMicroF1Inconsistent harmonicMean gpcrRow kinaseRow
    norm_num
  · -- Erratum 2b: all 9 strict-min violating rows
    unfold roundedMinPRInconsistent gpcrRow kinaseRow
    norm_num
  · -- Erratum 3: Kinase F1 0.62 < 0.63
    unfold kinaseRow; norm_num
  · -- Erratum 4: nM vs uM vs M unit shifts & thresholds
    have hlog10_pow : ∀ k : ℕ, pKiLog10 ((10 : ℝ) ^ k) = -(k : ℝ) := fun k => by
      unfold pKiLog10
      rw [Real.log_pow]
      field_simp [log_ten_ne_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro KuM hK
      unfold pKiLog10
      rw [Real.log_mul (by norm_num) (ne_of_gt hK)]
      have h1000 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h1000, Real.log_pow]
      push_cast
      field_simp [log_ten_ne_zero]
      ring
    · intro KnM hK
      unfold pKiLog10
      rw [Real.log_div (ne_of_gt hK) (by positivity), Real.log_pow]
      push_cast
      field_simp [log_ten_ne_zero]
      ring
    · have h : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h, hlog10_pow 3]; norm_num
    · have h : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h, hlog10_pow 4]; norm_num
    · have h : (100000 : ℝ) = (10 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h, hlog10_pow 5]; norm_num
    · intro KnM hK
      have hiff : ∀ k : ℕ, pKiLog10 KnM > -(k : ℝ) ↔ KnM < (10 : ℝ) ^ k := fun k => by
        unfold pKiLog10
        have h10k : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
        constructor
        · intro hgt
          have hlt : Real.log KnM / Real.log 10 < (k : ℝ) := by linarith
          have hlog : Real.log KnM < Real.log ((10 : ℝ) ^ k) := by
            rw [Real.log_pow]
            exact (div_lt_iff₀ log_ten_pos).mp hlt
          exact (Real.log_lt_log_iff hK h10k).mp hlog
        · intro hlt
          have hlog : Real.log KnM < Real.log ((10 : ℝ) ^ k) :=
            (Real.log_lt_log_iff hK h10k).mpr hlt
          rw [Real.log_pow] at hlog
          have hdiv : Real.log KnM / Real.log 10 < (k : ℝ) :=
            (div_lt_iff₀ log_ten_pos).mpr hlog
          linarith
      refine ⟨?_, ?_, ?_⟩
      · simpa using hiff 0
      · simpa using hiff 1
      · simpa [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] using hiff 2

end

end BioProblems.MultimodalOODDrugUncertainty
