import BioProblems.Statements.FunctionalHybridFactorImaging
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formal Proofs for Functional Hybrid Factor Regression Model in Neuroimaging

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and
auditing C. Huang & H. Zhu (2022), *Biometrika* 109(4):1133–1148, PMC9754099,
PMID:36531154, DOI:10.1093/biomet/asac007:

1. `solution_orthogonal_projection_and_confounding_bias`
2. `solution_local_linear_smoother_and_fd10_erratum`
3. `solution_svd_subspace_and_identifiability_errata`
4. `solution_step3_identification_and_a6_bias_invariance`
5. `solution_block_ols_fwl_blue_and_m_dimension_erratum`
6. `solution_theorem1_scaling_and_scb_sign_errata`
7. `solution_wald_test_power_rate_and_adni_audit`
-/

namespace BioProblems.FunctionalHybridFactorImaging

noncomputable section

open Matrix Finset

/-! ### Helper lemmas for matrix algebra, Frobenius norms, and Kronecker products -/

private lemma frobNormSq_eq_sum_diag_transpose_mul {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobNormSq A = ∑ j : Fin k, (Aᵀ * A) j j := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobNormSq_add_orth {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ)
    (hAB : Aᵀ * B = 0) :
    frobNormSq (A + B) = frobNormSq A + frobNormSq B := by
  have hBA : Bᵀ * A = 0 := by
    have h := congr_arg Matrix.transpose hAB
    simpa [Matrix.transpose_mul] using h
  rw [frobNormSq_eq_sum_diag_transpose_mul, frobNormSq_eq_sum_diag_transpose_mul,
    frobNormSq_eq_sum_diag_transpose_mul]
  have hexp : (A + B)ᵀ * (A + B) = Aᵀ * A + Bᵀ * B := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAB, hBA]
    simp
  rw [hexp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp

private lemma isPSD_transpose_mul_self {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    isPSD (Aᵀ * A) := by
  intro v
  have h : dotProduct v ((Aᵀ * A).mulVec v) = ∑ i : Fin m, (A.mulVec v i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [h]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma isPSD_conj {m k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : isPSD S)
    (K : Matrix (Fin m) (Fin k) ℝ) : isPSD (K * S * Kᵀ) := by
  intro v
  have h : dotProduct v ((K * S * Kᵀ).mulVec v) =
      dotProduct (Kᵀ.mulVec v) (S.mulVec (Kᵀ.mulVec v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h]
  exact hS (Kᵀ.mulVec v)

private lemma matrix_mul_sum {m k l ι : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (F : Fin ι → Matrix (Fin k) (Fin l) ℝ) :
    A * (∑ i : Fin ι, F i) = ∑ i : Fin ι, A * F i := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma sum_matrix_mul {m k l ι : ℕ} (F : Fin ι → Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin l) ℝ) :
    (∑ i : Fin ι, F i) * B = ∑ i : Fin ι, F i * B := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ### Suite 1: Orthogonalized Confounder Projection & Confounding Bias (Eqs. 1–3) -/

/-- **Theorem 1 (Orthogonal Confounder Projection & Naive MVCM Confounding Bias, Eqs. 1–3)**:
For arbitrary finite dimensions `(n, p, q, J)` and full-column-rank covariate design `X` with
Gram inverse `GX = (X^T X)^{-1}`:
1. Both `P_X = X GX X^T` and `I_n - P_X` are symmetric, idempotent, and mutually orthogonal;
2. The orthogonalized reparameterization Eq. (3) `X B*(s) + Z* Gamma(s)` equals Eq. (1)
   `X B(s) + Z Gamma(s)` identically;
3. `X^T Z* = 0` and `(Z*)^T X = 0`;
4. The Frobenius energy decomposes orthogonally by Pythagoras:
   `||X B* + Z* Gamma||_F^2 = ||X B*||_F^2 + ||Z* Gamma||_F^2`;
5. Naive MVCM (Eq. 2, Zhu et al. 2012) estimates `B*(s)` instead of `B(s)`, with exact bias
   `GX X^T Z Gamma(s)` that vanishes iff `X^T Z Gamma(s) = 0`;
6. Any latent direction `Z v` lying in `col(X)` is annihilated by `Z*` (collinearity rank drop). -/
theorem solution_orthogonal_projection_and_confounding_bias
    {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin p) (Fin J) ℝ) (Gamma : Matrix (Fin q) (Fin J) ℝ)
    (hGX : GX * (Xᵀ * X) = 1) (hGX_r : (Xᵀ * X) * GX = 1) (hGX_sym : GXᵀ = GX) :
    ((projX X GX)ᵀ = projX X GX ∧ projX X GX * projX X GX = projX X GX) ∧
    ((orthProjX X GX)ᵀ = orthProjX X GX ∧ orthProjX X GX * orthProjX X GX = orthProjX X GX) ∧
    (projX X GX * orthProjX X GX = 0 ∧ orthProjX X GX * projX X GX = 0) ∧
    (X * BStar X GX Z B Gamma + ZStar X GX Z * Gamma = fhfrmMean X B Z Gamma) ∧
    (Xᵀ * ZStar X GX Z = 0 ∧ (ZStar X GX Z)ᵀ * X = 0) ∧
    (frobNormSq (X * BStar X GX Z B Gamma + ZStar X GX Z * Gamma) =
      frobNormSq (X * BStar X GX Z B Gamma) + frobNormSq (ZStar X GX Z * Gamma)) ∧
    (GX * Xᵀ * fhfrmMean X B Z Gamma = BStar X GX Z B Gamma) ∧
    (confoundingBias X GX Z Gamma = 0 ↔ Xᵀ * Z * Gamma = 0) ∧
    (∀ (u : Fin p → ℝ) (v : Fin q → ℝ),
      Z.mulVec v = X.mulVec u → (ZStar X GX Z).mulVec v = 0) := by
  have hP_sym : (projX X GX)ᵀ = projX X GX := by
    unfold projX
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGX_sym,
      Matrix.mul_assoc]
  have hP_idem : projX X GX * projX X GX = projX X GX := by
    unfold projX
    calc
      X * GX * Xᵀ * (X * GX * Xᵀ)
          = X * (GX * (Xᵀ * X)) * GX * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = X * GX * Xᵀ := by rw [hGX, Matrix.mul_one]
  have hQ_sym : (orthProjX X GX)ᵀ = orthProjX X GX := by
    unfold orthProjX
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP_sym]
  have hQ_idem : orthProjX X GX * orthProjX X GX = orthProjX X GX := by
    unfold orthProjX
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP_idem]
    abel
  have hPQ : projX X GX * orthProjX X GX = 0 := by
    unfold orthProjX
    rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have hQP : orthProjX X GX * projX X GX = 0 := by
    unfold orthProjX
    rw [Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self]
  have hXtQ : Xᵀ * orthProjX X GX = 0 := by
    unfold orthProjX projX
    rw [Matrix.mul_sub, Matrix.mul_one]
    have h : Xᵀ * (X * GX * Xᵀ) = Xᵀ := by
      calc
        Xᵀ * (X * GX * Xᵀ) = ((Xᵀ * X) * GX) * Xᵀ := by simp only [Matrix.mul_assoc]
        _ = Xᵀ := by rw [hGX_r, Matrix.one_mul]
    rw [h, sub_self]
  have hXtZstar : Xᵀ * ZStar X GX Z = 0 := by
    unfold ZStar
    rw [← Matrix.mul_assoc, hXtQ, Matrix.zero_mul]
  have hZstarX : (ZStar X GX Z)ᵀ * X = 0 := by
    have h := congr_arg Matrix.transpose hXtZstar
    simpa [Matrix.transpose_mul] using h
  have hReparam : X * BStar X GX Z B Gamma + ZStar X GX Z * Gamma = fhfrmMean X B Z Gamma := by
    unfold BStar confoundingBias ZStar orthProjX projX fhfrmMean
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hPyth : frobNormSq (X * BStar X GX Z B Gamma + ZStar X GX Z * Gamma) =
      frobNormSq (X * BStar X GX Z B Gamma) + frobNormSq (ZStar X GX Z * Gamma) := by
    apply frobNormSq_add_orth
    calc
      (X * BStar X GX Z B Gamma)ᵀ * (ZStar X GX Z * Gamma)
          = (BStar X GX Z B Gamma)ᵀ * (Xᵀ * ZStar X GX Z) * Gamma := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hXtZstar, Matrix.mul_zero, Matrix.zero_mul]
  have hNaive : GX * Xᵀ * fhfrmMean X B Z Gamma = BStar X GX Z B Gamma := by
    unfold fhfrmMean BStar confoundingBias
    rw [Matrix.mul_add]
    have h1 : GX * Xᵀ * (X * B) = B := by
      calc
        GX * Xᵀ * (X * B) = (GX * (Xᵀ * X)) * B := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hGX, Matrix.one_mul]
    rw [h1]
    simp only [Matrix.mul_assoc]
  have hBiasIff : confoundingBias X GX Z Gamma = 0 ↔ Xᵀ * Z * Gamma = 0 := by
    unfold confoundingBias
    constructor
    · intro h
      have hmul := congr_arg (fun M => (Xᵀ * X) * M) h
      simp only [Matrix.mul_zero] at hmul
      calc
        Xᵀ * Z * Gamma = ((Xᵀ * X) * GX) * (Xᵀ * Z * Gamma) := by rw [hGX_r, Matrix.one_mul]
        _ = (Xᵀ * X) * (GX * Xᵀ * Z * Gamma) := by simp only [Matrix.mul_assoc]
        _ = 0 := hmul
    · intro h
      calc
        GX * Xᵀ * Z * Gamma = GX * (Xᵀ * Z * Gamma) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero]
  have hColDrop : ∀ (u : Fin p → ℝ) (v : Fin q → ℝ),
      Z.mulVec v = X.mulVec u → (ZStar X GX Z).mulVec v = 0 := by
    intro u v huv
    unfold ZStar
    rw [← Matrix.mulVec_mulVec, huv, Matrix.mulVec_mulVec]
    have hQX : orthProjX X GX * X = 0 := by
      unfold orthProjX projX
      rw [Matrix.sub_mul, Matrix.one_mul]
      calc
        X - X * GX * Xᵀ * X = X - X * (GX * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hGX, Matrix.mul_one, sub_self]
    rw [hQX, Matrix.zero_mulVec]
  exact ⟨⟨hP_sym, hP_idem⟩, ⟨hQ_sym, hQ_idem⟩, ⟨hPQ, hQP⟩, hReparam,
    ⟨hXtZstar, hZstarX⟩, hPyth, hNaive, hBiasIff, hColDrop⟩

/-! ### Suite 2: Local Linear Kernel Smoother (Eq. 4) & Published Erratum 3 (FD10) -/

private lemma localLinearWeight_moment_gen {d nv : ℕ}
    (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (SnInv : Matrix (Option (Fin d)) (Option (Fin d)) ℝ)
    (w : Fin nv → ℝ) (delta : Fin nv → Fin d → ℝ)
    (hSn : SnInv * localGram Hinv w delta = 1) (c : Option (Fin d)) :
    ∑ k : Fin nv, localLinearWeight Hinv SnInv w delta k * localDesignVec Hinv (delta k) c =
      (1 : Matrix (Option (Fin d)) (Option (Fin d)) ℝ) none c := by
  have h1 := congr_fun (congr_fun hSn none) c
  rw [Matrix.mul_apply] at h1
  unfold localLinearWeight
  calc
    ∑ k : Fin nv,
        (∑ r : Option (Fin d), SnInv none r * (w k * localDesignVec Hinv (delta k) r)) *
          localDesignVec Hinv (delta k) c
        = ∑ k : Fin nv, ∑ r : Option (Fin d),
            SnInv none r * (w k * localDesignVec Hinv (delta k) r *
              localDesignVec Hinv (delta k) c) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r : Option (Fin d), ∑ k : Fin nv,
          SnInv none r * (w k * localDesignVec Hinv (delta k) r *
            localDesignVec Hinv (delta k) c) := Finset.sum_comm
    _ = ∑ r : Option (Fin d), SnInv none r * localGram Hinv w delta r c := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]; rfl
    _ = (1 : Matrix (Option (Fin d)) (Option (Fin d)) ℝ) none c := h1

/-- **Theorem 2 (Local Linear Kernel Smoother & Published Erratum 3 in FD10 / M10)**:
For arbitrary spatial dimension `d`, grid size `nv`, invertible bandwidth `H`, and invertible
local Gram matrix `S_n(s)`:
1. Exact zero-order moment (partition of unity): `sum_k rho_k = 1`;
2. Exact first-order moment (linear annihilation): `sum_k rho_k (s_k - s) = 0`;
3. Exact affine reproduction: `sum_k rho_k (a_0 + <g, s_k - s>) = a_0`;
4. Exact quadratic bias remainder for any Hessian `Hess`;
5. Exact orthogonal confounder annihilation in Eq. (4): `Z* Gamma(s_k)` drops out identically;
6. **Published Erratum 3 (FD10 / M10)**: Omitting index `k` on `s` collapses `etaHatPub`
   identically to the unsmoothed residual `resAtS` (retaining 100% of measurement error),
   whereas repaired `etaHatRep` with nonnegative weights supported on `>= 2` grid points strictly
   reduces measurement-error variance (`1/nv <= sum_k rho_k^2 < 1`). -/
theorem solution_local_linear_smoother_and_fd10_erratum
    {d nv n p q J : ℕ} (H Hinv : Matrix (Fin d) (Fin d) ℝ)
    (SnInv : Matrix (Option (Fin d)) (Option (Fin d)) ℝ)
    (w : Fin nv → ℝ) (delta : Fin nv → Fin d → ℝ)
    (hH : H * Hinv = 1) (hSn : SnInv * localGram Hinv w delta = 1) :
    let rho := localLinearWeight Hinv SnInv w delta
    (∑ k : Fin nv, rho k = 1) ∧
    (∀ a : Fin d, ∑ k : Fin nv, rho k * delta k a = 0) ∧
    (∀ (a0 : ℝ) (g : Fin d → ℝ),
      ∑ k : Fin nv, rho k * (a0 + dotProduct g (delta k)) = a0) ∧
    (∀ (a0 : ℝ) (g : Fin d → ℝ) (Hess : Matrix (Fin d) (Fin d) ℝ),
      (∑ k : Fin nv, rho k *
        (a0 + dotProduct g (delta k) +
          (1 / 2) * dotProduct (delta k) (Hess.mulVec (delta k)))) - a0 =
      (1 / 2) * ∑ k : Fin nv, rho k * dotProduct (delta k) (Hess.mulVec (delta k))) ∧
    (∀ (X : Matrix (Fin n) (Fin p) ℝ) (GX : Matrix (Fin p) (Fin p) ℝ)
      (Z : Matrix (Fin n) (Fin q) ℝ)
      (Bst : Fin nv → Matrix (Fin p) (Fin J) ℝ)
      (Gam : Fin nv → Matrix (Fin q) (Fin J) ℝ)
      (E : Fin nv → Matrix (Fin n) (Fin J) ℝ),
      GX * (Xᵀ * X) = 1 → (Xᵀ * X) * GX = 1 →
      step1Estimator X GX rho (fun k => X * Bst k + ZStar X GX Z * Gam k + E k) =
        (∑ k : Fin nv, rho k • Bst k) + GX * Xᵀ * (∑ k : Fin nv, rho k • E k)) ∧
    (∀ (resAtS : Matrix (Fin n) (Fin J) ℝ), etaHatPub rho resAtS = resAtS) ∧
    ((∀ k : Fin nv, 0 ≤ rho k) →
      (∃ k₁ k₂ : Fin nv, k₁ ≠ k₂ ∧ 0 < rho k₁ ∧ 0 < rho k₂) →
      ∑ k : Fin nv, (rho k) ^ 2 < 1) ∧
    (0 < nv → 1 / (nv : ℝ) ≤ ∑ k : Fin nv, (rho k) ^ 2) := by
  intro rho
  have hSum1 : ∑ k : Fin nv, rho k = 1 := by
    have h := localLinearWeight_moment_gen Hinv SnInv w delta hSn none
    simpa [rho, localDesignVec] using h
  have hScaledZero : ∀ b : Fin d, ∑ k : Fin nv, rho k * (Hinv.mulVec (delta k)) b = 0 := by
    intro b
    have h := localLinearWeight_moment_gen Hinv SnInv w delta hSn (some b)
    simpa [rho, localDesignVec] using h
  have hFirstZero : ∀ a : Fin d, ∑ k : Fin nv, rho k * delta k a = 0 := by
    intro a
    have hRec : ∀ k : Fin nv, delta k a = (H.mulVec (Hinv.mulVec (delta k))) a := by
      intro k
      rw [Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
    calc
      ∑ k : Fin nv, rho k * delta k a
          = ∑ k : Fin nv, rho k * (∑ b : Fin d, H a b * (Hinv.mulVec (delta k)) b) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hRec k, Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin nv, ∑ b : Fin d, H a b * (rho k * (Hinv.mulVec (delta k)) b) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin d, H a b * (∑ k : Fin nv, rho k * (Hinv.mulVec (delta k)) b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      _ = 0 := by
            simp [hScaledZero]
  have hAffine : ∀ (a0 : ℝ) (g : Fin d → ℝ),
      ∑ k : Fin nv, rho k * (a0 + dotProduct g (delta k)) = a0 := by
    intro a0 g
    calc
      ∑ k : Fin nv, rho k * (a0 + dotProduct g (delta k))
          = (∑ k : Fin nv, rho k * a0) + ∑ k : Fin nv, rho k * ∑ a : Fin d, g a * delta k a := by
              simp only [mul_add, Finset.sum_add_distrib, dotProduct]
      _ = (∑ k : Fin nv, rho k) * a0 +
            ∑ a : Fin d, g a * (∑ k : Fin nv, rho k * delta k a) := by
              congr 1
              · rw [Finset.sum_mul]
              · calc
                  ∑ k : Fin nv, rho k * ∑ a : Fin d, g a * delta k a
                      = ∑ k : Fin nv, ∑ a : Fin d, g a * (rho k * delta k a) := by
                          refine Finset.sum_congr rfl fun k _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun a _ => by ring
                  _ = ∑ a : Fin d, ∑ k : Fin nv, g a * (rho k * delta k a) := Finset.sum_comm
                  _ = ∑ a : Fin d, g a * ∑ k : Fin nv, rho k * delta k a := by
                          refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ = a0 := by simp [hSum1, hFirstZero]
  have hQuad : ∀ (a0 : ℝ) (g : Fin d → ℝ) (Hess : Matrix (Fin d) (Fin d) ℝ),
      (∑ k : Fin nv, rho k *
        (a0 + dotProduct g (delta k) +
          (1 / 2) * dotProduct (delta k) (Hess.mulVec (delta k)))) - a0 =
      (1 / 2) * ∑ k : Fin nv, rho k * dotProduct (delta k) (Hess.mulVec (delta k)) := by
    intro a0 g Hess
    have hsplit :
        ∑ k : Fin nv, rho k *
          (a0 + dotProduct g (delta k) +
            (1 / 2) * dotProduct (delta k) (Hess.mulVec (delta k))) =
        (∑ k : Fin nv, rho k * (a0 + dotProduct g (delta k))) +
          (1 / 2) * ∑ k : Fin nv, rho k * dotProduct (delta k) (Hess.mulVec (delta k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hAffine a0 g]
    ring
  have hAnnihilate : ∀ (X : Matrix (Fin n) (Fin p) ℝ) (GX : Matrix (Fin p) (Fin p) ℝ)
      (Z : Matrix (Fin n) (Fin q) ℝ)
      (Bst : Fin nv → Matrix (Fin p) (Fin J) ℝ)
      (Gam : Fin nv → Matrix (Fin q) (Fin J) ℝ)
      (E : Fin nv → Matrix (Fin n) (Fin J) ℝ),
      GX * (Xᵀ * X) = 1 → (Xᵀ * X) * GX = 1 →
      step1Estimator X GX rho (fun k => X * Bst k + ZStar X GX Z * Gam k + E k) =
        (∑ k : Fin nv, rho k • Bst k) + GX * Xᵀ * (∑ k : Fin nv, rho k • E k) := by
    intro X GX Z Bst Gam E hGX hGX_r
    have hXtZstar : Xᵀ * ZStar X GX Z = 0 := by
      unfold ZStar orthProjX projX
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
      have h : Xᵀ * (X * GX * Xᵀ * Z) = Xᵀ * Z := by
        calc
          Xᵀ * (X * GX * Xᵀ * Z) = ((Xᵀ * X) * GX) * (Xᵀ * Z) := by simp only [Matrix.mul_assoc]
          _ = Xᵀ * Z := by rw [hGX_r, Matrix.one_mul]
      rw [h, sub_self]
    unfold step1Estimator
    rw [matrix_mul_sum]
    have hterm : ∀ k : Fin nv,
        GX * Xᵀ * (rho k • (X * Bst k + ZStar X GX Z * Gam k + E k)) =
          rho k • Bst k + GX * Xᵀ * (rho k • E k) := by
      intro k
      rw [smul_add, smul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      have hB : GX * Xᵀ * (X * Bst k) = Bst k := by
        calc
          GX * Xᵀ * (X * Bst k) = (GX * (Xᵀ * X)) * Bst k := by simp only [Matrix.mul_assoc]
          _ = Bst k := by rw [hGX, Matrix.one_mul]
      have hZ : GX * Xᵀ * (ZStar X GX Z * Gam k) = 0 := by
        calc
          GX * Xᵀ * (ZStar X GX Z * Gam k) = GX * (Xᵀ * ZStar X GX Z) * Gam k := by
            simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hXtZstar, Matrix.mul_zero, Matrix.zero_mul]
      rw [hB, hZ, smul_zero, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, ← matrix_mul_sum]
  have hFD10 : ∀ (resAtS : Matrix (Fin n) (Fin J) ℝ), etaHatPub rho resAtS = resAtS := by
    intro resAtS
    unfold etaHatPub
    rw [← Finset.sum_smul, hSum1, one_smul]
  have hVarDrop : (∀ k : Fin nv, 0 ≤ rho k) →
      (∃ k₁ k₂ : Fin nv, k₁ ≠ k₂ ∧ 0 < rho k₁ ∧ 0 < rho k₂) →
      ∑ k : Fin nv, (rho k) ^ 2 < 1 := by
    rintro hnn ⟨k₁, k₂, hne, hk₁, hk₂⟩
    have hlt1 : ∀ k : Fin nv, rho k ≤ 1 := by
      intro k
      have hle := Finset.single_le_sum (f := rho) (fun i _ => hnn i) (Finset.mem_univ k)
      linarith
    have hlt_k₁ : rho k₁ < 1 := by
      have hpair : rho k₁ + rho k₂ ≤ ∑ k : Fin nv, rho k := by
        have hsub : ({k₁, k₂} : Finset (Fin nv)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
        rw [Finset.sum_pair hne] at hle
        exact hle
      linarith
    have hsq_le : ∀ k : Fin nv, (rho k) ^ 2 ≤ rho k := fun k => by
      nlinarith [hnn k, hlt1 k]
    have hsq_lt : (rho k₁) ^ 2 < rho k₁ := by nlinarith
    calc
      ∑ k : Fin nv, (rho k) ^ 2 < ∑ k : Fin nv, rho k :=
        Finset.sum_lt_sum (fun k _ => hsq_le k) ⟨k₁, Finset.mem_univ k₁, hsq_lt⟩
      _ = 1 := hSum1
  have hCS : 0 < nv → 1 / (nv : ℝ) ≤ ∑ k : Fin nv, (rho k) ^ 2 := by
    intro hnv
    have hnv_pos : (0 : ℝ) < (nv : ℝ) := Nat.cast_pos.mpr hnv
    have hnonneg : 0 ≤ ∑ k : Fin nv, (rho k - 1 / (nv : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have hexp : ∑ k : Fin nv, (rho k - 1 / (nv : ℝ)) ^ 2 =
        (∑ k : Fin nv, (rho k) ^ 2) - 1 / (nv : ℝ) := by
      have h1 : ∑ k : Fin nv, (rho k - 1 / (nv : ℝ)) ^ 2 =
          (∑ k : Fin nv, (rho k) ^ 2) - 2 / (nv : ℝ) * (∑ k : Fin nv, rho k) +
            ∑ _k : Fin nv, (1 / (nv : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hSum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnv_pos.ne']
      ring
    linarith
  exact ⟨hSum1, hFirstZero, hAffine, hQuad, hAnnihilate, hFD10, hVarDrop, hCS⟩

/-! ### Suite 3: SVD Subspace Recovery & Published Errata 1a–1b (Step 2 & M58) -/

/-- **Theorem 3 (Residual SVD Subspace Recovery & Published Errata 1a–1b)**:
1. **Eq. (5) Residual Mean**: `fhfrmMean X B Z Gamma - X B* = Z* Gamma` and `X^T (Z* Gamma) = 0`;
2. **Published Erratum 1a (Step 2 Orthonormal-`Q` Impossibility)**:
   - Any orthonormal `U = Z* Q` with orthogonal `Q` forces `(Z*)^T Z* = I_q`;
   - Concrete counterexample `ZstarCE1a`: no orthogonal `Q` makes `ZstarCE1a * Q` orthonormal;
     with the true whitening `QWhiten1a = [1/2]`, `alpha = Q^T gamma` distorts `U alpha` to
     `(1/4) Z* gamma`, whereas repaired `alpha = Q^{-1} gamma` restores `U alpha = Z* gamma`;
   - General repaired identity: for ANY invertible `Q in GL_q` (`Q * Qinv = 1`), setting
     `U = Z* Q`, `G = Z Q`, `A = Qinv * Gamma` satisfies `U A = Z* Gamma`, `G A = Z Gamma`,
     and Step 3's estimating equation FD7 `X B* + U A = X B + G A`.
3. **Published Erratum 1b (Section 2.3 M58 Scalar Frobenius Constraint Fails for `q >= 2`)**:
   - For `q = 1`, `(n * 1)^{-1} ||G||_F^2 = 1` pins scaling up to sign `c in {-1, 1}`;
   - For `q = 2`, explicit rational non-orthonormal `L = diag(7/5, 1/5)` preserves `G A`,
     preserves M58 (`(2*2)^{-1} ||G L||_F^2 = 1`), and preserves Assumption A6, yet `L` is
     NOT orthogonal;
   - Repaired matrix normalization `G^T G = n I_q` uniquely forces `L^T L = I_q`. -/
theorem solution_svd_subspace_and_identifiability_errata :
    (∀ {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (GX : Matrix (Fin p) (Fin p) ℝ)
      (Z : Matrix (Fin n) (Fin q) ℝ) (B : Matrix (Fin p) (Fin J) ℝ)
      (Gamma : Matrix (Fin q) (Fin J) ℝ),
      (Xᵀ * X) * GX = 1 →
      fhfrmMean X B Z Gamma - X * BStar X GX Z B Gamma = ZStar X GX Z * Gamma ∧
      Xᵀ * (ZStar X GX Z * Gamma) = 0) ∧
    (∀ {n q : ℕ} (U Zst : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin q) (Fin q) ℝ),
      isOrthonormalCols U → isOrthogonalMat Q → U = Zst * Q → Zstᵀ * Zst = 1) ∧
    (¬ ∃ Q : Matrix (Fin 1) (Fin 1) ℝ,
      isOrthogonalMat Q ∧ isOrthonormalCols (ZstarCE1a * Q)) ∧
    (isOrthonormalCols (ZstarCE1a * QWhiten1a) ∧
      (∀ Gamma : Matrix (Fin 1) (Fin 2) ℝ,
        (ZstarCE1a * QWhiten1a) * (QWhiten1aᵀ * Gamma) = (1 / 4 : ℝ) • (ZstarCE1a * Gamma)) ∧
      (∀ Gamma : Matrix (Fin 1) (Fin 2) ℝ,
        (ZstarCE1a * QWhiten1a) * (QWhiten1aInv * Gamma) = ZstarCE1a * Gamma)) ∧
    (∀ {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (GX : Matrix (Fin p) (Fin p) ℝ)
      (Z : Matrix (Fin n) (Fin q) ℝ) (B : Matrix (Fin p) (Fin J) ℝ)
      (Gamma : Matrix (Fin q) (Fin J) ℝ) (Q Qinv : Matrix (Fin q) (Fin q) ℝ),
      Q * Qinv = 1 →
      let U := ZStar X GX Z * Q
      let G := Z * Q
      let A := Qinv * Gamma
      U * A = ZStar X GX Z * Gamma ∧
      G * A = Z * Gamma ∧
      X * BStar X GX Z B Gamma + U * A = X * B + G * A) ∧
    (∀ {n : ℕ} (G : Matrix (Fin n) (Fin 1) ℝ) (c : ℝ),
      0 < n → scaledFrobNormSq G = 1 → scaledFrobNormSq (c • G) = 1 → c = 1 ∨ c = -1) ∧
    (scaledFrobNormSq GFrobWitness = 1 ∧
      LNonOrthWitness * LNonOrthWitnessInv = 1 ∧
      LNonOrthWitnessInv * LNonOrthWitness = 1 ∧
      scaledFrobNormSq (GFrobWitness * LNonOrthWitness) = 1 ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        (GFrobWitness * LNonOrthWitness) * (LNonOrthWitnessInv * A) = GFrobWitness * A) ∧
      (∀ {p J m : ℕ} (pi : Fin m → ℝ)
        (B : Fin m → Matrix (Fin p) (Fin J) ℝ) (A : Fin m → Matrix (Fin 2) (Fin J) ℝ),
        deltaBG pi B A = 0 → deltaBG pi B (fun k => LNonOrthWitnessInv * A k) = 0) ∧
      ¬ isOrthogonalMat LNonOrthWitness) ∧
    (∀ {n q : ℕ} (G : Matrix (Fin n) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ),
      0 < n → Gᵀ * G = (n : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) →
      (G * L)ᵀ * (G * L) = (n : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) →
      Lᵀ * L = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Eq. (5) residual mean & orthogonality
    intro n p q J X GX Z B Gamma hGX_r
    have hRep : X * BStar X GX Z B Gamma + ZStar X GX Z * Gamma = fhfrmMean X B Z Gamma := by
      unfold BStar confoundingBias ZStar orthProjX projX fhfrmMean
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    have hXtZ : Xᵀ * ZStar X GX Z = 0 := by
      unfold ZStar orthProjX projX
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
      have h : Xᵀ * (X * GX * Xᵀ * Z) = Xᵀ * Z := by
        calc
          Xᵀ * (X * GX * Xᵀ * Z) = ((Xᵀ * X) * GX) * (Xᵀ * Z) := by simp only [Matrix.mul_assoc]
          _ = Xᵀ * Z := by rw [hGX_r, Matrix.one_mul]
      rw [h, sub_self]
    refine ⟨?_, ?_⟩
    · rw [← hRep]; abel
    · rw [← Matrix.mul_assoc, hXtZ, Matrix.zero_mul]
  · -- Necessary condition for orthonormal Q
    intro n q U Zst Q hU hQ hEq
    have h1 : Qᵀ * (Zstᵀ * Zst) * Q = 1 := by
      calc
        Qᵀ * (Zstᵀ * Zst) * Q = (Zst * Q)ᵀ * (Zst * Q) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * U := by rw [← hEq]
        _ = 1 := hU
    calc
      Zstᵀ * Zst = 1 * (Zstᵀ * Zst) * 1 := by simp
      _ = (Q * Qᵀ) * (Zstᵀ * Zst) * (Q * Qᵀ) := by rw [hQ.2]
      _ = Q * (Qᵀ * (Zstᵀ * Zst) * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * 1 * Qᵀ := by rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hQ.2]
  · -- Counterexample for Erratum 1a
    rintro ⟨Q, hQ, hU⟩
    have hNorm : ZstarCE1aᵀ * ZstarCE1a = 1 := by
      have h1 : Qᵀ * (ZstarCE1aᵀ * ZstarCE1a) * Q = 1 := by
        calc
          Qᵀ * (ZstarCE1aᵀ * ZstarCE1a) * Q = (ZstarCE1a * Q)ᵀ * (ZstarCE1a * Q) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := hU
      calc
        ZstarCE1aᵀ * ZstarCE1a = 1 * (ZstarCE1aᵀ * ZstarCE1a) * 1 := by simp
        _ = (Q * Qᵀ) * (ZstarCE1aᵀ * ZstarCE1a) * (Q * Qᵀ) := by rw [hQ.2]
        _ = Q * (Qᵀ * (ZstarCE1aᵀ * ZstarCE1a) * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * 1 * Qᵀ := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hQ.2]
    have h00 := congr_fun (congr_fun hNorm 0) 0
    simp [ZstarCE1a, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num at h00
  · -- True whitening Q = 1/2: Q^T gamma fails by 1/4 while Q^{-1} gamma succeeds
    refine ⟨?_, ?_, ?_⟩
    · unfold isOrthonormalCols
      ext i j; fin_cases i; fin_cases j
      simp [ZstarCE1a, QWhiten1a, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num
    · intro Gamma
      have hQQ : QWhiten1a * QWhiten1aᵀ = !![(1 / 4 : ℝ)] := by
        ext i j; fin_cases i; fin_cases j
        simp [QWhiten1a, Matrix.mul_apply]
        norm_num
      calc
        ZstarCE1a * QWhiten1a * (QWhiten1aᵀ * Gamma)
            = ZstarCE1a * ((QWhiten1a * QWhiten1aᵀ) * Gamma) := by simp only [Matrix.mul_assoc]
        _ = (1 / 4 : ℝ) • (ZstarCE1a * Gamma) := by
            rw [hQQ]
            ext i j
            simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
            ring
    · intro Gamma
      have hQQinv : QWhiten1a * QWhiten1aInv = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [QWhiten1a, QWhiten1aInv, Matrix.mul_apply]
      calc
        ZstarCE1a * QWhiten1a * (QWhiten1aInv * Gamma)
            = ZstarCE1a * ((QWhiten1a * QWhiten1aInv) * Gamma) := by simp only [Matrix.mul_assoc]
        _ = ZstarCE1a * Gamma := by rw [hQQinv, Matrix.one_mul]
  · -- General repaired Step 2-3 identity for any Q in GL_q
    intro n p q J X GX Z B Gamma Q Qinv hQQinv
    dsimp only
    have hUA : ZStar X GX Z * Q * (Qinv * Gamma) = ZStar X GX Z * Gamma := by
      calc
        ZStar X GX Z * Q * (Qinv * Gamma)
            = ZStar X GX Z * (Q * Qinv) * Gamma := by simp only [Matrix.mul_assoc]
        _ = ZStar X GX Z * Gamma := by rw [hQQinv, Matrix.mul_one]
    have hGA : Z * Q * (Qinv * Gamma) = Z * Gamma := by
      calc
        Z * Q * (Qinv * Gamma) = Z * (Q * Qinv) * Gamma := by simp only [Matrix.mul_assoc]
        _ = Z * Gamma := by rw [hQQinv, Matrix.mul_one]
    have hFD7 : X * BStar X GX Z B Gamma + ZStar X GX Z * Q * (Qinv * Gamma) =
        X * B + Z * Q * (Qinv * Gamma) := by
      rw [hUA, hGA]
      unfold BStar confoundingBias ZStar orthProjX projX
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    exact ⟨hUA, hGA, hFD7⟩
  · -- q = 1 scalar constraint works up to sign
    intro n G c hn hG hcG
    have hpos : (0 : ℝ) < (n : ℝ) * (1 : ℕ) := by
      simp [Nat.cast_pos.mpr hn]
    have hscale : frobNormSq (c • G) = c ^ 2 * frobNormSq G := by
      unfold frobNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_pow]
    unfold scaledFrobNormSq at hG hcG
    rw [hscale] at hcG
    have hfG : frobNormSq G = (n : ℝ) * (1 : ℕ) := (div_eq_one_iff_eq hpos.ne').mp hG
    have hfcG : c ^ 2 * frobNormSq G = (n : ℝ) * (1 : ℕ) := (div_eq_one_iff_eq hpos.ne').mp hcG
    rw [hfG] at hfcG
    have hc2 : c ^ 2 = 1 := by nlinarith
    exact sq_eq_one_iff.mp hc2
  · -- Erratum 1b counterexample for q = 2
    have hLLinv : LNonOrthWitness * LNonOrthWitnessInv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [LNonOrthWitness, LNonOrthWitnessInv, Matrix.mul_apply, Fin.sum_univ_two]
    have hLinvL : LNonOrthWitnessInv * LNonOrthWitness = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [LNonOrthWitness, LNonOrthWitnessInv, Matrix.mul_apply, Fin.sum_univ_two]
    have hFrobG : scaledFrobNormSq GFrobWitness = 1 := by
      unfold scaledFrobNormSq frobNormSq
      simp [GFrobWitness, Fin.sum_univ_two]
      norm_num
    have hFrobGL : scaledFrobNormSq (GFrobWitness * LNonOrthWitness) = 1 := by
      unfold scaledFrobNormSq frobNormSq
      simp [GFrobWitness, LNonOrthWitness, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hGA : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        (GFrobWitness * LNonOrthWitness) * (LNonOrthWitnessInv * A) = GFrobWitness * A := by
      intro A
      calc
        GFrobWitness * LNonOrthWitness * (LNonOrthWitnessInv * A)
            = GFrobWitness * (LNonOrthWitness * LNonOrthWitnessInv) * A := by
                simp only [Matrix.mul_assoc]
        _ = GFrobWitness * A := by rw [hLLinv, Matrix.mul_one]
    have hA6 : ∀ {p J m : ℕ} (pi : Fin m → ℝ)
        (B : Fin m → Matrix (Fin p) (Fin J) ℝ) (A : Fin m → Matrix (Fin 2) (Fin J) ℝ),
        deltaBG pi B A = 0 → deltaBG pi B (fun k => LNonOrthWitnessInv * A k) = 0 := by
      intro p J m pi B A hDelta
      unfold deltaBG at hDelta ⊢
      have heq :
          (∑ k : Fin m, pi k • (B k * centerMatJ J * (LNonOrthWitnessInv * A k)ᵀ)) =
          (∑ k : Fin m, pi k • (B k * centerMatJ J * (A k)ᵀ)) * LNonOrthWitnessInvᵀ := by
        rw [sum_matrix_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      rw [heq, hDelta, Matrix.zero_mul]
    have hNotOrth : ¬ isOrthogonalMat LNonOrthWitness := by
      intro hO
      have h00 := congr_fun (congr_fun hO.1 0) 0
      simp [LNonOrthWitness, Matrix.mul_apply, Fin.sum_univ_two] at h00
      norm_num at h00
    exact ⟨hFrobG, hLLinv, hLinvL, hFrobGL, hGA, hA6, hNotOrth⟩
  · -- Repaired matrix normalization n^{-1} G^T G = I_q forces L^T L = I_q
    intro n q G L hn hG hGL
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (n : ℝ) • (Lᵀ * L) = (n : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
      calc
        (n : ℝ) • (Lᵀ * L) = Lᵀ * ((n : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ)) * L := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = Lᵀ * (Gᵀ * G) * L := by rw [← hG]
        _ = (G * L)ᵀ * (G * L) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (n : ℝ) • 1 := hGL
    ext i j
    have hij := congr_fun (congr_fun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hn_ne hij

/-! ### Suite 4: Step 3 Identification, Assumption A6 Bias Invariance & Univariate Breakdown -/

/-- **Theorem 4 (Step 3 Identification, A6 Violation Bias Invariance & `J = 1` Breakdown)**:
1. For `J > 0`, `P_J` and `C_J = I_J - P_J` are symmetric, idempotent, and zero-row-sum;
2. `Omega_A = sum_k pi_k A(s_k) C_J A(s_k)^T` is positive semidefinite for `pi_k >= 0`;
3. **Published Erratum 2 (Univariate Breakdown at `J = 1`)**: `C_1 = 0` identically, forcing
   `Omega_A = 0` identically, so Step 3 FD8 cannot invert `Omega` unless `J >= 2`;
4. **Exact General Population Formulas for FD8 & FD9**: For arbitrary invertible `Q in GL_q`
   and arbitrary Assumption A6 violation `Delta_{B Gamma}`,
   `G^hat_pop = (Z + X Delta_{B Gamma} Omega_Gamma^{-1}) Q` and
   `B^hat_pop(s_k) = B(s_k) - Delta_{B Gamma} Omega_Gamma^{-1} Gamma(s_k)`;
5. **Exact Identification under Assumption A6 (`Delta = 0`)**: `G^hat_pop = Z Q` and
   `B^hat_pop(s_k) = B(s_k)` for arbitrarily correlated `X` and `Z`;
6. **Exact Confounding-Strength Invariance (Explaining Sec. 4 Fig. 2 & Sec. 6)**: Even when
   `Delta != 0`, replacing `Z` by `Z + X Phi` shifts naive `B*` by `+ Phi Gamma(s_k)` yet
   leaves `B^hat_pop(s_k)` identically unchanged;
7. **Feature-Constant Shift Invariance**: Adding feature-constant shifts `b_0(s_k) 1_J^T` to
   `B(s_k)` leaves `Delta_{B Gamma}` identically unchanged. -/
theorem solution_step3_identification_and_a6_bias_invariance :
    (∀ J : ℕ, 0 < J →
      (meanProjJ J)ᵀ = meanProjJ J ∧
      meanProjJ J * meanProjJ J = meanProjJ J ∧
      (centerMatJ J)ᵀ = centerMatJ J ∧
      centerMatJ J * centerMatJ J = centerMatJ J ∧
      (∀ i : Fin J, ∑ j : Fin J, centerMatJ J i j = 0)) ∧
    (∀ {q J m : ℕ} (pi : Fin m → ℝ) (A : Fin m → Matrix (Fin q) (Fin J) ℝ),
      0 < J → (∀ k : Fin m, 0 ≤ pi k) → isPSD (omegaGram pi A)) ∧
    (centerMatJ 1 = 0 ∧
      (∀ {q m : ℕ} (pi : Fin m → ℝ) (A : Fin m → Matrix (Fin q) (Fin 1) ℝ),
        omegaGram pi A = 0) ∧
      (∀ {q m : ℕ} (pi : Fin m → ℝ) (A : Fin m → Matrix (Fin q) (Fin 1) ℝ),
        0 < q → ¬ ∃ OmInv : Matrix (Fin q) (Fin q) ℝ, omegaGram pi A * OmInv = 1)) ∧
    (∀ {n p q J m : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (GX : Matrix (Fin p) (Fin p) ℝ)
      (Z : Matrix (Fin n) (Fin q) ℝ) (Q Qinv : Matrix (Fin q) (Fin q) ℝ)
      (pi : Fin m → ℝ)
      (B : Fin m → Matrix (Fin p) (Fin J) ℝ) (Gamma : Fin m → Matrix (Fin q) (Fin J) ℝ)
      (OmGInv : Matrix (Fin q) (Fin q) ℝ),
      GX * (Xᵀ * X) = 1 → Q * Qinv = 1 → Qinv * Q = 1 →
      OmGInv * omegaGram pi Gamma = 1 → omegaGram pi Gamma * OmGInv = 1 →
      let U := ZStar X GX Z * Q
      let A := fun k => Qinv * Gamma k
      let Bst := fun k => BStar X GX Z (B k) (Gamma k)
      let OmAInv := Qᵀ * OmGInv * Q
      let GHat := step3GHat U X pi Bst A OmAInv
      omegaGram pi A * OmAInv = 1 ∧
      OmAInv * omegaGram pi A = 1 ∧
      GHat = (Z + X * deltaBG pi B Gamma * OmGInv) * Q ∧
      (∀ k : Fin m,
        step3BHat X GX GHat (Bst k) (A k) = B k - deltaBG pi B Gamma * OmGInv * Gamma k) ∧
      (deltaBG pi B Gamma = 0 →
        GHat = Z * Q ∧ ∀ k : Fin m, step3BHat X GX GHat (Bst k) (A k) = B k) ∧
      (∀ (Phi : Matrix (Fin p) (Fin q) ℝ) (k : Fin m),
        let Z' := Z + X * Phi
        let U' := ZStar X GX Z' * Q
        let Bst' := fun l => BStar X GX Z' (B l) (Gamma l)
        let GHat' := step3GHat U' X pi Bst' A OmAInv
        Bst' k = Bst k + Phi * Gamma k ∧
        step3BHat X GX GHat' (Bst' k) (A k) = step3BHat X GX GHat (Bst k) (A k))) ∧
    (∀ {p q J m : ℕ} (pi : Fin m → ℝ) (B : Fin m → Matrix (Fin p) (Fin J) ℝ)
      (Gamma : Fin m → Matrix (Fin q) (Fin J) ℝ) (b0 : Fin m → Fin p → ℝ),
      0 < J →
      deltaBG pi (fun k => B k + Matrix.of fun i _ => b0 k i) Gamma = deltaBG pi B Gamma) := by
  have hCenter : ∀ J : ℕ, 0 < J →
      (meanProjJ J)ᵀ = meanProjJ J ∧
      meanProjJ J * meanProjJ J = meanProjJ J ∧
      (centerMatJ J)ᵀ = centerMatJ J ∧
      centerMatJ J * centerMatJ J = centerMatJ J ∧
      (∀ i : Fin J, ∑ j : Fin J, centerMatJ J i j = 0) := by
    intro J hJ
    have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    have hPsym : (meanProjJ J)ᵀ = meanProjJ J := by
      ext i j; simp [meanProjJ]
    have hPidem : meanProjJ J * meanProjJ J = meanProjJ J := by
      ext i j
      simp [meanProjJ, Matrix.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      field_simp [hJne]
    have hCsym : (centerMatJ J)ᵀ = centerMatJ J := by
      unfold centerMatJ; rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
    have hCidem : centerMatJ J * centerMatJ J = centerMatJ J := by
      unfold centerMatJ
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hPidem]
      abel
    have hRowSum : ∀ i : Fin J, ∑ j : Fin J, centerMatJ J i j = 0 := by
      intro i
      simp only [centerMatJ, meanProjJ, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hJne]
      ring
    exact ⟨hPsym, hPidem, hCsym, hCidem, hRowSum⟩
  refine ⟨hCenter, ?_, ?_, ?_, ?_⟩
  · -- PSD of omegaGram
    intro q J m pi A hJ hpi v
    obtain ⟨_, _, hCsym, hCidem, _⟩ := hCenter J hJ
    unfold omegaGram
    have hsum : dotProduct v ((∑ k : Fin m, pi k • (A k * centerMatJ J * (A k)ᵀ)).mulVec v) =
        ∑ k : Fin m, pi k *
          dotProduct (centerMatJ J *ᵥ (A k)ᵀ *ᵥ v) (centerMatJ J *ᵥ (A k)ᵀ *ᵥ v) := by
      have hmv : (∑ k : Fin m, pi k • (A k * centerMatJ J * (A k)ᵀ)).mulVec v =
          ∑ k : Fin m, pi k • ((A k * centerMatJ J * (A k)ᵀ).mulVec v) := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hmv, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      congr 1
      calc
        dotProduct v ((A k * centerMatJ J * (A k)ᵀ).mulVec v)
            = dotProduct v ((A k * (centerMatJ J * centerMatJ J) * (A k)ᵀ).mulVec v) := by
                rw [hCidem]
        _ = dotProduct v ((A k * centerMatJ J).mulVec ((centerMatJ J * (A k)ᵀ).mulVec v)) := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = dotProduct ((A k * centerMatJ J)ᵀ.mulVec v) ((centerMatJ J * (A k)ᵀ).mulVec v) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (centerMatJ J *ᵥ (A k)ᵀ *ᵥ v) (centerMatJ J *ᵥ (A k)ᵀ *ᵥ v) := by
              rw [Matrix.transpose_mul, hCsym, ← Matrix.mulVec_mulVec]
    rw [hsum]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (hpi k) ?_
    simpa [dotProduct, sq] using Finset.sum_nonneg fun j : Fin J => fun _ =>
      sq_nonneg ((centerMatJ J *ᵥ (A k)ᵀ *ᵥ v) j)
  · -- J = 1 breakdown
    have hC1 : centerMatJ 1 = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [centerMatJ, meanProjJ]
    have hOm1 : ∀ {q m : ℕ} (pi : Fin m → ℝ) (A : Fin m → Matrix (Fin q) (Fin 1) ℝ),
        omegaGram pi A = 0 := by
      intro q m pi A
      unfold omegaGram
      simp [hC1]
    have hNoInv : ∀ {q m : ℕ} (pi : Fin m → ℝ) (A : Fin m → Matrix (Fin q) (Fin 1) ℝ),
        0 < q → ¬ ∃ OmInv : Matrix (Fin q) (Fin q) ℝ, omegaGram pi A * OmInv = 1 := by
      rintro q m pi A hq ⟨OmInv, hInv⟩
      rw [hOm1, Matrix.zero_mul] at hInv
      have h00 := congr_fun (congr_fun hInv ⟨0, hq⟩) ⟨0, hq⟩
      simp at h00
    exact ⟨hC1, hOm1, hNoInv⟩
  · -- Exact general FD8 & FD9 population formulas + Corollaries A & B
    intro n p q J m X GX Z Q Qinv pi B Gamma OmGInv hGX hQQinv hQinvQ hOmL hOmR
    dsimp only
    have hOmA_eq : omegaGram pi (fun k => Qinv * Gamma k) = Qinv * omegaGram pi Gamma * Qinvᵀ := by
      unfold omegaGram
      rw [matrix_mul_sum, sum_matrix_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    have hQQinvT : Qinvᵀ * Qᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQQinv, Matrix.transpose_one]
    have hQinvQT : Qᵀ * Qinvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQinvQ, Matrix.transpose_one]
    have hOmA_R : omegaGram pi (fun k => Qinv * Gamma k) * (Qᵀ * OmGInv * Q) = 1 := by
      rw [hOmA_eq]
      calc
        Qinv * omegaGram pi Gamma * Qinvᵀ * (Qᵀ * OmGInv * Q)
            = Qinv * omegaGram pi Gamma * (Qinvᵀ * Qᵀ) * OmGInv * Q := by
                simp only [Matrix.mul_assoc]
        _ = Qinv * (omegaGram pi Gamma * OmGInv) * Q := by
              rw [hQQinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Qinv * Q := by rw [hOmR, Matrix.mul_one]
        _ = 1 := hQinvQ
    have hOmA_L : (Qᵀ * OmGInv * Q) * omegaGram pi (fun k => Qinv * Gamma k) = 1 := by
      rw [hOmA_eq]
      calc
        Qᵀ * OmGInv * Q * (Qinv * omegaGram pi Gamma * Qinvᵀ)
            = Qᵀ * OmGInv * (Q * Qinv) * omegaGram pi Gamma * Qinvᵀ := by
                simp only [Matrix.mul_assoc]
        _ = Qᵀ * (OmGInv * omegaGram pi Gamma) * Qinvᵀ := by
              rw [hQQinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * Qinvᵀ := by rw [hOmL, Matrix.mul_one]
        _ = 1 := hQinvQT
    have hGenGHat : ∀ Z0 : Matrix (Fin n) (Fin q) ℝ,
        step3GHat (ZStar X GX Z0 * Q) X pi
          (fun k => BStar X GX Z0 (B k) (Gamma k))
          (fun k => Qinv * Gamma k) (Qᵀ * OmGInv * Q) =
        (Z0 + X * deltaBG pi B Gamma * OmGInv) * Q := by
      intro Z0
      unfold step3GHat
      have hCross :
          (∑ k : Fin m, pi k • (BStar X GX Z0 (B k) (Gamma k) * centerMatJ J *
            (Qinv * Gamma k)ᵀ)) =
          (deltaBG pi B Gamma + GX * Xᵀ * Z0 * omegaGram pi Gamma) * Qinvᵀ := by
        unfold BStar confoundingBias deltaBG omegaGram
        rw [Matrix.add_mul, matrix_mul_sum, sum_matrix_mul, sum_matrix_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.transpose_mul, smul_add, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      rw [hCross]
      calc
        ZStar X GX Z0 * Q +
            X * ((deltaBG pi B Gamma + GX * Xᵀ * Z0 * omegaGram pi Gamma) * Qinvᵀ) *
              (Qᵀ * OmGInv * Q)
            = ZStar X GX Z0 * Q +
              X * (deltaBG pi B Gamma + GX * Xᵀ * Z0 * omegaGram pi Gamma) *
                (Qinvᵀ * Qᵀ) * OmGInv * Q := by simp only [Matrix.mul_assoc]
        _ = ZStar X GX Z0 * Q +
              X * (deltaBG pi B Gamma * OmGInv +
                GX * Xᵀ * Z0 * (omegaGram pi Gamma * OmGInv)) * Q := by
              rw [hQQinvT, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add]
              simp only [Matrix.mul_assoc]
        _ = ZStar X GX Z0 * Q +
              (X * deltaBG pi B Gamma * OmGInv + projX X GX * Z0) * Q := by
              rw [hOmR, Matrix.mul_one]; unfold projX
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (ZStar X GX Z0 + projX X GX * Z0 + X * deltaBG pi B Gamma * OmGInv) * Q := by
              simp only [Matrix.add_mul]; abel
        _ = (Z0 + X * deltaBG pi B Gamma * OmGInv) * Q := by
              have hZrec : ZStar X GX Z0 + projX X GX * Z0 = Z0 := by
                unfold ZStar orthProjX
                rw [Matrix.sub_mul, Matrix.one_mul]; abel
              rw [hZrec]
    have hGenBHat : ∀ (Z0 : Matrix (Fin n) (Fin q) ℝ) (k : Fin m),
        step3BHat X GX
          (step3GHat (ZStar X GX Z0 * Q) X pi
            (fun l => BStar X GX Z0 (B l) (Gamma l))
            (fun l => Qinv * Gamma l) (Qᵀ * OmGInv * Q))
          (BStar X GX Z0 (B k) (Gamma k)) (Qinv * Gamma k) =
        B k - deltaBG pi B Gamma * OmGInv * Gamma k := by
      intro Z0 k
      rw [hGenGHat Z0]
      unfold step3BHat BStar confoundingBias
      have hsub : GX * Xᵀ * ((Z0 + X * deltaBG pi B Gamma * OmGInv) * Q) * (Qinv * Gamma k) =
          GX * Xᵀ * Z0 * Gamma k + deltaBG pi B Gamma * OmGInv * Gamma k := by
        calc
          GX * Xᵀ * ((Z0 + X * deltaBG pi B Gamma * OmGInv) * Q) * (Qinv * Gamma k)
              = GX * Xᵀ * (Z0 + X * deltaBG pi B Gamma * OmGInv) * (Q * Qinv) * Gamma k := by
                  simp only [Matrix.mul_assoc]
          _ = GX * Xᵀ * Z0 * Gamma k +
                (GX * (Xᵀ * X)) * (deltaBG pi B Gamma * OmGInv * Gamma k) := by
                rw [hQQinv, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
                simp only [Matrix.mul_assoc]
          _ = GX * Xᵀ * Z0 * Gamma k + deltaBG pi B Gamma * OmGInv * Gamma k := by
                rw [hGX, Matrix.one_mul]
      rw [hsub]
      abel
    have hGHatZ := hGenGHat Z
    have hBHatZ := hGenBHat Z
    have hA6Cor : deltaBG pi B Gamma = 0 →
        step3GHat (ZStar X GX Z * Q) X pi
          (fun k => BStar X GX Z (B k) (Gamma k))
          (fun k => Qinv * Gamma k) (Qᵀ * OmGInv * Q) = Z * Q ∧
        ∀ k : Fin m,
          step3BHat X GX
            (step3GHat (ZStar X GX Z * Q) X pi
              (fun l => BStar X GX Z (B l) (Gamma l))
              (fun l => Qinv * Gamma l) (Qᵀ * OmGInv * Q))
            (BStar X GX Z (B k) (Gamma k)) (Qinv * Gamma k) = B k := by
      intro hD
      refine ⟨?_, ?_⟩
      · rw [hGHatZ, hD]; simp
      · intro k; rw [hBHatZ k, hD]; simp
    have hShiftInv : ∀ (Phi : Matrix (Fin p) (Fin q) ℝ) (k : Fin m),
        BStar X GX (Z + X * Phi) (B k) (Gamma k) =
          BStar X GX Z (B k) (Gamma k) + Phi * Gamma k ∧
        step3BHat X GX
          (step3GHat (ZStar X GX (Z + X * Phi) * Q) X pi
            (fun l => BStar X GX (Z + X * Phi) (B l) (Gamma l))
            (fun l => Qinv * Gamma l) (Qᵀ * OmGInv * Q))
          (BStar X GX (Z + X * Phi) (B k) (Gamma k)) (Qinv * Gamma k) =
        step3BHat X GX
          (step3GHat (ZStar X GX Z * Q) X pi
            (fun l => BStar X GX Z (B l) (Gamma l))
            (fun l => Qinv * Gamma l) (Qᵀ * OmGInv * Q))
          (BStar X GX Z (B k) (Gamma k)) (Qinv * Gamma k) := by
      intro Phi k
      refine ⟨?_, ?_⟩
      · unfold BStar confoundingBias
        rw [Matrix.mul_add, Matrix.add_mul]
        have h1 : GX * Xᵀ * (X * Phi) * Gamma k = Phi * Gamma k := by
          calc
            GX * Xᵀ * (X * Phi) * Gamma k = (GX * (Xᵀ * X)) * (Phi * Gamma k) := by
              simp only [Matrix.mul_assoc]
            _ = Phi * Gamma k := by rw [hGX, Matrix.one_mul]
        rw [h1, add_assoc]
      · rw [hGenBHat (Z + X * Phi) k, hBHatZ k]
    exact ⟨hOmA_R, hOmA_L, hGHatZ, hBHatZ, hA6Cor, hShiftInv⟩
  · -- Feature-constant shift invariance of deltaBG
    intro p q J m pi B Gamma b0 hJ
    obtain ⟨_, _, hCsym, _, hRowSum⟩ := hCenter J hJ
    unfold deltaBG
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hconst : (Matrix.of (fun (i : Fin p) (_ : Fin J) => b0 k i)) * centerMatJ J = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      rw [← Finset.mul_sum]
      have hcol : ∑ l : Fin J, centerMatJ J l j = 0 := by
        have h := hRowSum j
        have hsym : ∀ l : Fin J, centerMatJ J l j = centerMatJ J j l := fun l => by
          have := congr_fun (congr_fun hCsym j) l
          simpa using this
        simpa [hsym] using h
      rw [hcol, mul_zero]
    rw [Matrix.add_mul, hconst, add_zero]

/-! ### Suite 5: Block OLS `M_cor`, FWL Identity, BLUE Optimality & `M65` Erratum 4 -/

private lemma jointDesign_transpose_mul {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) :
    (jointDesign X G)ᵀ * jointDesign X G =
      Matrix.fromBlocks (Xᵀ * X) (Xᵀ * G) (Gᵀ * X) (Gᵀ * G) := by
  ext a b
  cases a <;> cases b <;>
    simp [jointDesign, Matrix.mul_apply, Matrix.fromBlocks]

private lemma selectorCor_mul_fromBlocks {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) :
    selectorCor p q * Matrix.fromBlocks A B C D =
      Matrix.of fun i c => Sum.elim (A i) (B i) c := by
  ext i c
  cases c with
  | inl j =>
    simp [selectorCor, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type,
      Matrix.one_apply]
  | inr j =>
    simp [selectorCor, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type,
      Matrix.one_apply]

private lemma rowBlock_mul_jointDesign_transpose {n p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) :
    (Matrix.of fun i c => Sum.elim (A i) (B i) c) * (jointDesign X G)ᵀ =
      A * Xᵀ + B * Gᵀ := by
  ext i j
  simp [jointDesign, Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Theorem 5 (De-Confounded Block OLS `M_cor`, FWL Equivalence, BLUE Optimality & `M65`)**:
For arbitrary `(n, p, q)`, design `X`, factor matrix `G`, Gram inverse `GX = (X^T X)^{-1}`,
and Schur-complement inverse `SGInv = ((G*)^T G*)^{-1}`:
1. `schurCompG X GX G = G^T G - G^T X GX X^T G`;
2. `blockGramInv` is the exact two-sided inverse of `W^T W` where `W = (X, G)`;
3. **Frisch–Waugh–Lovell identity**: `(I_p, 0_{p x q}) (W^T W)^{-1} W^T = M_cor`;
4. **Exact equivalence with Step 3 FD9**: when `G* = U` with `U^T U = I_q`, `M_cor Y` equals
   Step 3's `B^hat = GX X^T Y - GX X^T G (U^T Y)` identically;
5. **Exact de-confounding & unbiasedness**: `M_cor X = I_p`, `M_cor G = 0`, and
   `M_cor (X B + G A) = B` for all `B, A`;
6. **Collinearity variance inflation (VIF)**: `M_cor M_cor^T = GX + K SGInv K^T >= GX`
   in Loewner order (when `SGInv` is PSD), with exact equality iff `X^T G = 0`;
7. **Gauss–Markov (BLUE) optimality**: every linear de-confounded unbiased estimator `L`
   (`L X = I_p, L G = 0`) satisfies `L L^T = M_cor M_cor^T + (L - M_cor)(L - M_cor)^T >= M_cor M_cor^T`;
8. **Published Erratum 4 (`M65` Dimension Mismatch)**: `(I_p, 0_{q x q})` is dimensionally
   ill-formed whenever `p != q` (verified for Sec. 4 `p = 4 != 1 = q` and ADNI `p = 9 != 3 = q`). -/
theorem solution_block_ols_fwl_blue_and_m_dimension_erratum
    {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (GX : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (SGInv : Matrix (Fin q) (Fin q) ℝ)
    (hGX : GX * (Xᵀ * X) = 1) (hGX_r : (Xᵀ * X) * GX = 1) (hGX_sym : GXᵀ = GX)
    (hSG_l : SGInv * schurCompG X GX G = 1) (hSG_r : schurCompG X GX G * SGInv = 1)
    (hSG_sym : SGInvᵀ = SGInv) :
    let W := jointDesign X G
    let Winv := blockGramInv X GX G SGInv
    let M := MCor X GX G SGInv
    let K := GX * Xᵀ * G
    (schurCompG X GX G = Gᵀ * G - Gᵀ * X * GX * Xᵀ * G) ∧
    (Winv * (Wᵀ * W) = 1 ∧ (Wᵀ * W) * Winv = 1) ∧
    (selectorCor p q * Winv * Wᵀ = M) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (J : ℕ) (Y : Matrix (Fin n) (Fin J) ℝ),
      ZStar X GX G = U → MCor X GX G 1 * Y = step3BHat X GX G (GX * Xᵀ * Y) (Uᵀ * Y)) ∧
    (M * X = 1 ∧ M * G = 0 ∧
      ∀ (J : ℕ) (B : Matrix (Fin p) (Fin J) ℝ) (A : Matrix (Fin q) (Fin J) ℝ),
        M * (X * B + G * A) = B) ∧
    (M * Mᵀ = GX + K * SGInv * Kᵀ ∧
      (isPSD SGInv → ∀ v : Fin p → ℝ, dotProduct v (GX.mulVec v) ≤ dotProduct v ((M * Mᵀ).mulVec v)) ∧
      (Xᵀ * G = 0 → M * Mᵀ = GX)) ∧
    (∀ L : Matrix (Fin p) (Fin n) ℝ, L * X = 1 → L * G = 0 →
      (L - M) * Mᵀ = 0 ∧
      L * Lᵀ = M * Mᵀ + (L - M) * (L - M)ᵀ ∧
      ∀ v : Fin p → ℝ, dotProduct v ((M * Mᵀ).mulVec v) ≤ dotProduct v ((L * Lᵀ).mulVec v)) ∧
    ((4 : ℕ) ≠ 1 ∧ (9 : ℕ) ≠ 3 ∧ ∀ a b : ℕ, a ≠ b → IsEmpty (Fin a ≃ Fin b)) := by
  intro W Winv M K
  have hQ_sym : (orthProjX X GX)ᵀ = orthProjX X GX := by
    unfold orthProjX projX
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hGX_sym, Matrix.mul_assoc]
  have hP_idem : projX X GX * projX X GX = projX X GX := by
    unfold projX
    calc
      X * GX * Xᵀ * (X * GX * Xᵀ) = X * (GX * (Xᵀ * X)) * GX * Xᵀ := by
        simp only [Matrix.mul_assoc]
      _ = X * GX * Xᵀ := by rw [hGX, Matrix.mul_one]
  have hQ_idem : orthProjX X GX * orthProjX X GX = orthProjX X GX := by
    unfold orthProjX
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP_idem]
    abel
  have hSG_eq : schurCompG X GX G = Gᵀ * G - Gᵀ * X * GX * Xᵀ * G := by
    unfold schurCompG ZStar
    calc
      (orthProjX X GX * G)ᵀ * (orthProjX X GX * G)
          = Gᵀ * ((orthProjX X GX)ᵀ * orthProjX X GX) * G := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * orthProjX X GX * G := by rw [hQ_sym, hQ_idem]
      _ = Gᵀ * G - Gᵀ * X * GX * Xᵀ * G := by
            unfold orthProjX projX
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
  have hKT : Kᵀ = Gᵀ * X * GX := by
    dsimp only [K]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGX_sym,
      Matrix.mul_assoc]
  have hXtXK : (Xᵀ * X) * K = Xᵀ * G := by
    dsimp only [K]
    calc
      (Xᵀ * X) * (GX * Xᵀ * G) = ((Xᵀ * X) * GX) * (Xᵀ * G) := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * G := by rw [hGX_r, Matrix.one_mul]
  have hKTXtX : Kᵀ * (Xᵀ * X) = Gᵀ * X := by
    rw [hKT]
    calc
      Gᵀ * X * GX * (Xᵀ * X) = Gᵀ * X * (GX * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
      _ = Gᵀ * X := by rw [hGX, Matrix.mul_one]
  have hSG_K : Gᵀ * G - Kᵀ * (Xᵀ * G) = schurCompG X GX G := by
    rw [hSG_eq, hKT]; simp only [Matrix.mul_assoc]
  have hSG_K2 : Gᵀ * G - (Gᵀ * X) * K = schurCompG X GX G := by
    rw [hSG_eq]; dsimp only [K]; simp only [Matrix.mul_assoc]
  have hWinvL : Winv * (Wᵀ * W) = 1 := by
    dsimp only [Winv, W]
    rw [jointDesign_transpose_mul, blockGramInv, Matrix.fromBlocks_multiply]
    have h11 : (GX + K * SGInv * Kᵀ) * (Xᵀ * X) + -(K * SGInv) * (Gᵀ * X) = 1 := by
      rw [Matrix.add_mul, Matrix.neg_mul, hGX]
      have h : K * SGInv * Kᵀ * (Xᵀ * X) = K * SGInv * (Gᵀ * X) := by
        calc
          K * SGInv * Kᵀ * (Xᵀ * X) = K * SGInv * (Kᵀ * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
          _ = K * SGInv * (Gᵀ * X) := by rw [hKTXtX]
      rw [h]; abel
    have h12 : (GX + K * SGInv * Kᵀ) * (Xᵀ * G) + -(K * SGInv) * (Gᵀ * G) = 0 := by
      rw [Matrix.add_mul, Matrix.neg_mul]
      have h : GX * (Xᵀ * G) = K := by dsimp only [K]; simp only [Matrix.mul_assoc]
      rw [h]
      have h2 : K * SGInv * Kᵀ * (Xᵀ * G) - K * SGInv * (Gᵀ * G) = -K := by
        calc
          K * SGInv * Kᵀ * (Xᵀ * G) - K * SGInv * (Gᵀ * G)
              = -(K * (SGInv * (Gᵀ * G - Kᵀ * (Xᵀ * G)))) := by
                  rw [Matrix.mul_sub, Matrix.mul_sub]
                  simp only [Matrix.mul_assoc]; abel
          _ = -(K * (SGInv * schurCompG X GX G)) := by rw [hSG_K]
          _ = -K := by rw [hSG_l, Matrix.mul_one]
      have h3 : K + K * SGInv * Kᵀ * (Xᵀ * G) + -(K * SGInv * (Gᵀ * G)) =
          K + (K * SGInv * Kᵀ * (Xᵀ * G) - K * SGInv * (Gᵀ * G)) := by abel
      rw [h3, h2, add_neg_cancel]
    have h21 : -(SGInv * Kᵀ) * (Xᵀ * X) + SGInv * (Gᵀ * X) = 0 := by
      rw [Matrix.neg_mul]
      have h : SGInv * Kᵀ * (Xᵀ * X) = SGInv * (Gᵀ * X) := by
        calc
          SGInv * Kᵀ * (Xᵀ * X) = SGInv * (Kᵀ * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
          _ = SGInv * (Gᵀ * X) := by rw [hKTXtX]
      rw [h, neg_add_cancel]
    have h22 : -(SGInv * Kᵀ) * (Xᵀ * G) + SGInv * (Gᵀ * G) = 1 := by
      rw [Matrix.neg_mul]
      calc
        -(SGInv * Kᵀ * (Xᵀ * G)) + SGInv * (Gᵀ * G)
            = SGInv * (Gᵀ * G - Kᵀ * (Xᵀ * G)) := by
                rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
        _ = SGInv * schurCompG X GX G := by rw [hSG_K]
        _ = 1 := hSG_l
    rw [h11, h12, h21, h22]
    exact Matrix.fromBlocks_one
  have hWinvR : (Wᵀ * W) * Winv = 1 := by
    dsimp only [Winv, W]
    rw [jointDesign_transpose_mul, blockGramInv, Matrix.fromBlocks_multiply]
    have h11 : (Xᵀ * X) * (GX + K * SGInv * Kᵀ) + (Xᵀ * G) * -(SGInv * Kᵀ) = 1 := by
      rw [Matrix.mul_add, Matrix.mul_neg, hGX_r]
      have h : (Xᵀ * X) * (K * SGInv * Kᵀ) = (Xᵀ * G) * (SGInv * Kᵀ) := by
        calc
          (Xᵀ * X) * (K * SGInv * Kᵀ) = ((Xᵀ * X) * K) * (SGInv * Kᵀ) := by
            simp only [Matrix.mul_assoc]
          _ = (Xᵀ * G) * (SGInv * Kᵀ) := by rw [hXtXK]
      rw [h]; abel
    have h12 : (Xᵀ * X) * -(K * SGInv) + (Xᵀ * G) * SGInv = 0 := by
      rw [Matrix.mul_neg]
      have h : (Xᵀ * X) * (K * SGInv) = (Xᵀ * G) * SGInv := by
        calc
          (Xᵀ * X) * (K * SGInv) = ((Xᵀ * X) * K) * SGInv := by simp only [Matrix.mul_assoc]
          _ = (Xᵀ * G) * SGInv := by rw [hXtXK]
      rw [h, neg_add_cancel]
    have h21 : (Gᵀ * X) * (GX + K * SGInv * Kᵀ) + (Gᵀ * G) * -(SGInv * Kᵀ) = 0 := by
      rw [Matrix.mul_add, Matrix.mul_neg]
      have h1 : (Gᵀ * X) * GX = Kᵀ := hKT.symm
      rw [h1]
      have h2 : (Gᵀ * X) * (K * SGInv * Kᵀ) - (Gᵀ * G) * (SGInv * Kᵀ) = -Kᵀ := by
        calc
          (Gᵀ * X) * (K * SGInv * Kᵀ) - (Gᵀ * G) * (SGInv * Kᵀ)
              = -(((Gᵀ * G - (Gᵀ * X) * K) * SGInv) * Kᵀ) := by
                  rw [Matrix.sub_mul, Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
          _ = -((schurCompG X GX G * SGInv) * Kᵀ) := by rw [hSG_K2]
          _ = -Kᵀ := by rw [hSG_r, Matrix.one_mul]
      have h3 : Kᵀ + (Gᵀ * X) * (K * SGInv * Kᵀ) + -((Gᵀ * G) * (SGInv * Kᵀ)) =
          Kᵀ + ((Gᵀ * X) * (K * SGInv * Kᵀ) - (Gᵀ * G) * (SGInv * Kᵀ)) := by abel
      rw [h3, h2, add_neg_cancel]
    have h22 : (Gᵀ * X) * -(K * SGInv) + (Gᵀ * G) * SGInv = 1 := by
      rw [Matrix.mul_neg]
      calc
        -((Gᵀ * X) * (K * SGInv)) + (Gᵀ * G) * SGInv
            = (Gᵀ * G - (Gᵀ * X) * K) * SGInv := by
                rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
        _ = schurCompG X GX G * SGInv := by rw [hSG_K2]
        _ = 1 := hSG_r
    rw [h11, h12, h21, h22]
    exact Matrix.fromBlocks_one
  have hFWL : selectorCor p q * Winv * Wᵀ = M := by
    dsimp only [Winv, W, M]
    rw [blockGramInv, selectorCor_mul_fromBlocks, rowBlock_mul_jointDesign_transpose]
    unfold MCor ZStar
    rw [Matrix.transpose_mul (orthProjX X GX) G, hQ_sym]
    unfold orthProjX projX
    have hKT_X : Kᵀ * Xᵀ = Gᵀ * projX X GX := by
      rw [hKT]; unfold projX; simp only [Matrix.mul_assoc]
    calc
      (GX + K * SGInv * Kᵀ) * Xᵀ + -(K * SGInv) * Gᵀ
          = GX * Xᵀ + K * SGInv * (Kᵀ * Xᵀ) - K * SGInv * Gᵀ := by
              rw [Matrix.add_mul, Matrix.neg_mul]; simp only [Matrix.mul_assoc]; abel
      _ = GX * Xᵀ - K * SGInv * (Gᵀ - Gᵀ * (X * GX * Xᵀ)) := by
            rw [hKT_X]; unfold projX
            rw [Matrix.mul_sub]; abel
      _ = GX * Xᵀ - K * SGInv * (Gᵀ * (1 - X * GX * Xᵀ)) := by
            rw [Matrix.mul_sub Gᵀ, Matrix.mul_one]
  have hFD9Eq : ∀ (U : Matrix (Fin n) (Fin q) ℝ) (J : ℕ) (Y : Matrix (Fin n) (Fin J) ℝ),
      ZStar X GX G = U → MCor X GX G 1 * Y = step3BHat X GX G (GX * Xᵀ * Y) (Uᵀ * Y) := by
    intro U J Y hU
    unfold MCor step3BHat
    rw [hU, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hXtZstar : Xᵀ * ZStar X GX G = 0 := by
    unfold ZStar orthProjX projX
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    have h : Xᵀ * (X * GX * Xᵀ * G) = Xᵀ * G := by
      calc
        Xᵀ * (X * GX * Xᵀ * G) = ((Xᵀ * X) * GX) * (Xᵀ * G) := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * G := by rw [hGX_r, Matrix.one_mul]
    rw [h, sub_self]
  have hZstarX : (ZStar X GX G)ᵀ * X = 0 := by
    have h := congr_arg Matrix.transpose hXtZstar
    simpa [Matrix.transpose_mul] using h
  have hZstarG : (ZStar X GX G)ᵀ * G = schurCompG X GX G := by
    unfold schurCompG ZStar
    calc
      (orthProjX X GX * G)ᵀ * G = Gᵀ * orthProjX X GX * G := by
        rw [Matrix.transpose_mul, hQ_sym]
      _ = Gᵀ * ((orthProjX X GX)ᵀ * orthProjX X GX) * G := by
        rw [hQ_sym, hQ_idem]
      _ = (orthProjX X GX * G)ᵀ * (orthProjX X GX * G) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hMX : M * X = 1 := by
    dsimp only [M]; unfold MCor
    rw [Matrix.sub_mul]
    have h1 : GX * Xᵀ * X = 1 := by rw [Matrix.mul_assoc, hGX]
    have h2 : GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ * X = 0 := by
      calc
        GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ * X
            = GX * Xᵀ * G * SGInv * ((ZStar X GX G)ᵀ * X) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZstarX, Matrix.mul_zero]
    rw [h1, h2, sub_zero]
  have hMG : M * G = 0 := by
    dsimp only [M]; unfold MCor
    rw [Matrix.sub_mul]
    have h2 : GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ * G = GX * Xᵀ * G := by
      calc
        GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ * G
            = GX * Xᵀ * G * (SGInv * ((ZStar X GX G)ᵀ * G)) := by simp only [Matrix.mul_assoc]
        _ = GX * Xᵀ * G * (SGInv * schurCompG X GX G) := by rw [hZstarG]
        _ = GX * Xᵀ * G := by rw [hSG_l, Matrix.mul_one]
    rw [h2, sub_self]
  have hUnbiased : ∀ (J : ℕ) (B : Matrix (Fin p) (Fin J) ℝ) (A : Matrix (Fin q) (Fin J) ℝ),
      M * (X * B + G * A) = B := by
    intro J B A
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hMX, Matrix.one_mul, ← Matrix.mul_assoc, hMG,
      Matrix.zero_mul, add_zero]
  have hMMt : M * Mᵀ = GX + K * SGInv * Kᵀ := by
    dsimp only [M, K]; unfold MCor
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : GX * Xᵀ * (GX * Xᵀ)ᵀ = GX := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hGX_sym]
      calc
        GX * Xᵀ * (X * GX) = (GX * (Xᵀ * X)) * GX := by simp only [Matrix.mul_assoc]
        _ = GX := by rw [hGX, Matrix.one_mul]
    have h2 : GX * Xᵀ * (GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ)ᵀ = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        GX * Xᵀ * (ZStar X GX G * (GX * Xᵀ * G * SGInv)ᵀ)
            = GX * (Xᵀ * ZStar X GX G) * (GX * Xᵀ * G * SGInv)ᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hXtZstar]; simp
    have h3 : GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ * (GX * Xᵀ)ᵀ = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hGX_sym]
      calc
        GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ * (X * GX)
            = GX * Xᵀ * G * SGInv * ((ZStar X GX G)ᵀ * X) * GX := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZstarX]; simp
    have h4 : GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ *
        (GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ)ᵀ =
        (GX * Xᵀ * G) * SGInv * (GX * Xᵀ * G)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSG_sym]
      calc
        GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ *
            (ZStar X GX G * (SGInv * (GX * Xᵀ * G)ᵀ))
            = GX * Xᵀ * G * (SGInv * schurCompG X GX G) * SGInv * (GX * Xᵀ * G)ᵀ := by
                unfold schurCompG; simp only [Matrix.mul_assoc]
        _ = (GX * Xᵀ * G) * SGInv * (GX * Xᵀ * G)ᵀ := by
              rw [hSG_l, Matrix.mul_one]
    rw [h1, h2, h3, h4]
    abel
  have hVIF : isPSD SGInv → ∀ v : Fin p → ℝ,
      dotProduct v (GX.mulVec v) ≤ dotProduct v ((M * Mᵀ).mulVec v) := by
    intro hPSD v
    rw [hMMt, Matrix.add_mulVec, dotProduct_add]
    have h0 := isPSD_conj hPSD K v
    linarith
  have hNoVIF : Xᵀ * G = 0 → M * Mᵀ = GX := by
    intro h0
    rw [hMMt]
    have hK0 : K = 0 := by
      dsimp only [K]; rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
    rw [hK0]; simp
  have hBLUE : ∀ L : Matrix (Fin p) (Fin n) ℝ, L * X = 1 → L * G = 0 →
      (L - M) * Mᵀ = 0 ∧
      L * Lᵀ = M * Mᵀ + (L - M) * (L - M)ᵀ ∧
      ∀ v : Fin p → ℝ, dotProduct v ((M * Mᵀ).mulVec v) ≤ dotProduct v ((L * Lᵀ).mulVec v) := by
    intro L hLX hLG
    have hDX : (L - M) * X = 0 := by rw [Matrix.sub_mul, hLX, hMX, sub_self]
    have hDG : (L - M) * G = 0 := by rw [Matrix.sub_mul, hLG, hMG, sub_self]
    have hDZstar : (L - M) * ZStar X GX G = 0 := by
      have hZg : ZStar X GX G = G - X * GX * Xᵀ * G := by
        unfold ZStar orthProjX projX
        rw [Matrix.sub_mul, Matrix.one_mul]
      rw [hZg, Matrix.mul_sub, hDG]
      have h : (L - M) * (X * GX * Xᵀ * G) = 0 := by
        calc
          (L - M) * (X * GX * Xᵀ * G) = ((L - M) * X) * (GX * Xᵀ * G) := by
            simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hDX, Matrix.zero_mul]
      rw [h, sub_self]
    have hOrth : (L - M) * Mᵀ = 0 := by
      have h1 : (L - M) * (GX * Xᵀ)ᵀ = 0 := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        calc
          (L - M) * (X * GXᵀ) = ((L - M) * X) * GXᵀ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hDX, Matrix.zero_mul]
      have h2 : (L - M) * (GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ)ᵀ = 0 := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        calc
          (L - M) * (ZStar X GX G * (GX * Xᵀ * G * SGInv)ᵀ)
              = ((L - M) * ZStar X GX G) * (GX * Xᵀ * G * SGInv)ᵀ := by
                  simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hDZstar, Matrix.zero_mul]
      have hMT : Mᵀ = (GX * Xᵀ)ᵀ - (GX * Xᵀ * G * SGInv * (ZStar X GX G)ᵀ)ᵀ := by
        dsimp only [M]; unfold MCor; rw [Matrix.transpose_sub]
      rw [hMT, Matrix.mul_sub, h1, h2, sub_self]
    have hOrthT : M * (L - M)ᵀ = 0 := by
      have h := congr_arg Matrix.transpose hOrth
      simpa [Matrix.transpose_mul] using h
    have hDecomp : L * Lᵀ = M * Mᵀ + (L - M) * (L - M)ᵀ := by
      have hL : L = M + (L - M) := by abel
      conv_lhs => rw [hL]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hOrth, hOrthT]
      simp
    have hLoewner : ∀ v : Fin p → ℝ,
        dotProduct v ((M * Mᵀ).mulVec v) ≤ dotProduct v ((L * Lᵀ).mulVec v) := by
      intro v
      rw [hDecomp, Matrix.add_mulVec, dotProduct_add]
      have hnonneg : 0 ≤ dotProduct v (((L - M) * (L - M)ᵀ).mulVec v) := by
        have h := isPSD_transpose_mul_self (L - M)ᵀ v
        simpa [Matrix.transpose_transpose] using h
      linarith
    exact ⟨hOrth, hDecomp, hLoewner⟩
  have hM65 : (4 : ℕ) ≠ 1 ∧ (9 : ℕ) ≠ 3 ∧ ∀ a b : ℕ, a ≠ b → IsEmpty (Fin a ≃ Fin b) := by
    refine ⟨by norm_num, by norm_num, fun a b hab => ⟨fun e => hab ?_⟩⟩
    have hc := Fintype.card_congr e
    simpa using hc
  exact ⟨hSG_eq, ⟨hWinvL, hWinvR⟩, hFWL, hFD9Eq, ⟨hMX, hMG, hUnbiased⟩,
    ⟨hMMt, hVIF, hNoVIF⟩, hBLUE, hM65⟩

/-! ### Suite 6: Theorem 1(ii) Scaling Erratum 6 (M88) & SCB Sign Erratum 5 (M81) -/

private lemma transformRep_kron_mul {J p : ℕ}
    (Sigma : Matrix (Fin J) (Fin J) ℝ) (MMt RM : Matrix (Fin p) (Fin p) ℝ)
    (hRM : RM * MMt * RMᵀ = 1) :
    transformRep RM * kronCov Sigma MMt * (transformRep RM)ᵀ =
      kronCov Sigma (1 : Matrix (Fin p) (Fin p) ℝ) := by
  unfold transformRep kronCov
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hRM]

/-- **Theorem 6 (Published Erratum 6 in Theorem 1(ii)/M88 & Published Erratum 5 in SCB/M81)**:
1. **Repaired Theorem 1(ii)**: Removing the redundant leading `n^{1/2}` yields exact two-point
   covariance `(I_J (x) R_M)(Sigma_eta(s,s') (x) M M^T)(I_J (x) R_M)^T = Sigma_eta(s,s') (x) I_p`;
   equivalently, keeping `n^{1/2}` requires `(n M M^T)^{-1/2} = n^{-1/2} R_M`;
2. **Published M88 Divergence**: Keeping BOTH `n^{1/2}` AND `(M M^T)^{-1/2}` inflates the
   covariance identically to `n * (Sigma_eta(s,s) (x) I_p)`, which strictly exceeds the claimed
   limit by `(n - 1) Sigma_{jj} > 0` for all `n >= 2` and diverges unboundedly as `n -> infty`;
3. **Published SCB Erratum 5 (M81 Sign Error `+ G^hat alpha^hat`)**:
   - Repaired residual recovers `noise`, whereas published M81 yields `2 G alpha + noise`;
   - Exact symmetrized conditional multiplier-bootstrap variance inflation is
     `+4 n sum_i M_{ti}^2 g_i^2 >= 0` (strictly positive whenever any `M_{ti} != 0` and `g_i != 0`);
   - Concrete witness (`witnessX, witnessGX, witnessZ, witnessSGInv`): `M G = 0` holds exactly,
     yet row 0 suffers exact variance inflation `+36 > 0`! -/
theorem solution_theorem1_scaling_and_scb_sign_errata :
    (∀ {J p : ℕ} (Sigma : Matrix (Fin J) (Fin J) ℝ) (MMt RM : Matrix (Fin p) (Fin p) ℝ),
      RM * MMt * RMᵀ = 1 →
      transformRep RM * kronCov Sigma MMt * (transformRep RM)ᵀ = kronCov Sigma 1) ∧
    (∀ {J p : ℕ} (n : ℕ) (Sigma : Matrix (Fin J) (Fin J) ℝ) (MMt RM : Matrix (Fin p) (Fin p) ℝ),
      0 < n → RM * MMt * RMᵀ = 1 →
      transformPub n ((Real.sqrt (n : ℝ))⁻¹ • RM) * kronCov Sigma MMt *
        (transformPub n ((Real.sqrt (n : ℝ))⁻¹ • RM))ᵀ = kronCov Sigma 1) ∧
    (∀ {J p : ℕ} (n : ℕ) (Sigma : Matrix (Fin J) (Fin J) ℝ) (MMt RM : Matrix (Fin p) (Fin p) ℝ),
      RM * MMt * RMᵀ = 1 →
      transformPub n RM * kronCov Sigma MMt * (transformPub n RM)ᵀ =
        (n : ℝ) • kronCov Sigma 1) ∧
    (∀ {J p : ℕ} (Sigma : Matrix (Fin J) (Fin J) ℝ) (MMt RM : Matrix (Fin p) (Fin p) ℝ)
      (j : Fin J) (t : Fin p),
      RM * MMt * RMᵀ = 1 → 0 < Sigma j j →
      (∀ n : ℕ, 2 ≤ n →
        (transformPub (J := J) n RM * kronCov Sigma MMt * (transformPub (J := J) n RM)ᵀ) (j, t) (j, t) -
          Sigma j j = ((n : ℝ) - 1) * Sigma j j ∧
        Sigma j j <
          (transformPub (J := J) n RM * kronCov Sigma MMt * (transformPub (J := J) n RM)ᵀ) (j, t) (j, t)) ∧
      (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        B < (transformPub (J := J) n RM * kronCov Sigma MMt * (transformPub (J := J) n RM)ᵀ) (j, t) (j, t))) ∧
    (∀ {n : ℕ} (Xbeta Galpha noise : Fin n → ℝ),
      scbResidRep (fun i => Xbeta i + Galpha i + noise i) Xbeta Galpha = noise ∧
      scbResidPub (fun i => Xbeta i + Galpha i + noise i) Xbeta Galpha =
        fun i => 2 * Galpha i + noise i) ∧
    (∀ {n : ℕ} (nScale : ℝ) (Mrow g e : Fin n → ℝ),
      (scbCondVar nScale Mrow (fun i => 2 * g i + e i) +
        scbCondVar nScale Mrow (fun i => 2 * g i - e i)) / 2 - scbCondVar nScale Mrow e =
      4 * nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (g i) ^ 2) ∧
    (∀ {n : ℕ} (nScale : ℝ) (Mrow g : Fin n → ℝ),
      0 < nScale → (∃ i : Fin n, Mrow i ≠ 0 ∧ g i ≠ 0) →
      0 < 4 * nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (g i) ^ 2) ∧
    (MCor witnessX witnessGX witnessZ witnessSGInv * witnessZ = 0 ∧
      scbCondVar 4 (MCor witnessX witnessGX witnessZ witnessSGInv 0)
        (fun i => 2 * witnessZ i 0) = 36) := by
  have hPubScale : ∀ {J p : ℕ} (n : ℕ) (Sigma : Matrix (Fin J) (Fin J) ℝ)
      (MMt RM : Matrix (Fin p) (Fin p) ℝ),
      RM * MMt * RMᵀ = 1 →
      transformPub n RM * kronCov Sigma MMt * (transformPub n RM)ᵀ =
        (n : ℝ) • kronCov Sigma 1 := by
    intro J p n Sigma MMt RM hRM
    unfold transformPub
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.mul_self_sqrt (Nat.cast_nonneg n), transformRep_kron_mul Sigma MMt RM hRM]
  refine ⟨fun Sigma MMt RM hRM => transformRep_kron_mul Sigma MMt RM hRM, ?_, hPubScale, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- Equivalently with n^{1/2} and n^{-1/2} R_M
    intro J p n Sigma MMt RM hn hRM
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hTr : transformPub (J := J) n ((Real.sqrt (n : ℝ))⁻¹ • RM) = transformRep (J := J) RM := by
      unfold transformPub transformRep
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      field_simp [hsqrt_ne]
    rw [hTr]
    exact transformRep_kron_mul Sigma MMt RM hRM
  · -- Strict excess for n >= 2 and unbounded divergence as n -> infty
    intro J p Sigma MMt RM j t hRM hSpos
    have hdiag : ∀ n : ℕ,
        (transformPub (J := J) n RM * kronCov Sigma MMt * (transformPub (J := J) n RM)ᵀ) (j, t) (j, t) =
          (n : ℝ) * Sigma j j := by
      intro n
      rw [hPubScale n Sigma MMt RM hRM]
      simp [kronCov]
    refine ⟨?_, ?_⟩
    · intro n hn
      rw [hdiag n]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact ⟨by ring, by nlinarith⟩
    · intro B
      obtain ⟨N, hN⟩ := exists_nat_gt (B / Sigma j j)
      refine ⟨N, fun n hn => ?_⟩
      rw [hdiag n]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : B / Sigma j j < (n : ℝ) := lt_of_lt_of_le hN hNn
      exact (div_lt_iff₀ hSpos).mp h1
  · -- SCB residual identities
    intro n Xbeta Galpha noise
    refine ⟨?_, ?_⟩
    · funext i; unfold scbResidRep; ring
    · funext i; unfold scbResidPub; ring
  · -- SCB symmetrized conditional variance inflation identity
    intro n nScale Mrow g e
    unfold scbCondVar
    have hsum :
        (∑ i : Fin n, (Mrow i) ^ 2 * (2 * g i + e i) ^ 2) +
        (∑ i : Fin n, (Mrow i) ^ 2 * (2 * g i - e i) ^ 2) =
        2 * (∑ i : Fin n, (Mrow i) ^ 2 * (e i) ^ 2) +
        8 * (∑ i : Fin n, (Mrow i) ^ 2 * (g i) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc
      (nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (2 * g i + e i) ^ 2 +
        nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (2 * g i - e i) ^ 2) / 2 -
          nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (e i) ^ 2
          = nScale * ((∑ i : Fin n, (Mrow i) ^ 2 * (2 * g i + e i) ^ 2) +
              (∑ i : Fin n, (Mrow i) ^ 2 * (2 * g i - e i) ^ 2)) / 2 -
              nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (e i) ^ 2 := by ring
      _ = nScale * (2 * (∑ i : Fin n, (Mrow i) ^ 2 * (e i) ^ 2) +
              8 * (∑ i : Fin n, (Mrow i) ^ 2 * (g i) ^ 2)) / 2 -
              nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (e i) ^ 2 := by rw [hsum]
      _ = 4 * nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (g i) ^ 2 := by ring
  · -- Strict positivity of variance inflation
    rintro n nScale Mrow g hn ⟨i0, hM0, hg0⟩
    have hterm : 0 < (Mrow i0) ^ 2 * (g i0) ^ 2 := mul_pos (sq_pos_of_ne_zero hM0) (sq_pos_of_ne_zero hg0)
    have hsum : 0 < ∑ i : Fin n, (Mrow i) ^ 2 * (g i) ^ 2 :=
      lt_of_lt_of_le hterm (Finset.single_le_sum
        (f := fun i => (Mrow i) ^ 2 * (g i) ^ 2)
        (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i0))
    nlinarith
  · -- Concrete witness: M G = 0 yet SCB variance inflation = 36 > 0
    have hZstar : ZStar witnessX witnessGX witnessZ = !![(1 : ℝ); 1; -1; -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ZStar, orthProjX, projX, witnessX, witnessGX, witnessZ,
          Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
        norm_num
    have hMcor : MCor witnessX witnessGX witnessZ witnessSGInv =
        !![(-1 / 4 : ℝ), -1 / 4, 3 / 4, 3 / 4; 1 / 4, -1 / 4, 1 / 4, -1 / 4] := by
      ext i j; rw [MCor, hZstar]; fin_cases i <;> fin_cases j <;>
        simp [witnessX, witnessGX, witnessZ, witnessSGInv,
          Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
        norm_num
    refine ⟨nonvacuous.2.2.2.2.1, ?_⟩
    rw [hMcor]
    unfold scbCondVar
    simp [witnessZ, Fin.sum_univ_four]
    norm_num

/-! ### Suite 7: Global Wald Test `T_n` (Eqs. 6–8, Thm 2), Sec. 4 Integrals & ADNI Table 3 -/

/-- **Theorem 7 (Global Wald Test `T_n`, Local-Alternative Divergence, Sec. 4 & ADNI Table 3)**:
1. **Nonnegativity & Zero Characterization (Eq. 7)**: For SPD `V(s)^{-1}`, `T_n(s) >= 0` with
   `T_n(s) = 0 <-> zeta(s) = 0`, and global `T_n >= 0` with `T_n = 0 <-> forall k, zeta(s_k) = 0`;
2. **Affine Constraint Invariance**: Replacing `C -> A C` and `b_0 -> A b_0` for any invertible
   `A in GL_r` leaves `T_n(s)` identically invariant;
3. **Exact Local-Alternative Noncentrality Rate (Theorem 2(ii))**:
   `localAltNoncentrality n tau lam0 = n^{1 - tau} * lam0`, constant `lam0` at the Pitman
   boundary `tau = 1`, and diverging strictly above every bound `B` for all `tau < 1`, `lam0 > 0`;
4. **Downstream FD10 Power Attenuation**: Adding `+sigEps > 0` to `sigEta > 0` strictly shrinks
   the 1D Wald statistic `z^2 / (sigEta + sigEps) < z^2 / sigEta` for every `z != 0`;
5. **Section 4 Exact Antiderivatives (`HasDerivAt`)**:
   - Exact orthogonality of Karhunen–Loeve eigenfunctions `psi11 ⊥ psi12` and `psi21 ⊥ psi22`
     on `[0, 1]`;
   - Exact antiderivative of `(1/2)(gamma_1(s) - gamma_2(s))^2` yielding exact
     `Omega_Gamma = 1 - 4 / (3 pi) > 0`;
6. **ADNI Table 3 Demographic Totals & ADNI-2 Handedness Transposition Audit**:
   Verifies exact totals (`n = 936`, Gender `539/397`, Disease `253/471/212`) and proves the
   ADNI-2 handedness transposition (`738 + 20 + 9 = 767 != 861` and `62 + 4 + 103 = 169 != 75`,
   whereas transposing `9/103` to `103/9` restores `738 + 20 + 103 = 861` and `62 + 4 + 9 = 75`). -/
theorem solution_wald_test_power_rate_and_adni_audit :
    (∀ {r : ℕ} (Vinv : Matrix (Fin r) (Fin r) ℝ) (zeta : Fin r → ℝ),
      isPosDef Vinv → 0 ≤ waldPoint Vinv zeta ∧ (waldPoint Vinv zeta = 0 ↔ zeta = 0)) ∧
    (∀ {r m : ℕ} (pi : Fin m → ℝ) (Vinv : Fin m → Matrix (Fin r) (Fin r) ℝ)
      (zeta : Fin m → Fin r → ℝ),
      (∀ k : Fin m, 0 < pi k ∧ isPosDef (Vinv k)) →
      0 ≤ waldGlobal pi Vinv zeta ∧ (waldGlobal pi Vinv zeta = 0 ↔ ∀ k : Fin m, zeta k = 0)) ∧
    (∀ {r : ℕ} (A Ainv Vinv : Matrix (Fin r) (Fin r) ℝ) (zeta : Fin r → ℝ),
      Ainv * A = 1 →
      waldPoint (Ainvᵀ * Vinv * Ainv) (A.mulVec zeta) = waldPoint Vinv zeta) ∧
    (∀ (n : ℕ) (tau lam0 : ℝ), 0 < n →
      localAltNoncentrality n tau lam0 = (n : ℝ) ^ (1 - tau) * lam0) ∧
    (∀ (n : ℕ) (lam0 : ℝ), 0 < n → localAltNoncentrality n 1 lam0 = lam0) ∧
    (∀ (tau lam0 B : ℝ), tau < 1 → 0 < lam0 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < localAltNoncentrality n tau lam0) ∧
    (∀ (z sigEta sigEps : ℝ), z ≠ 0 → 0 < sigEta → 0 < sigEps →
      z ^ 2 / sigEta - z ^ 2 / (sigEta + sigEps) =
        z ^ 2 * sigEps / (sigEta * (sigEta + sigEps)) ∧
      z ^ 2 / (sigEta + sigEps) < z ^ 2 / sigEta) ∧
    ((∀ s : ℝ, HasDerivAt antiderivPsi1 (psi11 s * psi12 s) s) ∧
      antiderivPsi1 1 - antiderivPsi1 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt antiderivPsi2 (psi21 s * psi22 s) s) ∧
      antiderivPsi2 1 - antiderivPsi2 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt antiderivOmegaGamma ((1 / 2) * (simGamma1 s - simGamma2 s) ^ 2) s) ∧
      antiderivOmegaGamma 1 - antiderivOmegaGamma 0 = 1 - 4 / (3 * Real.pi) ∧
      0 < 1 - 4 / (3 * Real.pi)) ∧
    ((800 + 24 + 112 : ℕ) = 936 ∧ (465 + 13 + 61 : ℕ) = 539 ∧ (335 + 11 + 51 : ℕ) = 397 ∧
      (224 + 0 + 29 : ℕ) = 253 ∧ (389 + 24 + 58 : ℕ) = 471 ∧ (187 + 0 + 25 : ℕ) = 212 ∧
      (738 + 20 + 9 : ℕ) ≠ 861 ∧ (62 + 4 + 103 : ℕ) ≠ 75 ∧
      (738 + 20 + 103 : ℕ) = 861 ∧ (62 + 4 + 9 : ℕ) = 75) := by
  have hWaldPt : ∀ {r : ℕ} (Vinv : Matrix (Fin r) (Fin r) ℝ) (zeta : Fin r → ℝ),
      isPosDef Vinv → 0 ≤ waldPoint Vinv zeta ∧ (waldPoint Vinv zeta = 0 ↔ zeta = 0) := by
    intro r Vinv zeta hPD
    by_cases hz : zeta = 0
    · subst hz
      unfold waldPoint
      simp
    · have hpos : 0 < waldPoint Vinv zeta := hPD zeta hz
      exact ⟨hpos.le, ⟨fun h0 => absurd h0 hpos.ne', fun h0 => absurd h0 hz⟩⟩
  have hLocalEq : ∀ (n : ℕ) (tau lam0 : ℝ), 0 < n →
      localAltNoncentrality n tau lam0 = (n : ℝ) ^ (1 - tau) * lam0 := by
    intro n tau lam0 hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    unfold localAltNoncentrality
    have h1 : ((n : ℝ) ^ (-tau / 2)) ^ 2 = (n : ℝ) ^ (-tau) := by
      rw [sq, ← Real.rpow_add hnpos]
      congr 1; ring
    rw [h1]
    have h2 : (n : ℝ) ^ (-tau) * (n : ℝ) = (n : ℝ) ^ (1 - tau) := by
      calc
        (n : ℝ) ^ (-tau) * (n : ℝ) = (n : ℝ) ^ (-tau) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-tau + 1) := (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ (1 - tau) := by congr 1; ring
    rw [h2]
  refine ⟨hWaldPt, ?_, ?_, hLocalEq, ?_, ?_, ?_, ?_, ?_⟩
  · -- Global Wald statistic nonnegativity & zero characterization
    intro r m pi Vinv zeta hAll
    have hnn : ∀ k : Fin m, 0 ≤ pi k * waldPoint (Vinv k) (zeta k) := fun k =>
      mul_nonneg (hAll k).1.le (hWaldPt (Vinv k) (zeta k) (hAll k).2).1
    unfold waldGlobal
    refine ⟨Finset.sum_nonneg fun k _ => hnn k, ?_⟩
    constructor
    · intro h0 k
      have hk0 : pi k * waldPoint (Vinv k) (zeta k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp h0 k (Finset.mem_univ k)
      have hw0 : waldPoint (Vinv k) (zeta k) = 0 :=
        (mul_eq_zero.mp hk0).resolve_left (hAll k).1.ne'
      exact (hWaldPt (Vinv k) (zeta k) (hAll k).2).2.mp hw0
    · intro hz
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hz k]
      simp [waldPoint]
  · -- Affine constraint reparameterization invariance
    intro r A Ainv Vinv zeta hAinvA
    unfold waldPoint
    calc
      dotProduct (A.mulVec zeta) ((Ainvᵀ * Vinv * Ainv).mulVec (A.mulVec zeta))
          = dotProduct (A.mulVec zeta)
              ((Ainvᵀ * Vinv).mulVec ((Ainv * A).mulVec zeta)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (A.mulVec zeta) (Ainvᵀ.mulVec (Vinv.mulVec zeta)) := by
            rw [hAinvA, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct ((Ainv * A).mulVec zeta) (Vinv.mulVec zeta) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec]
      _ = dotProduct zeta (Vinv.mulVec zeta) := by rw [hAinvA, Matrix.one_mulVec]
  · -- Pitman boundary tau = 1
    intro n lam0 hn
    rw [hLocalEq n 1 lam0 hn]
    simp
  · -- Divergence for tau < 1 and lam0 > 0
    intro tau lam0 B htau hlam0
    have hexp : 0 < 1 - tau := sub_pos.mpr htau
    let M0 : ℝ := max 1 ((B / lam0) + 1)
    have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (M0 ^ ((1 - tau)⁻¹))
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hbase : M0 ^ ((1 - tau)⁻¹) < (n : ℝ) := lt_of_lt_of_le hN hnN
    have hpow : M0 < (n : ℝ) ^ (1 - tau) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hM0_pos.le _) hbase hexp
      rw [← Real.rpow_mul hM0_pos.le, inv_mul_cancel₀ hexp.ne', Real.rpow_one] at h1
      exact h1
    have hB : B / lam0 < (n : ℝ) ^ (1 - tau) := by
      have h2 : B / lam0 < M0 := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      exact lt_trans h2 hpow
    rw [hLocalEq n tau lam0 hn_pos]
    exact (div_lt_iff₀ hlam0).mp hB
  · -- Downstream FD10 Wald power attenuation
    intro z sigEta sigEps hz hEta hEps
    have hsum_pos : 0 < sigEta + sigEps := add_pos hEta hEps
    have hdiff : z ^ 2 / sigEta - z ^ 2 / (sigEta + sigEps) =
        z ^ 2 * sigEps / (sigEta * (sigEta + sigEps)) := by
      field_simp [hEta.ne', hsum_pos.ne']
      ring
    have hpos : 0 < z ^ 2 * sigEps / (sigEta * (sigEta + sigEps)) :=
      div_pos (mul_pos (sq_pos_of_ne_zero hz) hEps) (mul_pos hEta hsum_pos)
    exact ⟨hdiff, by linarith⟩
  · -- Section 4 exact HasDerivAt antiderivatives & Omega_Gamma = 1 - 4/(3 pi) > 0
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    have hd1 : ∀ s : ℝ, HasDerivAt antiderivPsi1 (psi11 s * psi12 s) s := by
      intro s
      unfold antiderivPsi1 psi11 psi12
      have h : HasDerivAt (fun x : ℝ => (x ^ 2 - x) / 4) ((2 * s ^ (2 - 1) - 1) / 4) s :=
        ((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).div_const 4
      convert h using 1
      ring
    have hv1 : antiderivPsi1 1 - antiderivPsi1 0 = 0 := by
      unfold antiderivPsi1; norm_num
    have hd2 : ∀ s : ℝ, HasDerivAt antiderivPsi2 (psi21 s * psi22 s) s := by
      intro s
      unfold antiderivPsi2 psi21 psi22
      have h : HasDerivAt (fun x : ℝ => x ^ 2 - x) (2 * s ^ (2 - 1) - 1) s :=
        (hasDerivAt_pow 2 s).sub (hasDerivAt_id s)
      convert h using 1
      ring
    have hv2 : antiderivPsi2 1 - antiderivPsi2 0 = 0 := by
      unfold antiderivPsi2; norm_num
    have hdOm : ∀ s : ℝ,
        HasDerivAt antiderivOmegaGamma ((1 / 2) * (simGamma1 s - simGamma2 s) ^ 2) s := by
      intro s
      unfold antiderivOmegaGamma simGamma1 simGamma2
      have ha1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      have ha2 : HasDerivAt (fun x : ℝ => 4 * Real.pi * x) (4 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
      have ha3 : HasDerivAt (fun x : ℝ => 3 * Real.pi * x) (3 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (3 * Real.pi)
      have ha4 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      have ht1 := ((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s ha1).div_const (4 * Real.pi)
      have ht2 := ((Real.hasDerivAt_sin (4 * Real.pi * s)).comp s ha2).div_const (8 * Real.pi)
      have ht3 := ((Real.hasDerivAt_cos (3 * Real.pi * s)).comp s ha3).div_const (3 * Real.pi)
      have ht4 := ((Real.hasDerivAt_cos (Real.pi * s)).comp s ha4).div_const Real.pi
      have hcomb := ((((hasDerivAt_id s).sub ht1).add ht2).sub ht3).add ht4
      have hderiv_eq :
          1 - Real.cos (2 * Real.pi * s) * (2 * Real.pi) / (4 * Real.pi) +
              Real.cos (4 * Real.pi * s) * (4 * Real.pi) / (8 * Real.pi) -
              -Real.sin (3 * Real.pi * s) * (3 * Real.pi) / (3 * Real.pi) +
              -Real.sin (Real.pi * s) * Real.pi / Real.pi =
          1 / 2 * (-(Real.sqrt 2 * Real.sin (Real.pi * s)) -
              Real.sqrt 2 * Real.cos (2 * Real.pi * s)) ^ 2 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hcos2 : Real.cos (2 * Real.pi * s) = 1 - 2 * (Real.sin (Real.pi * s)) ^ 2 := by
          have h := Real.cos_two_mul' (Real.pi * s)
          have hpy := Real.sin_sq_add_cos_sq (Real.pi * s)
          have harg : 2 * (Real.pi * s) = 2 * Real.pi * s := by ring
          rw [harg] at h
          linarith
        have hcos4 : Real.cos (4 * Real.pi * s) = 2 * (Real.cos (2 * Real.pi * s)) ^ 2 - 1 := by
          have h := Real.cos_two_mul (2 * Real.pi * s)
          have harg : 2 * (2 * Real.pi * s) = 4 * Real.pi * s := by ring
          rw [harg] at h
          exact h
        have hsin3 : Real.sin (3 * Real.pi * s) - Real.sin (Real.pi * s) =
            2 * Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) := by
          have hadd : Real.sin (2 * Real.pi * s + Real.pi * s) =
              Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * s) +
                Real.cos (2 * Real.pi * s) * Real.sin (Real.pi * s) :=
            Real.sin_add (2 * Real.pi * s) (Real.pi * s)
          have hsub : Real.sin (2 * Real.pi * s - Real.pi * s) =
              Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * s) -
                Real.cos (2 * Real.pi * s) * Real.sin (Real.pi * s) :=
            Real.sin_sub (2 * Real.pi * s) (Real.pi * s)
          have h3 : 2 * Real.pi * s + Real.pi * s = 3 * Real.pi * s := by ring
          have h1 : 2 * Real.pi * s - Real.pi * s = Real.pi * s := by ring
          rw [h3] at hadd; rw [h1] at hsub
          linarith
        have hrhs :
            1 / 2 * (-(Real.sqrt 2 * Real.sin (Real.pi * s)) -
              Real.sqrt 2 * Real.cos (2 * Real.pi * s)) ^ 2 =
            (Real.sin (Real.pi * s)) ^ 2 + (Real.cos (2 * Real.pi * s)) ^ 2 +
              2 * Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) := by
          have hfac :
              1 / 2 * (-(Real.sqrt 2 * Real.sin (Real.pi * s)) -
                Real.sqrt 2 * Real.cos (2 * Real.pi * s)) ^ 2 =
              (Real.sqrt 2) ^ 2 / 2 *
                ((Real.sin (Real.pi * s)) ^ 2 + (Real.cos (2 * Real.pi * s)) ^ 2 +
                  2 * Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s)) := by ring
          rw [hfac, hsq2]
          ring
        rw [hrhs]
        have hclean :
            1 - Real.cos (2 * Real.pi * s) * (2 * Real.pi) / (4 * Real.pi) +
                Real.cos (4 * Real.pi * s) * (4 * Real.pi) / (8 * Real.pi) -
                -Real.sin (3 * Real.pi * s) * (3 * Real.pi) / (3 * Real.pi) +
                -Real.sin (Real.pi * s) * Real.pi / Real.pi =
            1 - Real.cos (2 * Real.pi * s) / 2 + Real.cos (4 * Real.pi * s) / 2 +
              (Real.sin (3 * Real.pi * s) - Real.sin (Real.pi * s)) := by
          field_simp [hpi_ne]
          ring
        rw [hclean, hcos4, hsin3]
        linarith [hcos2]
      rw [← hderiv_eq]
      exact hcomb
    have hvOm : antiderivOmegaGamma 1 - antiderivOmegaGamma 0 = 1 - 4 / (3 * Real.pi) := by
      unfold antiderivOmegaGamma
      have hs2 : Real.sin (2 * Real.pi * 1) = 0 := by
        rw [mul_one]; exact Real.sin_two_pi
      have hs4 : Real.sin (4 * Real.pi * 1) = 0 := by
        have : 4 * Real.pi * 1 = (4 : ℤ) * Real.pi := by push_cast; ring
        rw [this]; exact Real.sin_int_mul_pi 4
      have hc3 : Real.cos (3 * Real.pi * 1) = -1 := by
        have : 3 * Real.pi * 1 = 2 * Real.pi + Real.pi := by ring
        rw [this, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi]
        ring
      have hc1 : Real.cos (Real.pi * 1) = -1 := by rw [mul_one]; exact Real.cos_pi
      rw [hs2, hs4, hc3, hc1]
      simp [Real.sin_zero, Real.cos_zero]
      field_simp [hpi_ne]
      ring
    have hOmPos : 0 < 1 - 4 / (3 * Real.pi) := by
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hlt : 4 / (3 * Real.pi) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    exact ⟨hd1, hv1, hd2, hv2, hdOm, hvOm, hOmPos⟩
  · -- ADNI Table 3 demographic totals & ADNI-2 handedness transposition
    norm_num

end

end BioProblems.FunctionalHybridFactorImaging
