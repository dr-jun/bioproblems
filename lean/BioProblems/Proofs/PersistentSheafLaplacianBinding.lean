import BioProblems.Statements.PersistentSheafLaplacianBinding

/-!
# Verified Proofs: PSLL Persistent Sheaf Laplacian for Protein-Ligand Binding Affinity

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.PersistentSheafLaplacianBinding` for Zia, Jones, Wei (2026),
`arXiv:2609.05475`.
-/

namespace BioProblems.Proofs.PersistentSheafLaplacianBinding

open Matrix
open BioProblems.Statements.PersistentSheafLaplacianBinding

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    dotProduct v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold dotProduct at h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp h
    funext i
    have hi : v i * v i = 0 := hzero i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · intro h
    rw [h]; simp

private lemma dotProduct_transpose_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    dotProduct u (Mᵀ.mulVec v) = dotProduct (M.mulVec u) v := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma vrCoboundary_mulVec_apply {n e : ℕ} (q : Fin n → ℝ)
    (edges : Fin e → Fin n × Fin n) (r : Fin e → ℝ)
    (hvalid : ∀ k : Fin e, (edges k).1 ≠ (edges k).2 ∧ 0 < r k)
    (u : Fin n → ℝ) (k : Fin e) :
    (vrCoboundary q edges r).mulVec u k =
      (q (edges k).1 * u (edges k).2 - q (edges k).2 * u (edges k).1) / r k := by
  have hne : (edges k).1 ≠ (edges k).2 := (hvalid k).1
  have hne' : (edges k).2 ≠ (edges k).1 := Ne.symm hne
  unfold Matrix.mulVec dotProduct vrCoboundary
  simp only [Matrix.of_apply]
  have hsum :
      ∑ j : Fin n,
        (if j = (edges k).1 then -(q (edges k).2) / r k
         else if j = (edges k).2 then q (edges k).1 / r k else 0) * u j =
      (-(q (edges k).2) / r k) * u (edges k).1 + (q (edges k).1 / r k) * u (edges k).2 := by
    have hsplit :
        ∀ j : Fin n,
          (if j = (edges k).1 then -(q (edges k).2) / r k
           else if j = (edges k).2 then q (edges k).1 / r k else 0) * u j =
          (if j = (edges k).1 then (-(q (edges k).2) / r k) * u (edges k).1 else 0) +
          (if j = (edges k).2 then (q (edges k).1 / r k) * u (edges k).2 else 0) := by
      intro j
      by_cases h1 : j = (edges k).1
      · subst h1; simp [hne]
      · by_cases h2 : j = (edges k).2
        · subst h2; simp [hne']
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [hsum]
  ring

theorem solution_vr_sheaf_laplacian_and_charge_kernel :
    TargetVRSheafLaplacianAndChargeKernel := by
  intro n e q edges r hvalid
  set D := vrCoboundary q edges r
  set L := vrLaplacian q edges r
  have hsym : Lᵀ = L := by
    change (Dᵀ * D)ᵀ = Dᵀ * D
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hquad : ∀ u : Fin n → ℝ,
      dotProduct u (L.mulVec u) =
        ∑ k : Fin e, ((q (edges k).1 * u (edges k).2 - q (edges k).2 * u (edges k).1) / r k) ^ 2 := by
    intro u
    have h1 : dotProduct u (L.mulVec u) = dotProduct (D.mulVec u) (D.mulVec u) := by
      change dotProduct u ((Dᵀ * D).mulVec u) = dotProduct (D.mulVec u) (D.mulVec u)
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
    rw [h1]
    unfold dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vrCoboundary_mulVec_apply q edges r hvalid u k]
    ring
  have hpsd : ∀ u : Fin n → ℝ, 0 ≤ dotProduct u (L.mulVec u) := by
    intro u
    rw [hquad u]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have htr : Matrix.trace L =
      ∑ k : Fin e, ((q (edges k).1) ^ 2 + (q (edges k).2) ^ 2) / (r k) ^ 2 := by
    unfold Matrix.trace Matrix.diag
    change ∑ m : Fin n, (Dᵀ * D) m m = _
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : (edges k).1 ≠ (edges k).2 := (hvalid k).1
    have hne' : (edges k).2 ≠ (edges k).1 := Ne.symm hne
    have hterm : ∀ m : Fin n,
        D k m * D k m =
          (if m = (edges k).1 then (-(q (edges k).2) / r k) ^ 2 else 0) +
          (if m = (edges k).2 then (q (edges k).1 / r k) ^ 2 else 0) := by
      intro m
      change (vrCoboundary q edges r k m) * (vrCoboundary q edges r k m) = _
      unfold vrCoboundary
      simp only [Matrix.of_apply]
      by_cases h1 : m = (edges k).1
      · subst h1; simp [hne]; ring
      · by_cases h2 : m = (edges k).2
        · subst h2; simp [hne']; ring
        · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [ite_true]
    ring
  have hDq : D.mulVec q = 0 := by
    funext k
    rw [vrCoboundary_mulVec_apply q edges r hvalid q k]
    have hnum : q (edges k).1 * q (edges k).2 - q (edges k).2 * q (edges k).1 = 0 := by ring
    simp [hnum]
  have hLq : L.mulVec q = 0 := by
    change (Dᵀ * D).mulVec q = 0
    rw [← Matrix.mulVec_mulVec, hDq, Matrix.mulVec_zero]
  refine ⟨hsym, hquad, hpsd, htr, hDq, hLq, ?_⟩
  intro u hLu k hq1 hq2
  have h0 : dotProduct u (L.mulVec u) = 0 := by rw [hLu, dotProduct_zero]
  rw [hquad u] at h0
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h0 k (Finset.mem_univ k)
  have hdiv0 : (q (edges k).1 * u (edges k).2 - q (edges k).2 * u (edges k).1) / r k = 0 :=
    sq_eq_zero_iff.mp hk0
  have hrne : r k ≠ 0 := ne_of_gt (hvalid k).2
  have hnum0 : q (edges k).1 * u (edges k).2 - q (edges k).2 * u (edges k).1 = 0 :=
    (div_eq_zero_iff.mp hdiv0).resolve_right hrne
  field_simp [hq1, hq2]
  linarith

theorem solution_alpha_cochain_compatibility_and_non_gabriel_audit :
    TargetAlphaCochainCompatibilityAndNonGabrielAudit := by
  constructor
  · intro q0 q1 q2 r01 r02 r12 rho01 rho02 rho12 hr01 hr02 hr12 hrho01 hrho02 hrho12
    have hr01ne : r01 ≠ 0 := ne_of_gt hr01
    have hr02ne : r02 ≠ 0 := ne_of_gt hr02
    have hr12ne : r12 ≠ 0 := ne_of_gt hr12
    have hrho01ne : rho01 ≠ 0 := ne_of_gt hrho01
    have hrho02ne : rho02 ≠ 0 := ne_of_gt hrho02
    have hrho12ne : rho12 ≠ 0 := ne_of_gt hrho12
    have hc0 : Matrix.vecMul (alphaD1_pub q0 q1 q2 r01 r02 r12) (alphaD0 q0 q1 q2 rho01 rho02 rho12) 0 =
        (q1 * q2 / r12) * (1 / (r01 * rho02) - 1 / (r02 * rho01)) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_pub, alphaD0]
      field_simp [hr01ne, hr02ne, hr12ne, hrho01ne, hrho02ne]
      ring
    have hc1 : Matrix.vecMul (alphaD1_pub q0 q1 q2 r01 r02 r12) (alphaD0 q0 q1 q2 rho01 rho02 rho12) 1 =
        (q0 * q2 / r02) * (1 / (r12 * rho01) - 1 / (r01 * rho12)) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_pub, alphaD0]
      field_simp [hr01ne, hr02ne, hr12ne, hrho01ne, hrho12ne]
      ring
    have hc2 : Matrix.vecMul (alphaD1_pub q0 q1 q2 r01 r02 r12) (alphaD0 q0 q1 q2 rho01 rho02 rho12) 2 =
        (q0 * q1 / r01) * (1 / (r02 * rho12) - 1 / (r12 * rho02)) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_pub, alphaD0]
      field_simp [hr01ne, hr02ne, hr12ne, hrho02ne, hrho12ne]
      ring
    refine ⟨hc0, hc1, hc2, ?_, ?_, ?_⟩
    · intro hq0 hq1 hq2
      rw [hc0, hc1, hc2]
      have hf0 : q1 * q2 / r12 ≠ 0 := div_ne_zero (mul_ne_zero hq1 hq2) hr12ne
      have hf1 : q0 * q2 / r02 ≠ 0 := div_ne_zero (mul_ne_zero hq0 hq2) hr02ne
      have hf2 : q0 * q1 / r01 ≠ 0 := div_ne_zero (mul_ne_zero hq0 hq1) hr01ne
      constructor
      · rintro ⟨h0, h1, h2⟩
        have e0 : 1 / (r01 * rho02) - 1 / (r02 * rho01) = 0 := (mul_eq_zero.mp h0).resolve_left hf0
        have e2 : 1 / (r02 * rho12) - 1 / (r12 * rho02) = 0 := (mul_eq_zero.mp h2).resolve_left hf2
        constructor
        · field_simp [hr01ne, hr02ne, hrho01ne, hrho02ne] at e0 ⊢; linarith
        · field_simp [hr02ne, hr12ne, hrho02ne, hrho12ne] at e2 ⊢; linarith
      · rintro ⟨h12, h23⟩
        have h13 : rho01 / r01 = rho12 / r12 := h12.trans h23
        refine ⟨?_, ?_, ?_⟩
        · have : 1 / (r01 * rho02) - 1 / (r02 * rho01) = 0 := by
            field_simp [hr01ne, hr02ne, hrho01ne, hrho02ne] at h12 ⊢; linarith
          rw [this, mul_zero]
        · have : 1 / (r12 * rho01) - 1 / (r01 * rho12) = 0 := by
            field_simp [hr01ne, hr12ne, hrho01ne, hrho12ne] at h13 ⊢; linarith
          rw [this, mul_zero]
        · have : 1 / (r02 * rho12) - 1 / (r12 * rho02) = 0 := by
            field_simp [hr02ne, hr12ne, hrho02ne, hrho12ne] at h23 ⊢; linarith
          rw [this, mul_zero]
    · intro h1 h2 h3
      funext i
      fin_cases i
      · change Matrix.vecMul (alphaD1_pub q0 q1 q2 r01 r02 r12) (alphaD0 q0 q1 q2 rho01 rho02 rho12) 0 = 0
        rw [hc0, h1, h2]; ring
      · change Matrix.vecMul (alphaD1_pub q0 q1 q2 r01 r02 r12) (alphaD0 q0 q1 q2 rho01 rho02 rho12) 1 = 0
        rw [hc1, h1, h3]; ring
      · change Matrix.vecMul (alphaD1_pub q0 q1 q2 r01 r02 r12) (alphaD0 q0 q1 q2 rho01 rho02 rho12) 2 = 0
        rw [hc2, h2, h3]; ring
    · funext i
      fin_cases i
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_corr, alphaD0]
        field_simp [hrho01ne, hrho02ne, hrho12ne]; ring
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_corr, alphaD0]
        field_simp [hrho01ne, hrho02ne, hrho12ne]; ring
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_corr, alphaD0]
        field_simp [hrho01ne, hrho02ne, hrho12ne]; ring
  · constructor <;>
      (simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, alphaD1_pub, alphaD0]; norm_num)

theorem solution_persistent_sheaf_laplacian_hodge_kernel :
    TargetPersistentSheafLaplacianHodgeKernel := by
  intro n m p A B _hAB
  set Δ := pslOperator A B
  have hsym : Δᵀ = Δ := by
    change (Aᵀ * A + B * Bᵀ)ᵀ = Aᵀ * A + B * Bᵀ
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hsplit : ∀ v : Fin n → ℝ,
      dotProduct v (Δ.mulVec v) =
        dotProduct (A.mulVec v) (A.mulVec v) + dotProduct (Bᵀ.mulVec v) (Bᵀ.mulVec v) := by
    intro v
    change dotProduct v ((Aᵀ * A + B * Bᵀ).mulVec v) = _
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : dotProduct v (Aᵀ.mulVec (A.mulVec v)) = dotProduct (A.mulVec v) (A.mulVec v) :=
      dotProduct_transpose_mulVec A v (A.mulVec v)
    have h2 : dotProduct v (B.mulVec (Bᵀ.mulVec v)) = dotProduct (Bᵀ.mulVec v) (Bᵀ.mulVec v) := by
      have := dotProduct_transpose_mulVec Bᵀ v (Bᵀ.mulVec v)
      simpa [Matrix.transpose_transpose] using this
    rw [h1, h2]
  have hpsd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Δ.mulVec v) := by
    intro v
    rw [hsplit v]
    exact add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)
  have hker : ∀ v : Fin n → ℝ, Δ.mulVec v = 0 ↔ (A.mulVec v = 0 ∧ Bᵀ.mulVec v = 0) := by
    intro v
    constructor
    · intro h0
      have hd : dotProduct v (Δ.mulVec v) = 0 := by rw [h0, dotProduct_zero]
      rw [hsplit v] at hd
      have hA_nn : 0 ≤ dotProduct (A.mulVec v) (A.mulVec v) := dotProduct_self_nonneg _
      have hB_nn : 0 ≤ dotProduct (Bᵀ.mulVec v) (Bᵀ.mulVec v) := dotProduct_self_nonneg _
      have hA0 : dotProduct (A.mulVec v) (A.mulVec v) = 0 := by linarith
      have hB0 : dotProduct (Bᵀ.mulVec v) (Bᵀ.mulVec v) = 0 := by linarith
      exact ⟨(dotProduct_self_eq_zero_iff _).mp hA0, (dotProduct_self_eq_zero_iff _).mp hB0⟩
    · rintro ⟨hA, hB⟩
      change (Aᵀ * A + B * Bᵀ).mulVec v = 0
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  refine ⟨hsym, hsplit, hpsd, hker, ?_⟩
  intro v hv w
  have hBt : Bᵀ.mulVec v = 0 := (hker v).mp hv |>.2
  have h1 : dotProduct v (B.mulVec w) = dotProduct (Bᵀ.mulVec v) w := by
    have := dotProduct_transpose_mulVec Bᵀ v w
    simpa [Matrix.transpose_transpose] using this
  rw [h1, hBt, zero_dotProduct]

end BioProblems.Proofs.PersistentSheafLaplacianBinding
