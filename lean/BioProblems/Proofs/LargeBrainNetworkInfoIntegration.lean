import BioProblems.Statements.LargeBrainNetworkInfoIntegration

/-!
# Proofs for Information Integration in Large Brain Networks

Complete machine-checked Lean 4 proofs for Daniel Toker and Friedrich T. Sommer (2019),
*PLoS Computational Biology* 15(2): e1006807
(DOI:10.1371/journal.pcbi.1006807, PMC6382174, PMID:30730907).
-/

namespace BioProblems.LargeBrainNetworkInfoIntegration

/-! ## Theorem 1: Linear Gaussian regression, KL optimality, and Eq. `(6)` / Eq. `(1)` errata -/

private lemma symm_inv_of_isSymm {n : ℕ} {S Sinv : Matrix (Fin n) (Fin n) ℝ}
    (hsym : S.IsSymm) (hR : S * Sinv = 1) : Sinv.transpose = Sinv := by
  have hSt : S.transpose = S := hsym
  calc Sinv.transpose = Sinv.transpose * 1 := (Matrix.mul_one _).symm
    _ = Sinv.transpose * (S * Sinv) := by rw [hR]
    _ = Sinv.transpose * (S.transpose * Sinv) := by rw [hSt]
    _ = (Sinv.transpose * S.transpose) * Sinv := by rw [Matrix.mul_assoc]
    _ = (S * Sinv).transpose * Sinv := by rw [Matrix.transpose_mul]
    _ = (1 : Matrix (Fin n) (Fin n) ℝ).transpose * Sinv := by rw [hR]
    _ = 1 * Sinv := by rw [Matrix.transpose_one]
    _ = Sinv := Matrix.one_mul _

private lemma log_div_le_div_sub_one {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    0 ≤ Real.log (v / m) + m / v - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hm hv)
  have hneg : Real.log (v / m) = -Real.log (m / v) := by
    rw [Real.log_div (ne_of_gt hv) (ne_of_gt hm), Real.log_div (ne_of_gt hm) (ne_of_gt hv)]
    ring
  linarith

private lemma log_div_add_div_sub_one_eq_zero_iff {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Real.log (v / m) + m / v - 1 = 0 ↔ v = m := by
  constructor
  · intro heq
    have hlog : Real.log (m / v) = m / v - 1 := by
      have hneg : Real.log (v / m) = -Real.log (m / v) := by
        rw [Real.log_div (ne_of_gt hv) (ne_of_gt hm), Real.log_div (ne_of_gt hm) (ne_of_gt hv)]
        ring
      linarith
    by_contra hne
    have hdiv_ne : m / v ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq (ne_of_gt hv)).mp h1).symm
    have hlog_ne : Real.log (m / v) ≠ 0 := by
      rw [Real.log_ne_zero]
      exact ⟨ne_of_gt (div_pos hm hv), hdiv_ne, ne_of_gt (by linarith [div_pos hm hv])⟩
    have hstrict := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (div_pos hm hv)] at hstrict
    linarith
  · intro hvm
    subst hvm
    rw [div_self (ne_of_gt hm), Real.log_one]
    ring

private lemma phiGSpectral_eq_sum {n : ℕ} {e m : Fin n → ℝ}
    (he : ∀ i, 0 < e i) (hm : ∀ i, 0 < m i) :
    phiGSpectral e m = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (m i / e i) := by
  unfold phiGSpectral
  have hpe : ∏ i : Fin n, e i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (he i)
  have hpm : ∏ i : Fin n, m i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hm i)
  rw [Real.log_div hpm hpe,
      Real.log_prod (fun i _ => ne_of_gt (hm i)),
      Real.log_prod (fun i _ => ne_of_gt (he i)),
      ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (ne_of_gt (hm i)) (ne_of_gt (he i))]

theorem solution_linear_gaussian_regression_and_eq6_erratum :
    StatementLinearGaussianRegressionAndEq6Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n S00 S00inv S10 S11 See A' hsym hR hL
    dsimp only
    have hinv_sym : S00inv.transpose = S00inv := symm_inv_of_isSymm hsym hR
    have hAS00 : regMatrix S10 S00inv * S00 = S10 := by
      unfold regMatrix; rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    have hS10At : S10 * (regMatrix S10 S00inv).transpose = regMatrix S10 S00inv * S10.transpose := by
      unfold regMatrix
      rw [Matrix.transpose_mul, hinv_sym, Matrix.mul_assoc]
    have hAS00At : regMatrix S10 S00inv * S00 * (regMatrix S10 S00inv).transpose =
        regMatrix S10 S00inv * S10.transpose := by
      rw [hAS00, hS10At]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold condCovExact
      rw [hAS00At, hS10At]
      abel
    · unfold condCovExact
      rw [hAS00At]
    · unfold disconnectedErrCov
      simp
    · unfold disconnectedErrCov condCovExact
      rw [sub_zero, hAS00At]
      abel
    · intro hpsd x
      unfold disconnectedErrCov
      rw [Matrix.add_mulVec, dotProduct_add]
      set B := regMatrix S10 S00inv - A'
      have hquad : dotProduct x ((B * S00 * B.transpose).mulVec x) =
          dotProduct (B.transpose.mulVec x) (S00.mulVec (B.transpose.mulVec x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      rw [hquad]
      linarith [hpsd (B.transpose.mulVec x)]
  · intro n e m v he hm hv
    have hdiff : gaussKLSpectral e m v - phiGSpectral e m =
        (1 / 2 : ℝ) * ∑ i : Fin n, (Real.log (v i / m i) + m i / v i - 1) := by
      rw [phiGSpectral_eq_sum he hm]
      unfold gaussKLSpectral
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_div (ne_of_gt (hv i)) (ne_of_gt (he i)),
          Real.log_div (ne_of_gt (hm i)) (ne_of_gt (he i)),
          Real.log_div (ne_of_gt (hv i)) (ne_of_gt (hm i))]
      ring
    have hnonneg : ∀ i : Fin n, 0 ≤ Real.log (v i / m i) + m i / v i - 1 :=
      fun i => log_div_le_div_sub_one (hm i) (hv i)
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (Real.log (v i / m i) + m i / v i - 1) :=
      Finset.sum_nonneg fun i _ => hnonneg i
    refine ⟨by linarith, ?_, ?_⟩
    · constructor
      · intro heq
        have hzero : ∑ i : Fin n, (Real.log (v i / m i) + m i / v i - 1) = 0 := by linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hzero
        intro i
        exact (log_div_add_div_sub_one_eq_zero_iff (hm i) (hv i)).mp (hall i (Finset.mem_univ i))
      · intro hvm
        have hzero : ∑ i : Fin n, (Real.log (v i / m i) + m i / v i - 1) = 0 :=
          Finset.sum_eq_zero fun i _ =>
            (log_div_add_div_sub_one_eq_zero_iff (hm i) (hv i)).mpr (hvm i)
        linarith
    · intro hle
      rw [phiGSpectral_eq_sum he hm]
      have hterm_nonneg : ∀ i : Fin n, 0 ≤ Real.log (m i / e i) := fun i =>
        Real.log_nonneg ((one_le_div (he i)).mpr (hle i))
      have hsum_m_nonneg : 0 ≤ ∑ i : Fin n, Real.log (m i / e i) :=
        Finset.sum_nonneg fun i _ => hterm_nonneg i
      refine ⟨by positivity, ?_⟩
      constructor
      · intro hzero
        have hsum0 : ∑ i : Fin n, Real.log (m i / e i) = 0 := by linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nonneg i)).mp hsum0
        intro i
        have hli := hall i (Finset.mem_univ i)
        have hdiv1 : m i / e i = 1 := by
          have := congrArg Real.exp hli
          rwa [Real.exp_log (div_pos (hm i) (he i)), Real.exp_zero] at this
        exact (div_eq_one_iff_eq (ne_of_gt (he i))).mp hdiv1
      · intro hme
        have hsum0 : ∑ i : Fin n, Real.log (m i / e i) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hme i, div_self (ne_of_gt (he i)), Real.log_one]
        rw [hsum0, mul_zero]
  · intro n S00 S00inv S10 S11 hsym hR hL
    dsimp only
    have hinv_sym : S00inv.transpose = S00inv := symm_inv_of_isSymm hsym hR
    have hAS00 : regMatrix S10 S00inv * S00 = S10 := by
      unfold regMatrix; rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    have hAS00At : regMatrix S10 S00inv * S00 * (regMatrix S10 S00inv).transpose =
        regMatrix S10 S00inv * S10.transpose := by
      rw [hAS00]
      unfold regMatrix
      rw [Matrix.transpose_mul, hinv_sym, Matrix.mul_assoc]
    have hdiff : condCovPrintedEq6 S00 S10 S00inv - condCovExact S11 S10 S00inv = S00 - S11 := by
      unfold condCovPrintedEq6 condCovExact; abel
    refine ⟨hdiff, ?_, ?_⟩
    · constructor
      · intro heq
        have : S00 - S11 = 0 := by rw [← hdiff, heq, sub_self]
        exact (sub_eq_zero.mp this).symm
      · intro heq; rw [heq]; rfl
    · unfold disconnectedErrCov condCovPrintedEq6
      rw [sub_zero, hAS00At]
      abel
  · intro a s0 sE hs0 _
    dsimp only
    have hs0ne : s0 ≠ 0 := ne_of_gt hs0
    refine ⟨?_, ?_, ?_⟩
    · simp only [condCovExact, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      field_simp [hs0ne]
      ring
    · simp only [condCovPrintedEq6, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      field_simp [hs0ne]
    · intro habs
      simp only [condCovPrintedEq6, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      have hsq : 1 < a ^ 2 := by
        have h1 : (1 : ℝ) ^ 2 < |a| ^ 2 := pow_lt_pow_left₀ habs (by norm_num) (by norm_num)
        rw [sq_abs] at h1; linarith
      have heq : s0 - a * s0 * s0⁻¹ * (a * s0) = (1 - a ^ 2) * s0 := by
        field_simp [hs0ne]
      rw [heq]
      nlinarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [condCovExact, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]; norm_num
    · simp only [condCovPrintedEq6, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]; norm_num
    · simp only [condCovExact, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]; norm_num
    · simp only [condCovPrintedEq6, regMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]; norm_num
  · intro m tau htau hlt
    simp only [Nat.card_Icc]
    omega

/-! ## Theorem 2: Exact closed-form two-node Gaussian `Phi^G` and phase transition -/

private lemma twoNodeDiagDet_eq (e1 e2 s1 s2 a12 a21 d1 d2 : ℝ) :
    twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2 =
      e1 * e2 + e2 * s1 * d1 ^ 2 + e1 * s2 * d2 ^ 2 +
        e2 * s2 * a12 ^ 2 + e1 * s1 * a21 ^ 2 + s1 * s2 * (d1 * d2 - a12 * a21) ^ 2 := by
  simp only [twoNodeDiagDet, disconnectedErrCov, mat2, Matrix.det_fin_two,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma twoNode_weak_gap_identity {e1 e2 s1 s2 a12 a21 d1 d2 : ℝ}
    (he1 : 0 < e1) (he2 : 0 < e2) (hs1 : 0 < s1) (hs2 : 0 < s2) :
    twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2 - twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 =
      (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 +
      2 * Real.sqrt (s1 * s2) * |d1 * d2| * (Real.sqrt (e1 * e2) - |a12 * a21| * Real.sqrt (s1 * s2)) +
      2 * s1 * s2 * (|d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21)) +
      s1 * s2 * (d1 * d2) ^ 2 := by
  rw [twoNodeDiagDet_eq]
  unfold twoNodeWeakOptDet
  have h1 : Real.sqrt (e2 * s1) ^ 2 = e2 * s1 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (e1 * s2) ^ 2 = e1 * s2 := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (s1 * s2) ^ 2 = s1 * s2 := Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt (e2 * s1) * Real.sqrt (e1 * s2) =
      Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have habs1 : |d1| ^ 2 = d1 ^ 2 := sq_abs d1
  have habs2 : |d2| ^ 2 = d2 ^ 2 := sq_abs d2
  have habs_mul : |d1| * |d2| = |d1 * d2| := (abs_mul d1 d2).symm
  have habs_mul2 : |d1 * d2| * |a12 * a21| = |d1 * d2 * (a12 * a21)| :=
    (abs_mul (d1 * d2) (a12 * a21)).symm
  calc e1 * e2 + e2 * s1 * d1 ^ 2 + e1 * s2 * d2 ^ 2 +
        e2 * s2 * a12 ^ 2 + e1 * s1 * a21 ^ 2 + s1 * s2 * (d1 * d2 - a12 * a21) ^ 2 -
        (e1 + s2 * a12 ^ 2) * (e2 + s1 * a21 ^ 2)
      = (e2 * s1 * d1 ^ 2 + e1 * s2 * d2 ^ 2 -
          2 * (Real.sqrt (e2 * s1) * Real.sqrt (e1 * s2)) * (|d1| * |d2|)) +
        2 * (Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2)) * |d1 * d2| -
        2 * (Real.sqrt (s1 * s2) ^ 2) * (|d1 * d2| * |a12 * a21|) +
        2 * s1 * s2 * (|d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21)) +
        s1 * s2 * (d1 * d2) ^ 2 := by
          rw [hprod, h3, habs_mul, habs_mul2]; ring
    _ = (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 +
        2 * Real.sqrt (s1 * s2) * |d1 * d2| * (Real.sqrt (e1 * e2) - |a12 * a21| * Real.sqrt (s1 * s2)) +
        2 * s1 * s2 * (|d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21)) +
        s1 * s2 * (d1 * d2) ^ 2 := by
          have hexp : (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 =
              e2 * s1 * d1 ^ 2 + e1 * s2 * d2 ^ 2 -
                2 * (Real.sqrt (e2 * s1) * Real.sqrt (e1 * s2)) * (|d1| * |d2|) := by
            calc (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2
                = Real.sqrt (e2 * s1) ^ 2 * |d1| ^ 2 + Real.sqrt (e1 * s2) ^ 2 * |d2| ^ 2 -
                  2 * (Real.sqrt (e2 * s1) * Real.sqrt (e1 * s2)) * (|d1| * |d2|) := by ring
              _ = _ := by rw [h1, h2, habs1, habs2]
          rw [hexp]; ring

private lemma twoNode_strong_gap_identity {e1 e2 s1 s2 a12 a21 d1 d2 : ℝ}
    (he1 : 0 < e1) (he2 : 0 < e2) (hs1 : 0 < s1) (hs2 : 0 < s2) :
    twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2 - twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 =
      (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 +
      2 * s1 * s2 * (|d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21)) +
      (Real.sqrt (s1 * s2) * (|d1 * d2| - |a12 * a21|) + Real.sqrt (e1 * e2)) ^ 2 := by
  rw [twoNodeDiagDet_eq]
  unfold twoNodeStrongOptDet
  have h1 : Real.sqrt (e2 * s1) ^ 2 = e2 * s1 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (e1 * s2) ^ 2 = e1 * s2 := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (s1 * s2) ^ 2 = s1 * s2 := Real.sq_sqrt (by positivity)
  have h4 : Real.sqrt (e1 * e2) ^ 2 = e1 * e2 := Real.sq_sqrt (by positivity)
  have h5 : Real.sqrt (e2 * s2) ^ 2 = e2 * s2 := Real.sq_sqrt (by positivity)
  have h6 : Real.sqrt (e1 * s1) ^ 2 = e1 * s1 := Real.sq_sqrt (by positivity)
  have hprod1 : Real.sqrt (e2 * s1) * Real.sqrt (e1 * s2) =
      Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hprod2 : Real.sqrt (e2 * s2) * Real.sqrt (e1 * s1) =
      Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have habs_d1 : |d1| ^ 2 = d1 ^ 2 := sq_abs d1
  have habs_d2 : |d2| ^ 2 = d2 ^ 2 := sq_abs d2
  have habs_a12 : |a12| ^ 2 = a12 ^ 2 := sq_abs a12
  have habs_a21 : |a21| ^ 2 = a21 ^ 2 := sq_abs a21
  have habs_dd : |d1 * d2| ^ 2 = (d1 * d2) ^ 2 := sq_abs (d1 * d2)
  have habs_aa : |a12 * a21| ^ 2 = (a12 * a21) ^ 2 := sq_abs (a12 * a21)
  have habs_m1 : |d1| * |d2| = |d1 * d2| := (abs_mul d1 d2).symm
  have habs_m2 : |a12| * |a21| = |a12 * a21| := (abs_mul a12 a21).symm
  have habs_m3 : |d1 * d2| * |a12 * a21| = |d1 * d2 * (a12 * a21)| :=
    (abs_mul (d1 * d2) (a12 * a21)).symm
  have hexp_strong : (|a12| * Real.sqrt (e2 * s2) + |a21| * Real.sqrt (e1 * s1)) ^ 2 =
      e2 * s2 * a12 ^ 2 + e1 * s1 * a21 ^ 2 +
        2 * |a12 * a21| * (Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2)) := by
    calc (|a12| * Real.sqrt (e2 * s2) + |a21| * Real.sqrt (e1 * s1)) ^ 2
        = |a12| ^ 2 * Real.sqrt (e2 * s2) ^ 2 + |a21| ^ 2 * Real.sqrt (e1 * s1) ^ 2 +
          2 * (|a12| * |a21|) * (Real.sqrt (e2 * s2) * Real.sqrt (e1 * s1)) := by ring
      _ = _ := by rw [habs_a12, habs_a21, h5, h6, habs_m2, hprod2]; ring
  have hexp_sq1 : (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 =
      e2 * s1 * d1 ^ 2 + e1 * s2 * d2 ^ 2 -
        2 * |d1 * d2| * (Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2)) := by
    calc (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2
        = Real.sqrt (e2 * s1) ^ 2 * |d1| ^ 2 + Real.sqrt (e1 * s2) ^ 2 * |d2| ^ 2 -
          2 * (|d1| * |d2|) * (Real.sqrt (e2 * s1) * Real.sqrt (e1 * s2)) := by ring
      _ = _ := by rw [h1, h2, habs_d1, habs_d2, habs_m1, hprod1]
  have hexp_sq2 : (Real.sqrt (s1 * s2) * (|d1 * d2| - |a12 * a21|) + Real.sqrt (e1 * e2)) ^ 2 =
      s1 * s2 * (d1 * d2) ^ 2 - 2 * s1 * s2 * |d1 * d2 * (a12 * a21)| + s1 * s2 * (a12 * a21) ^ 2 +
      2 * (|d1 * d2| - |a12 * a21|) * (Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2)) + e1 * e2 := by
    calc (Real.sqrt (s1 * s2) * (|d1 * d2| - |a12 * a21|) + Real.sqrt (e1 * e2)) ^ 2
        = Real.sqrt (s1 * s2) ^ 2 * (|d1 * d2| ^ 2 - 2 * (|d1 * d2| * |a12 * a21|) + |a12 * a21| ^ 2) +
          2 * (|d1 * d2| - |a12 * a21|) * (Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2)) +
          Real.sqrt (e1 * e2) ^ 2 := by ring
      _ = _ := by rw [h3, h4, habs_dd, habs_aa, habs_m3]; ring
  rw [hexp_strong, hexp_sq1, hexp_sq2]
  ring

theorem solution_two_node_phi_g_closed_form_phase_transition :
    StatementTwoNodePhiGClosedFormPhaseTransition := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e1 e2 e12 s1 s2 s12 a11 a12 a21 a22 a'1 a'2
    dsimp only
    have hdecomp :
        (disconnectedErrCov (mat2 e1 e12 e12 e2) (mat2 s1 s12 s12 s2)
          (mat2 a11 a12 a21 a22) (mat2 a'1 0 0 a'2)).det =
        (mat2 e1 e12 e12 e2).det +
          (adjSym2 e1 e2 e12 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2) *
            mat2 s1 s12 s12 s2 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2).transpose).trace +
          (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2).det ^ 2 * (mat2 s1 s12 s12 s2).det := by
      simp only [disconnectedErrCov, mat2, adjSym2, Matrix.det_fin_two, Matrix.trace_fin_two,
        Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨hdecomp, ?_⟩
    intro he1 hdetE hs1 hdetS
    set d11 := a11 - a'1
    set d22 := a22 - a'2
    have htr_nonneg : 0 ≤ (adjSym2 e1 e2 e12 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2) *
        mat2 s1 s12 s12 s2 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2).transpose).trace := by
      have hsos :
          e1 * s1 * (adjSym2 e1 e2 e12 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2) *
            mat2 s1 s12 s12 s2 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2).transpose).trace =
          (mat2 e1 e12 e12 e2).det * ((s1 * d11 + s12 * a12) ^ 2 + (mat2 s1 s12 s12 s2).det * a12 ^ 2) +
          ((s1 * (e1 * a21 - e12 * d11) + s12 * (e1 * d22 - e12 * a12)) ^ 2 +
            (mat2 s1 s12 s12 s2).det * (e1 * d22 - e12 * a12) ^ 2) := by
        simp only [d11, d22, mat2, adjSym2, Matrix.det_fin_two, Matrix.trace_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hpos_rhs : 0 ≤ e1 * s1 * (adjSym2 e1 e2 e12 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2) *
          mat2 s1 s12 s12 s2 * (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2).transpose).trace := by
        rw [hsos]; positivity
      exact nonneg_of_mul_nonneg_right hpos_rhs (mul_pos he1 hs1)
    have hdet_ge : (mat2 e1 e12 e12 e2).det ≤
        (disconnectedErrCov (mat2 e1 e12 e12 e2) (mat2 s1 s12 s12 s2)
          (mat2 a11 a12 a21 a22) (mat2 a'1 0 0 a'2)).det := by
      rw [hdecomp]
      have hsq : 0 ≤ (mat2 a11 a12 a21 a22 - mat2 a'1 0 0 a'2).det ^ 2 * (mat2 s1 s12 s12 s2).det :=
        mul_nonneg (sq_nonneg _) (le_of_lt hdetS)
      linarith
    refine ⟨hdet_ge, ?_⟩
    have hrat : 1 ≤ (disconnectedErrCov (mat2 e1 e12 e12 e2) (mat2 s1 s12 s12 s2)
        (mat2 a11 a12 a21 a22) (mat2 a'1 0 0 a'2)).det / (mat2 e1 e12 e12 e2).det :=
      (one_le_div hdetE).mpr hdet_ge
    have hlog : 0 ≤ Real.log ((disconnectedErrCov (mat2 e1 e12 e12 e2) (mat2 s1 s12 s12 s2)
        (mat2 a11 a12 a21 a22) (mat2 a'1 0 0 a'2)).det / (mat2 e1 e12 e12 e2).det) :=
      Real.log_nonneg hrat
    linarith
  · intro e1 e2 s1 s2 a12 a21 he1 he2 hs1 hs2 hweak
    refine ⟨?_, ?_, ?_⟩
    · intro d1 d2
      have hgap := twoNode_weak_gap_identity (d1 := d1) (d2 := d2) (a12 := a12) (a21 := a21)
        he1 he2 hs1 hs2
      have h1 : 0 ≤ (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 2 * Real.sqrt (s1 * s2) * |d1 * d2| *
          (Real.sqrt (e1 * e2) - |a12 * a21| * Real.sqrt (s1 * s2)) := by
        have hsub : 0 ≤ Real.sqrt (e1 * e2) - |a12 * a21| * Real.sqrt (s1 * s2) := by linarith
        positivity
      have h3 : 0 ≤ 2 * s1 * s2 * (|d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21)) := by
        have hle : d1 * d2 * (a12 * a21) ≤ |d1 * d2 * (a12 * a21)| := le_abs_self _
        have hsub : 0 ≤ |d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21) := by linarith
        positivity
      have h4 : 0 ≤ s1 * s2 * (d1 * d2) ^ 2 := by positivity
      linarith
    · rw [twoNodeDiagDet_eq]; unfold twoNodeWeakOptDet; ring
    · unfold twoNodeWeakOptDet
      congr 2
      field_simp [ne_of_gt he1, ne_of_gt he2]
  · intro e1 e2 s1 s2 a12 he1 he2 hs1 hs2
    refine ⟨?_, ?_, ?_⟩
    · intro d1 d2
      rw [twoNodeDiagDet_eq]
      have h1 : 0 ≤ e2 * s1 * d1 ^ 2 := by positivity
      have h2 : 0 ≤ e1 * s2 * d2 ^ 2 := by positivity
      have h3 : 0 ≤ s1 * s2 * (d1 * d2 - a12 * 0) ^ 2 := by positivity
      nlinarith
    · rw [twoNodeDiagDet_eq]
      congr 2
      field_simp [ne_of_gt he1, ne_of_gt he2]
      ring
    · rw [twoNodeDiagDet_eq]
      have hne : e1 * e2 ≠ 0 := ne_of_gt (mul_pos he1 he2)
      have hrew : (e1 * e2 + e2 * s1 * 0 ^ 2 + e1 * s2 * 0 ^ 2 + e2 * s2 * 0 ^ 2 +
          e1 * s1 * 0 ^ 2 + s1 * s2 * (0 * 0 - 0 * 0) ^ 2) / (e1 * e2) = 1 := by
        ring_nf; field_simp [hne]
      rw [hrew, Real.log_one, mul_zero]
  · intro e1 e2 s1 s2 a12 a21 he1 he2 hs1 hs2 hstrong
    have hgap_weak_strong :
        twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 - twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 =
          (|a12 * a21| * Real.sqrt (s1 * s2) - Real.sqrt (e1 * e2)) ^ 2 := by
      unfold twoNodeWeakOptDet twoNodeStrongOptDet
      have h3 : Real.sqrt (s1 * s2) ^ 2 = s1 * s2 := Real.sq_sqrt (by positivity)
      have h4 : Real.sqrt (e1 * e2) ^ 2 = e1 * e2 := Real.sq_sqrt (by positivity)
      have h5 : Real.sqrt (e2 * s2) ^ 2 = e2 * s2 := Real.sq_sqrt (by positivity)
      have h6 : Real.sqrt (e1 * s1) ^ 2 = e1 * s1 := Real.sq_sqrt (by positivity)
      have hprod2 : Real.sqrt (e2 * s2) * Real.sqrt (e1 * s1) =
          Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have habs_a12 : |a12| ^ 2 = a12 ^ 2 := sq_abs a12
      have habs_a21 : |a21| ^ 2 = a21 ^ 2 := sq_abs a21
      have habs_aa : |a12 * a21| ^ 2 = (a12 * a21) ^ 2 := sq_abs (a12 * a21)
      have habs_m2 : |a12| * |a21| = |a12 * a21| := (abs_mul a12 a21).symm
      calc (e1 + s2 * a12 ^ 2) * (e2 + s1 * a21 ^ 2) -
            (|a12| * Real.sqrt (e2 * s2) + |a21| * Real.sqrt (e1 * s1)) ^ 2
          = (e1 + s2 * a12 ^ 2) * (e2 + s1 * a21 ^ 2) -
            (|a12| ^ 2 * Real.sqrt (e2 * s2) ^ 2 + |a21| ^ 2 * Real.sqrt (e1 * s1) ^ 2 +
              2 * (|a12| * |a21|) * (Real.sqrt (e2 * s2) * Real.sqrt (e1 * s1))) := by ring
        _ = (e1 + s2 * a12 ^ 2) * (e2 + s1 * a21 ^ 2) -
            (a12 ^ 2 * (e2 * s2) + a21 ^ 2 * (e1 * s1) +
              2 * |a12 * a21| * (Real.sqrt (s1 * s2) * Real.sqrt (e1 * e2))) := by
              rw [habs_a12, habs_a21, h5, h6, habs_m2, hprod2]
        _ = (|a12 * a21| ^ 2) * (Real.sqrt (s1 * s2) ^ 2) -
            2 * (|a12 * a21| * Real.sqrt (s1 * s2)) * Real.sqrt (e1 * e2) +
            Real.sqrt (e1 * e2) ^ 2 := by rw [habs_aa, h3, h4]; ring
        _ = _ := by ring
    refine ⟨?_, hgap_weak_strong, ?_, ?_, ?_⟩
    · intro d1 d2
      have hgap := twoNode_strong_gap_identity (d1 := d1) (d2 := d2) (a12 := a12) (a21 := a21)
        he1 he2 hs1 hs2
      have h1 : 0 ≤ (Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2|) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 2 * s1 * s2 * (|d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21)) := by
        have hle : d1 * d2 * (a12 * a21) ≤ |d1 * d2 * (a12 * a21)| := le_abs_self _
        have hsub : 0 ≤ |d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21) := by linarith
        positivity
      have h3 : 0 ≤ (Real.sqrt (s1 * s2) * (|d1 * d2| - |a12 * a21|) + Real.sqrt (e1 * e2)) ^ 2 :=
        sq_nonneg _
      linarith
    · have hpos_sq : 0 < (|a12 * a21| * Real.sqrt (s1 * s2) - Real.sqrt (e1 * e2)) ^ 2 :=
        sq_pos_of_pos (by linarith)
      linarith
    · set u := |a12 * a21| - Real.sqrt (e1 * e2) / Real.sqrt (s1 * s2)
      have hs12_pos : 0 < Real.sqrt (s1 * s2) := Real.sqrt_pos.mpr (mul_pos hs1 hs2)
      have hu_pos : 0 < u := by
        dsimp only [u]
        rw [sub_pos, div_lt_iff₀ hs12_pos]
        exact hstrong
      set r1 := Real.sqrt (e1 * s2)
      set r2 := Real.sqrt (e2 * s1)
      have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (mul_pos he1 hs2)
      have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (mul_pos he2 hs1)
      set d1 := Real.sqrt (u * r1 / r2)
      set sgn : ℝ := if 0 ≤ a12 * a21 then 1 else -1
      set d2 := sgn * Real.sqrt (u * r2 / r1)
      have hd1_pos : 0 < d1 := Real.sqrt_pos.mpr (by positivity)
      have hsgn_abs : |sgn| = 1 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      have hd2_abs : |d2| = Real.sqrt (u * r2 / r1) := by
        dsimp only [d2]
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hd2_ne : d2 ≠ 0 := by
        intro h0
        have : |d2| = 0 := by rw [h0, abs_zero]
        rw [hd2_abs] at this
        exact ne_of_gt (Real.sqrt_pos.mpr (by positivity)) this
      have hbal : r2 * |d1| = r1 * |d2| := by
        rw [abs_of_pos hd1_pos, hd2_abs]
        have h1 : r2 * Real.sqrt (u * r1 / r2) = Real.sqrt (r2 ^ 2 * (u * r1 / r2)) := by
          rw [Real.sqrt_mul (sq_nonneg r2), Real.sqrt_sq (le_of_lt hr2_pos)]
        have h2 : r1 * Real.sqrt (u * r2 / r1) = Real.sqrt (r1 ^ 2 * (u * r2 / r1)) := by
          rw [Real.sqrt_mul (sq_nonneg r1), Real.sqrt_sq (le_of_lt hr1_pos)]
        rw [h1, h2]
        congr 1
        field_simp [ne_of_gt hr1_pos, ne_of_gt hr2_pos]
      have hprod_abs : |d1 * d2| = u := by
        rw [abs_mul, abs_of_pos hd1_pos, hd2_abs]
        rw [← Real.sqrt_mul (by positivity)]
        have heq : u * r1 / r2 * (u * r2 / r1) = u ^ 2 := by
          field_simp [ne_of_gt hr1_pos, ne_of_gt hr2_pos]
        rw [heq, Real.sqrt_sq (le_of_lt hu_pos)]
      have hsame_sign : 0 ≤ d1 * d2 * (a12 * a21) := by
        dsimp only [d2, sgn]
        split_ifs with hge
        · have : 0 < d1 * (1 * Real.sqrt (u * r2 / r1)) := by positivity
          exact mul_nonneg (le_of_lt this) hge
        · push Not at hge
          have hneg : d1 * (-1 * Real.sqrt (u * r2 / r1)) < 0 := by
            have : 0 < d1 * Real.sqrt (u * r2 / r1) := by positivity
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) (le_of_lt hge)
      have hzero_at : twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2 =
          twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 := by
        have hgap := twoNode_strong_gap_identity (d1 := d1) (d2 := d2) (a12 := a12) (a21 := a21)
          he1 he2 hs1 hs2
        have ht1 : Real.sqrt (e2 * s1) * |d1| - Real.sqrt (e1 * s2) * |d2| = 0 := by
          change r2 * |d1| - r1 * |d2| = 0; linarith
        have ht2 : |d1 * d2 * (a12 * a21)| - d1 * d2 * (a12 * a21) = 0 := by
          rw [abs_of_nonneg hsame_sign, sub_self]
        have ht3 : Real.sqrt (s1 * s2) * (|d1 * d2| - |a12 * a21|) + Real.sqrt (e1 * e2) = 0 := by
          rw [hprod_abs]; dsimp only [u]
          field_simp [ne_of_gt hs12_pos]; ring
        rw [ht1, ht2, ht3] at hgap
        linarith
      have hzero_neg : twoNodeDiagDet e1 e2 s1 s2 a12 a21 (-d1) (-d2) =
          twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 := by
        have hsym_det : twoNodeDiagDet e1 e2 s1 s2 a12 a21 (-d1) (-d2) =
            twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2 := by
          rw [twoNodeDiagDet_eq, twoNodeDiagDet_eq]; ring
        rw [hsym_det, hzero_at]
      exact ⟨d1, d2, ne_of_gt hd1_pos, hd2_ne, hzero_at, hzero_neg⟩
    · unfold twoNodeStrongOptDet
      set X := |a12| * Real.sqrt (s2 / e1) + |a21| * Real.sqrt (s1 / e2)
      have hX_pos : 0 < X := by
        have hprod_ne : a12 * a21 ≠ 0 := by
          intro h0
          rw [h0, abs_zero, zero_mul] at hstrong
          exact not_lt.mpr (Real.sqrt_nonneg _) hstrong
        have ha12_pos : 0 < |a12| := abs_pos.mpr (left_ne_zero_of_mul hprod_ne)
        have h1 : 0 < |a12| * Real.sqrt (s2 / e1) :=
          mul_pos ha12_pos (Real.sqrt_pos.mpr (div_pos hs2 he1))
        have h2 : 0 ≤ |a21| * Real.sqrt (s1 / e2) := by positivity
        linarith
      have hrat : (|a12| * Real.sqrt (e2 * s2) + |a21| * Real.sqrt (e1 * s1)) ^ 2 / (e1 * e2) =
          X ^ 2 := by
        dsimp only [X]
        have hsq1 : Real.sqrt (e2 * s2) / Real.sqrt (e1 * e2) = Real.sqrt (s2 / e1) := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1; field_simp [ne_of_gt he1, ne_of_gt he2]
        have hsq2 : Real.sqrt (e1 * s1) / Real.sqrt (e1 * e2) = Real.sqrt (s1 / e2) := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1; field_simp [ne_of_gt he1, ne_of_gt he2]
        have he12_sq : Real.sqrt (e1 * e2) ^ 2 = e1 * e2 := Real.sq_sqrt (by positivity)
        rw [← he12_sq, ← div_pow]
        congr 1
        rw [add_div, mul_div_assoc, mul_div_assoc, hsq1, hsq2]
      rw [hrat, Real.log_pow]
      push_cast
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold twoNodeWeakOptDet; norm_num
    · unfold twoNodeStrongOptDet; norm_num
    · rw [twoNodeDiagDet_eq]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      rw [h3, h3m]; norm_num
    · unfold twoNodeStrongOptDet twoNodeWeakOptDet
      have hlt : (16 : ℝ) < 25 := by norm_num
      have hlog := Real.log_lt_log (by norm_num) hlt
      norm_num at hlog ⊢
      linarith

/-! ## Theorem 3: Differential-entropy normalization `K` pathologies & combinatorics -/

private lemma two_pi_e_pos : 0 < 2 * Real.pi * Real.exp 1 := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  positivity

private lemma two_pi_e_gt_one : 1 < 2 * Real.pi * Real.exp 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

private lemma two_pi_e_lt_25 : 2 * Real.pi * Real.exp 1 < 25 := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  nlinarith

theorem solution_differential_entropy_normalization_and_combinatorics :
    StatementDifferentialEntropyNormalizationAndCombinatorics := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d c detE detE' detCov hc hE hE' hC
    have hc_pow : 0 < c ^ (2 * d) := pow_pos hc (2 * d)
    have hphi_nats : phiGNats (c ^ (2 * d) * detE') (c ^ (2 * d) * detE) = phiGNats detE' detE := by
      unfold phiGNats
      rw [mul_div_mul_left _ _ (ne_of_gt hc_pow)]
    refine ⟨hphi_nats, ?_, ?_, ?_⟩
    · unfold phiGBits; rw [hphi_nats]
    · unfold gaussDiffEntropy
      have hbase_pos : 0 < (2 * Real.pi * Real.exp 1) ^ d * detCov :=
        mul_pos (pow_pos two_pi_e_pos d) hC
      have hrew : (2 * Real.pi * Real.exp 1) ^ d * (c ^ (2 * d) * detCov) =
          c ^ (2 * d) * ((2 * Real.pi * Real.exp 1) ^ d * detCov) := by ring
      rw [hrew, Real.log_mul (ne_of_gt hc_pow) (ne_of_gt hbase_pos), Real.log_pow]
      push_cast; ring
    · intro hlt
      have hrat : 1 < detE' / detE := (one_lt_div hE).mpr hlt
      have hpos_nats : 0 < phiGNats detE' detE := by
        unfold phiGNats
        have := Real.log_pos hrat
        linarith
      refine ⟨hpos_nats, ?_⟩
      unfold phiGBits
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_lt1 : Real.log 2 < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      exact (lt_div_iff₀ hlog2_pos).mpr (by nlinarith)
  · intro d detCov hC
    have hpow_pos : 0 < (2 * Real.pi * Real.exp 1) ^ d := pow_pos two_pi_e_pos d
    have harg_pos : 0 < (2 * Real.pi * Real.exp 1) ^ d * detCov := mul_pos hpow_pos hC
    unfold gaussDiffEntropy
    constructor
    · constructor
      · intro h0
        have hlog0 : Real.log ((2 * Real.pi * Real.exp 1) ^ d * detCov) = 0 := by linarith
        have h1 : (2 * Real.pi * Real.exp 1) ^ d * detCov = 1 := by
          have := congrArg Real.exp hlog0
          rwa [Real.exp_log harg_pos, Real.exp_zero] at this
        rw [inv_pow]
        exact eq_inv_of_mul_eq_one_right h1
      · intro heq
        rw [heq, inv_pow, mul_inv_cancel₀ (ne_of_gt hpow_pos), Real.log_one, mul_zero]
    · constructor
      · intro hneg
        have hlogneg : Real.log ((2 * Real.pi * Real.exp 1) ^ d * detCov) < 0 := by linarith
        have hlt1 : (2 * Real.pi * Real.exp 1) ^ d * detCov < 1 := by
          have := Real.exp_lt_exp.mpr hlogneg
          rwa [Real.exp_log harg_pos, Real.exp_zero] at this
        rw [inv_pow, ← one_div]
        exact (lt_div_iff₀' hpow_pos).mpr hlt1
      · intro hlt
        rw [inv_pow, ← one_div] at hlt
        have hlt1 : (2 * Real.pi * Real.exp 1) ^ d * detCov < 1 := (lt_div_iff₀' hpow_pos).mp hlt
        have hlogneg : Real.log ((2 * Real.pi * Real.exp 1) ^ d * detCov) < 0 :=
          Real.log_neg harg_pos hlt1
        linarith
  · refine ⟨?_, ?_⟩
    · unfold gaussDiffEntropy
      have harg_pos : 0 < (2 * Real.pi * Real.exp 1) ^ 1 * (1 / 25 : ℝ) := by
        have := two_pi_e_pos; positivity
      have harg_lt : (2 * Real.pi * Real.exp 1) ^ 1 * (1 / 25 : ℝ) < 1 := by
        rw [pow_one]; linarith [two_pi_e_lt_25]
      have hlogneg : Real.log ((2 * Real.pi * Real.exp 1) ^ 1 * (1 / 25 : ℝ)) < 0 :=
        Real.log_neg harg_pos harg_lt
      linarith
    · intro phi1 phi2 H1 H2 hphi1 hlt hKneg
      set K := normFactorK H1 H2
      have h1 : phi1 / K < 0 := div_neg_of_pos_of_neg hphi1 hKneg
      have h2 : phi2 / K < phi1 / K := by
        have hnegK : 0 < -K := by linarith
        have hlt_pos : phi1 / (-K) < phi2 / (-K) := div_lt_div_of_pos_right hlt hnegK
        have h1eq : phi1 / K = -(phi1 / (-K)) := by rw [div_neg, neg_neg]
        have h2eq : phi2 / K = -(phi2 / (-K)) := by rw [div_neg, neg_neg]
        linarith
      exact ⟨h2, h1⟩
  · dsimp only
    set B := 2 * Real.pi * Real.exp 1
    have hB_pos : 0 < B := two_pi_e_pos
    have hB_gt1 : 1 < B := two_pi_e_gt_one
    set alpha := (1 / 2 : ℝ) * Real.log B
    have halpha_pos : 0 < alpha := by
      dsimp only [alpha]; linarith [Real.log_pos hB_gt1]
    have h1_c1 : gaussDiffEntropy 1 1 = alpha := by
      unfold gaussDiffEntropy; simp only [pow_one, mul_one]; rfl
    have h2_c1 : gaussDiffEntropy 2 B⁻¹ = alpha := by
      unfold gaussDiffEntropy
      have hrew : B ^ 2 * B⁻¹ = B := by field_simp [ne_of_gt hB_pos]
      change (1 / 2 : ℝ) * Real.log (B ^ 2 * B⁻¹) = alpha
      rw [hrew]
    have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB_pos)
    have hpow4 : Real.sqrt B ^ 4 = B ^ 2 := by
      calc Real.sqrt B ^ 4 = (Real.sqrt B ^ 2) ^ 2 := by ring
        _ = B ^ 2 := by rw [hsq]
    have h1_c2 : gaussDiffEntropy 1 (Real.sqrt B ^ 2 * 1) = 2 * alpha := by
      unfold gaussDiffEntropy
      change (1 / 2 : ℝ) * Real.log (B ^ 1 * (Real.sqrt B ^ 2 * 1)) = 2 * alpha
      rw [hsq, pow_one, mul_one, ← sq, Real.log_pow]
      dsimp only [alpha]; push_cast; ring
    have h2_c2 : gaussDiffEntropy 2 (Real.sqrt B ^ 4 * B⁻¹) = 3 * alpha := by
      unfold gaussDiffEntropy
      change (1 / 2 : ℝ) * Real.log (B ^ 2 * (Real.sqrt B ^ 4 * B⁻¹)) = 3 * alpha
      rw [hpow4]
      have hrew : B ^ 2 * (B ^ 2 * B⁻¹) = B ^ 3 := by field_simp [ne_of_gt hB_pos]
      rw [hrew, Real.log_pow]
      dsimp only [alpha]; push_cast; ring
    rw [h1_c1, h2_c1, h1_c2, h2_c2]
    refine ⟨halpha_pos, halpha_pos, ?_, by linarith, by linarith, ?_⟩
    · exact div_lt_div_of_pos_right (by norm_num) halpha_pos
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, by norm_num⟩
    · unfold bipartitionCount; norm_num
    · unfold bipartitionCount; norm_num
    · intro n hn
      unfold bipartitionCount
      have hpow : 2 ^ 12 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-! ## Theorem 4: Global efficiency, Q-Ncut bridge, Shi-Malik Rayleigh quotient, & spectral errata -/

private lemma card_fin_off_diag (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hinner : ∀ i : Fin n, (∑ j : Fin n, if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 := fun i => by
    have hrew : (∑ j : Fin n, if i = j then (0 : ℝ) else 1) =
        (∑ j : Fin n, (1 : ℝ)) - (∑ j : Fin n, if i = j then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hrew]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma totalWeight_eq_partVol_add {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool) :
    totalWeight W = partVol W S true + partVol W S false := by
  unfold totalWeight partVol
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by cases S i <;> simp

private lemma bipartCut_symm {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool)
    (hsym : ∀ i j, W i j = W j i) :
    (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = true then W i j else 0) = bipartCut W S := by
  unfold bipartCut
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym j i]
  by_cases h1 : S i = true <;> by_cases h2 : S j = false <;> simp [h1, h2]

private lemma intra_true_eq_vol_sub_cut {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = true then W i j else 0) =
      partVol W S true - bipartCut W S := by
  unfold partVol nodeDegree bipartCut
  have hadd : (∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = true then W i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = false then W i j else 0) =
      ∑ i : Fin n, if S i = true then ∑ j : Fin n, W i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    cases hSi : S i
    · simp
    · simp only [↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun j _ => by cases S j <;> simp
  linarith

private lemma intra_false_eq_vol_sub_cut {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool)
    (hsym : ∀ i j, W i j = W j i) :
    (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = false then W i j else 0) =
      partVol W S false - bipartCut W S := by
  rw [← bipartCut_symm W S hsym]
  unfold partVol nodeDegree
  have hadd : (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = false then W i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = true then W i j else 0) =
      ∑ i : Fin n, if S i = false then ∑ j : Fin n, W i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    cases hSi : S i
    · simp only [↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun j _ => by cases S j <;> simp
    · simp
  linarith

private lemma laplacian_quad_eq {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, W i j = W j i) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i * laplacianMulVec W x i) = laplacianQuad W x := by
  unfold laplacianMulVec nodeDegree laplacianQuad
  have h1 : (∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, W i j * x j ^ 2) -
      2 * (∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j)) := by
    have hsplit : ∀ i j : Fin n,
        W i j * (x i - x j) ^ 2 =
          (W i j * x i ^ 2 + W i j * x j ^ 2) - 2 * (W i j * (x i * x j)) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, W i j * x j ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
  rw [h1, hswap]
  have hlhs : (∑ i : Fin n, x i * ((∑ j : Fin n, W i j) * x i - ∑ j : Fin n, W i j * x j)) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) -
      (∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs]; ring

theorem solution_network_efficiency_modularity_ncut_and_spectral_audit :
    StatementNetworkEfficiencyModularityNcutAndSpectralAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n invDist hn hbd
    unfold globalEfficiency
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else invDist i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs with h
        · exact le_refl 0
        · exact (hbd i j h).1
    have hsum_le : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else invDist i j) ≤
        (n : ℝ) * ((n : ℝ) - 1) := by
      rw [← card_fin_off_diag n]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · exact le_refl 0
      · exact (hbd i j h).2
    refine ⟨by positivity, ?_⟩
    rw [one_div_mul_eq_div, div_le_one hden_pos]
    exact hsum_le
  · intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    unfold globalEfficiency
    refine ⟨?_, ?_⟩
    · rw [card_fin_off_diag n]; field_simp [hn0, hn1]
    · simp
  · intro a b ha hb
    dsimp only
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hden_pos : 0 < ((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) := by
      push_cast; nlinarith
    have hcount_lt : ∀ i : Fin (a + b), i.val < a →
        (∑ j : Fin (a + b),
          if i = j then (0 : ℝ)
          else if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) = (a : ℝ) - 1 := by
      intro i hi
      have hfilt : (∑ j : Fin (a + b),
          if i = j then (0 : ℝ)
          else if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) =
          (∑ j : Fin (a + b), if j.val < a then (1 : ℝ) else 0) - 1 := by
        have h1 : (1 : ℝ) = ∑ j : Fin (a + b), if i = j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hi]
        · have hnot : ¬ a ≤ i.val := by omega
          simp [hij, hi, hnot]
      rw [hfilt]
      have hcard : (Finset.univ.filter (fun j : Fin (a + b) => j.val < a)).card = a := by
        have hbij : (Finset.univ.filter (fun j : Fin (a + b) => j.val < a)).card =
            (Finset.univ : Finset (Fin a)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 _ j2 _ heq
            have hv : j1.val = j2.val := by simpa using congrArg Fin.val heq
            exact Fin.ext hv
          · intro k _
            exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hcount_ge : ∀ i : Fin (a + b), a ≤ i.val →
        (∑ j : Fin (a + b),
          if i = j then (0 : ℝ)
          else if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) = (b : ℝ) - 1 := by
      intro i hi
      have hfilt : (∑ j : Fin (a + b),
          if i = j then (0 : ℝ)
          else if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) =
          (∑ j : Fin (a + b), if a ≤ j.val then (1 : ℝ) else 0) - 1 := by
        have h1 : (1 : ℝ) = ∑ j : Fin (a + b), if i = j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hi]
        · have hnot : ¬ i.val < a := by omega
          simp [hij, hi, hnot]
      rw [hfilt]
      have hcard : (Finset.univ.filter (fun j : Fin (a + b) => a ≤ j.val)).card = b := by
        have hbij : (Finset.univ.filter (fun j : Fin (a + b) => a ≤ j.val)).card =
            (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_bij
            (fun j hj => ⟨j.val - a, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩)
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 hj1 j2 hj2 heq
            have h1 := (Finset.mem_filter.mp hj1).2
            have h2 := (Finset.mem_filter.mp hj2).2
            have hv : j1.val - a = j2.val - a := by simpa using congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨a + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            ext; simp
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have htotal : (∑ i : Fin (a + b), ∑ j : Fin (a + b),
        if i = j then (0 : ℝ)
        else if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) =
        (a : ℝ) * ((a : ℝ) - 1) + (b : ℝ) * ((b : ℝ) - 1) := by
      have hsplit : (∑ i : Fin (a + b), ∑ j : Fin (a + b),
          if i = j then (0 : ℝ)
          else if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) =
          (∑ i : Fin (a + b), if i.val < a then (a : ℝ) - 1 else 0) +
          (∑ i : Fin (a + b), if a ≤ i.val then (b : ℝ) - 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < a
        · have hnot : ¬ a ≤ i.val := by omega
          rw [if_pos hi, if_neg hnot, add_zero]
          exact hcount_lt i hi
        · have hge : a ≤ i.val := by omega
          rw [if_neg hi, if_pos hge, zero_add]
          exact hcount_ge i hge
      rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
      have hc1 : (Finset.univ.filter (fun j : Fin (a + b) => j.val < a)).card = a := by
        have hbij : (Finset.univ.filter (fun j : Fin (a + b) => j.val < a)).card =
            (Finset.univ : Finset (Fin a)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 _ j2 _ heq
            have hv : j1.val = j2.val := by simpa using congrArg Fin.val heq
            exact Fin.ext hv
          · intro k _
            exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hc2 : (Finset.univ.filter (fun j : Fin (a + b) => a ≤ j.val)).card = b := by
        have hbij : (Finset.univ.filter (fun j : Fin (a + b) => a ≤ j.val)).card =
            (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_bij
            (fun j hj => ⟨j.val - a, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩)
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 hj1 j2 hj2 heq
            have h1 := (Finset.mem_filter.mp hj1).2
            have h2 := (Finset.mem_filter.mp hj2).2
            have hv : j1.val - a = j2.val - a := by simpa using congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨a + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            ext; simp
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hc1, hc2]
    have heq_E : globalEfficiency (a + b)
        (fun i j => if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0) =
        ((a : ℝ) * ((a : ℝ) - 1) + (b : ℝ) * ((b : ℝ) - 1)) /
          (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1)) := by
      unfold globalEfficiency
      rw [htotal, one_div_mul_eq_div]
    refine ⟨heq_E, ?_⟩
    rw [heq_E, div_lt_one hden_pos]
    push_cast
    nlinarith
  · intro n d1 d2 hn hle ⟨i0, j0, hne, hlt⟩
    unfold globalEfficiency
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hinner_le : ∀ i : Fin n,
        (∑ j : Fin n, if i = j then (0 : ℝ) else d1 i j) ≤
        (∑ j : Fin n, if i = j then (0 : ℝ) else d2 i j) := fun i =>
      Finset.sum_le_sum fun j _ => by
        split_ifs with h
        · exact le_refl 0
        · exact hle i j h
    have hinner_lt :
        (∑ j : Fin n, if i0 = j then (0 : ℝ) else d1 i0 j) <
        (∑ j : Fin n, if i0 = j then (0 : ℝ) else d2 i0 j) :=
      Finset.sum_lt_sum
        (fun j _ => by
          split_ifs with h
          · exact le_refl 0
          · exact hle i0 j h)
        ⟨j0, Finset.mem_univ j0, by simp [hne, hlt]⟩
    have hsum_lt := Finset.sum_lt_sum (fun i _ => hinner_le i) ⟨i0, Finset.mem_univ i0, hinner_lt⟩
    exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hden_pos)
  · intro n W S hsym hnonneg hvolT hvolF
    have htw : totalWeight W = partVol W S true + partVol W S false :=
      totalWeight_eq_partVol_add W S
    have htw_pos : 0 < totalWeight W := by linarith
    have hcut_nonneg : 0 ≤ bipartCut W S :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact hnonneg i j
        · exact le_refl 0
    have hcut_le_T : bipartCut W S ≤ partVol W S true := by
      have h := intra_true_eq_vol_sub_cut W S
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = true then W i j else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact hnonneg i j
          · exact le_refl 0
      linarith
    have hcut_le_F : bipartCut W S ≤ partVol W S false := by
      have h := intra_false_eq_vol_sub_cut W S hsym
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = false then W i j else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact hnonneg i j
          · exact le_refl 0
      linarith
    have hsame_W : (∑ i : Fin n, ∑ j : Fin n, if S i = S j then W i j else 0) =
        totalWeight W - 2 * bipartCut W S := by
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, if S i = S j then W i j else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = true then W i j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = false then W i j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases S i <;> cases S j <;> simp
      rw [hsplit, intra_true_eq_vol_sub_cut W S, intra_false_eq_vol_sub_cut W S hsym, htw]
      ring
    have hsame_deg : (∑ i : Fin n, ∑ j : Fin n, if S i = S j then nodeDegree W i * nodeDegree W j else 0) =
        partVol W S true ^ 2 + partVol W S false ^ 2 := by
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, if S i = S j then nodeDegree W i * nodeDegree W j else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = true then nodeDegree W i * nodeDegree W j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = false then nodeDegree W i * nodeDegree W j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases S i <;> cases S j <;> simp
      have hsq : ∀ b : Bool,
          (∑ i : Fin n, ∑ j : Fin n, if S i = b ∧ S j = b then nodeDegree W i * nodeDegree W j else 0) =
          partVol W S b ^ 2 := fun b => by
        unfold partVol
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          by_cases hi : S i = b <;> by_cases hj : S j = b <;> simp [hi, hj]
      rw [hsplit, hsq true, hsq false]
    have hbridge : modularityBipart W S =
        (2 * partVol W S true * partVol W S false / (totalWeight W) ^ 2) * (1 - ncutBipart W S) := by
      unfold modularityBipart ncutBipart
      have hsum_split : (∑ i : Fin n, ∑ j : Fin n,
          if S i = S j then W i j - nodeDegree W i * nodeDegree W j / totalWeight W else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if S i = S j then W i j else 0) -
          (∑ i : Fin n, ∑ j : Fin n, if S i = S j then nodeDegree W i * nodeDegree W j else 0) /
            totalWeight W := by
        rw [Finset.sum_div]
        have h2 : (∑ i : Fin n, (∑ j : Fin n, if S i = S j then nodeDegree W i * nodeDegree W j else 0) /
            totalWeight W) =
            ∑ i : Fin n, ∑ j : Fin n,
              (if S i = S j then nodeDegree W i * nodeDegree W j else 0) / totalWeight W :=
          Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
        rw [h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hsum_split, hsame_W, hsame_deg, htw]
      field_simp [ne_of_gt hvolT, ne_of_gt hvolF, ne_of_gt (show 0 < partVol W S true + partVol W S false by linarith)]
      ring
    have hncut_ge : 0 ≤ ncutBipart W S := by unfold ncutBipart; positivity
    have hncut_le : ncutBipart W S ≤ 2 := by
      unfold ncutBipart
      have h1 : bipartCut W S / partVol W S true ≤ 1 := (div_le_one hvolT).mpr hcut_le_T
      have h2 : bipartCut W S / partVol W S false ≤ 1 := (div_le_one hvolF).mpr hcut_le_F
      linarith
    have hcoef_pos : 0 < 2 * partVol W S true * partVol W S false / (totalWeight W) ^ 2 := by
      positivity
    have hcoef_le : 2 * partVol W S true * partVol W S false / (totalWeight W) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos htw_pos 2) (by norm_num), htw]
      nlinarith [sq_nonneg (partVol W S true - partVol W S false)]
    refine ⟨hbridge, hncut_ge, hncut_le, ?_, ?_, ?_, ?_⟩
    · rw [hbridge]
      constructor
      · intro hpos
        have := pos_of_mul_pos_right hpos (le_of_lt hcoef_pos); linarith
      · intro hlt; exact mul_pos hcoef_pos (by linarith)
    · rw [hbridge]
      have h1 : -1 ≤ 1 - ncutBipart W S := by linarith
      have h2 : -(2 * partVol W S true * partVol W S false / (totalWeight W) ^ 2) ≤
          (2 * partVol W S true * partVol W S false / (totalWeight W) ^ 2) * (1 - ncutBipart W S) := by
        nlinarith
      linarith
    · rw [hbridge]
      have h1 : 1 - ncutBipart W S ≤ 1 := by linarith
      nlinarith
    · intro hbal
      rw [hbridge, htw, hbal]
      field_simp [ne_of_gt hvolF]
      ring
  · intro n W S hsym hnonneg hvolT hvolF
    have htw : totalWeight W = partVol W S true + partVol W S false :=
      totalWeight_eq_partVol_add W S
    refine ⟨fun x => ⟨laplacian_quad_eq W hsym x, ?_⟩, ?_⟩
    · unfold laplacianQuad
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hnonneg i j) (sq_nonneg _)
      linarith
    · dsimp only
      set a := Real.sqrt (partVol W S false / partVol W S true)
      set b := Real.sqrt (partVol W S true / partVol W S false)
      have ha_sq : a ^ 2 = partVol W S false / partVol W S true := Real.sq_sqrt (by positivity)
      have hb_sq : b ^ 2 = partVol W S true / partVol W S false := Real.sq_sqrt (by positivity)
      have hab : a * b = 1 := by
        dsimp only [a, b]
        rw [← Real.sqrt_mul (by positivity)]
        have h1 : partVol W S false / partVol W S true * (partVol W S true / partVol W S false) = 1 := by
          field_simp [ne_of_gt hvolT, ne_of_gt hvolF]
        rw [h1, Real.sqrt_one]
      have hsum_ab_sq : (a + b) ^ 2 = (totalWeight W) ^ 2 / (partVol W S true * partVol W S false) := by
        calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
          _ = partVol W S false / partVol W S true + 2 + partVol W S true / partVol W S false := by
                rw [ha_sq, hb_sq, hab]; ring
          _ = _ := by rw [htw]; field_simp [ne_of_gt hvolT, ne_of_gt hvolF]; ring
      have horth : (∑ i : Fin n, nodeDegree W i * if S i = true then a else -b) = 0 := by
        have hsplit : (∑ i : Fin n, nodeDegree W i * if S i = true then a else -b) =
            a * partVol W S true - b * partVol W S false := by
          unfold partVol
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by cases S i <;> simp <;> ring
        rw [hsplit]
        have ha_eq : a * partVol W S true = Real.sqrt (partVol W S true * partVol W S false) := by
          calc a * partVol W S true
              = Real.sqrt (partVol W S false / partVol W S true) * Real.sqrt (partVol W S true ^ 2) := by
                  rw [Real.sqrt_sq (le_of_lt hvolT)]
            _ = Real.sqrt (partVol W S false / partVol W S true * partVol W S true ^ 2) :=
                  (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt (partVol W S true * partVol W S false) := by
                  congr 1; field_simp [ne_of_gt hvolT]
        have hb_eq : b * partVol W S false = Real.sqrt (partVol W S true * partVol W S false) := by
          calc b * partVol W S false
              = Real.sqrt (partVol W S true / partVol W S false) * Real.sqrt (partVol W S false ^ 2) := by
                  rw [Real.sqrt_sq (le_of_lt hvolF)]
            _ = Real.sqrt (partVol W S true / partVol W S false * partVol W S false ^ 2) :=
                  (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt (partVol W S true * partVol W S false) := by
                  congr 1; field_simp [ne_of_gt hvolF]
        rw [ha_eq, hb_eq, sub_self]
      have hnorm : (∑ i : Fin n, nodeDegree W i * (if S i = true then a else -b) ^ 2) = totalWeight W := by
        have hsplit : (∑ i : Fin n, nodeDegree W i * (if S i = true then a else -b) ^ 2) =
            a ^ 2 * partVol W S true + b ^ 2 * partVol W S false := by
          unfold partVol
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by cases S i <;> simp <;> ring
        rw [hsplit, ha_sq, hb_sq, htw]
        field_simp [ne_of_gt hvolT, ne_of_gt hvolF]
        ring
      have hquad : laplacianQuad W (fun i => if S i = true then a else -b) =
          bipartCut W S * (a + b) ^ 2 := by
        unfold laplacianQuad
        have hsplit : (∑ i : Fin n, ∑ j : Fin n,
            W i j * ((if S i = true then a else -b) - (if S j = true then a else -b)) ^ 2) =
            ((∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = false then W i j else 0) +
             (∑ i : Fin n, ∑ j : Fin n, if S i = false ∧ S j = true then W i j else 0)) *
              (a + b) ^ 2 := by
          rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by
            cases hSi : S i <;> cases hSj : S j <;>
              simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
                add_zero, zero_add, zero_mul] <;> ring
        rw [hsplit, bipartCut_symm W S hsym]
        change (1 / 2 : ℝ) * ((bipartCut W S + bipartCut W S) * (a + b) ^ 2) = _
        ring
      refine ⟨horth, hnorm, ?_⟩
      rw [hquad, hnorm, hsum_ab_sq]
      unfold ncutBipart
      rw [htw]
      have htw_pos : 0 < partVol W S true + partVol W S false := by linarith
      field_simp [ne_of_gt hvolT, ne_of_gt hvolF, ne_of_gt htw_pos]
      ring
  · dsimp only
    have hdeg_2k2 : ∀ i : Fin 4, nodeDegree graphTwoK2 i = 1 := fun i => by
      fin_cases i <;> simp [nodeDegree, graphTwoK2]
    have htw_2k2 : totalWeight graphTwoK2 = 4 := by
      simp [totalWeight, hdeg_2k2]
    have hvol_bad_t : partVol graphTwoK2 ![true, false, true, false] true = 2 := by
      simp only [partVol, hdeg_2k2, Fin.sum_univ_four]
      have h0 : ![true, false, true, false] 0 = true := rfl
      have h1 : ![true, false, true, false] 1 = false := rfl
      have h2 : ![true, false, true, false] 2 = true := rfl
      have h3 : ![true, false, true, false] 3 = false := rfl
      rw [h0, h1, h2, h3]; norm_num
    have hvol_bad_f : partVol graphTwoK2 ![true, false, true, false] false = 2 := by
      simp only [partVol, hdeg_2k2, Fin.sum_univ_four]
      have h0 : ![true, false, true, false] 0 = true := rfl
      have h1 : ![true, false, true, false] 1 = false := rfl
      have h2 : ![true, false, true, false] 2 = true := rfl
      have h3 : ![true, false, true, false] 3 = false := rfl
      rw [h0, h1, h2, h3]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;>
        simp [laplacianMulVec, hdeg_2k2, graphTwoK2]
    · intro i; fin_cases i <;>
        simp [laplacianMulVec, hdeg_2k2, graphTwoK2]
    · intro i; fin_cases i <;>
        simp [laplacianMulVec, hdeg_2k2, graphTwoK2] <;> norm_num
    · intro i; fin_cases i <;>
        simp [laplacianMulVec, hdeg_2k2, graphTwoK2] <;> norm_num
    · simp [ncutBipart, bipartCut, partVol, hdeg_2k2, graphTwoK2, Fin.sum_univ_four]
    · simp [modularityBipart, htw_2k2, hdeg_2k2, graphTwoK2, Fin.sum_univ_four]; norm_num
    · simp [ncutBipart, bipartCut, hvol_bad_t, hvol_bad_f, graphTwoK2, Fin.sum_univ_four]; norm_num
    · simp [modularityBipart, htw_2k2, hdeg_2k2, graphTwoK2, Fin.sum_univ_four]; norm_num
  · refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
    · intro r beta hr1 hr2 hbeta
      unfold powerAdj
      have h0 : 0 ≤ (r + 1) / 2 := by linarith
      have h1 : (r + 1) / 2 ≤ 1 := by linarith
      refine ⟨Real.rpow_nonneg h0 beta, Real.rpow_le_one h0 h1 (le_of_lt hbeta), ?_, ?_⟩
      · rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, Real.zero_rpow (ne_of_gt hbeta)]
      · rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.one_rpow]
    · intro r1 r2 beta hr1 hlt hr2 hbeta
      unfold powerAdj
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hbeta
    · intro r1 r2 b1 b2 hr1 hlt hr2 hb1 hblt
      unfold powerAdj
      have hx1 : 0 < (r1 + 1) / 2 := by linarith
      have hx2 : 0 < (r2 + 1) / 2 := by linarith
      have hrat_pos : 0 < ((r1 + 1) / 2) / ((r2 + 1) / 2) := div_pos hx1 hx2
      have hrat_lt1 : ((r1 + 1) / 2) / ((r2 + 1) / 2) < 1 := (div_lt_one hx2).mpr (by linarith)
      rw [← Real.div_rpow (le_of_lt hx1) (le_of_lt hx2),
          ← Real.div_rpow (le_of_lt hx1) (le_of_lt hx2)]
      exact Real.rpow_lt_rpow_of_exponent_gt hrat_pos hrat_lt1 hblt
    · dsimp only
      refine ⟨?_, ?_, ?_⟩
      · simp [laplacianQuad, Fin.sum_univ_two]; norm_num
      · simp [laplacianQuad, Fin.sum_univ_two]; norm_num
      · intro beta _
        unfold powerAdj
        exact Real.rpow_pos_of_pos (by norm_num) beta

/-! ## Theorem 5: Coupled Rössler oscillators, MSF synchronizability, & connectome errata -/

theorem solution_coupled_rossler_msf_and_connectome_errata :
    StatementCoupledRosslerMSFAndConnectomeErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N w sigma x0 g y z i hrow
    unfold rosslerXDot
    rw [← Finset.sum_mul, hrow i, zero_mul, mul_zero, sub_zero]
  · intro w a b c hw ha hb hc hdisc
    have hwne : w ≠ 0 := ne_of_gt hw
    have hane : a ≠ 0 := ne_of_gt ha
    refine ⟨?_, ?_⟩
    · intro x y z
      constructor
      · rintro ⟨hx, hy, hz⟩
        have hy_eq : y = -(w / a) * x := by
          have : a * y = -(w * x) := by linarith
          field_simp [hane]; linarith
        have hz_eq : z = (w ^ 2 / a) * x := by
          rw [hy_eq] at hx
          field_simp [hane] at hx ⊢; linarith
        have hq : w ^ 2 * x ^ 2 - c * w ^ 2 * x + a * b = 0 := by
          rw [hz_eq] at hz
          field_simp [hane] at hz
          linarith
        exact ⟨hy_eq, hz_eq, hq⟩
      · rintro ⟨hy_eq, hz_eq, hq⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hy_eq, hz_eq]; field_simp [hane]; ring
        · rw [hy_eq]; field_simp [hane]; ring
        · rw [hz_eq]; field_simp [hane]; linarith
    · set D := c ^ 2 - 4 * a * b / w ^ 2
      have hD_pos : 0 < D := by
        dsimp only [D]
        rw [sub_pos, div_lt_iff₀ (pow_pos hw 2)]
        exact hdisc
      have hD_lt : D < c ^ 2 := by
        dsimp only [D]
        have : 0 < 4 * a * b / w ^ 2 := by positivity
        linarith
      have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
      have hsqrt_lt : Real.sqrt D < c := by
        have h := Real.sqrt_lt_sqrt (le_of_lt hD_pos) hD_lt
        rwa [Real.sqrt_sq (le_of_lt hc)] at h
      set x1 := (c - Real.sqrt D) / 2
      set x2 := (c + Real.sqrt D) / 2
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
      refine ⟨x1, x2, by dsimp only [x1]; linarith, by dsimp only [x1, x2]; linarith,
        by dsimp only [x2]; linarith, by dsimp only [x1, x2]; ring, ?_, ?_, ?_⟩
      · dsimp only [x1, x2]
        calc (c - Real.sqrt D) / 2 * ((c + Real.sqrt D) / 2) = (c ^ 2 - Real.sqrt D ^ 2) / 4 := by ring
          _ = (c ^ 2 - D) / 4 := by rw [hsqD]
          _ = a * b / w ^ 2 := by dsimp only [D]; field_simp [hwne]; ring
      · dsimp only [x1]
        have h1 : w ^ 2 * ((c - Real.sqrt D) / 2) ^ 2 - c * w ^ 2 * ((c - Real.sqrt D) / 2) + a * b =
            (w ^ 2 / 4) * (Real.sqrt D ^ 2 - c ^ 2) + a * b := by ring
        rw [h1, hsqD]; dsimp only [D]; field_simp [hwne]; ring
      · dsimp only [x2]
        have h1 : w ^ 2 * ((c + Real.sqrt D) / 2) ^ 2 - c * w ^ 2 * ((c + Real.sqrt D) / 2) + a * b =
            (w ^ 2 / 4) * (Real.sqrt D ^ 2 - c ^ 2) + a * b := by ring
        rw [h1, hsqD]; dsimp only [D]; field_simp [hwne]; ring
  · have hD_pos : (0 : ℝ) < 81 - 1 / 625 := by norm_num
    have hsq_lb : (899 / 100 : ℝ) < Real.sqrt (81 - 1 / 625) := by
      have h1 : (899 / 100 : ℝ) ^ 2 < 81 - 1 / 625 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hsq_ub : Real.sqrt (81 - 1 / 625) < 9 := by
      have h1 : (81 - 1 / 625 : ℝ) < 9 ^ 2 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (le_of_lt hD_pos) h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    refine ⟨(9 - Real.sqrt (81 - 1 / 625)) / 2, by linarith, by linarith, ?_, by linarith⟩
    have hsqD : Real.sqrt (81 - 1 / 625) ^ 2 = 81 - 1 / 625 := Real.sq_sqrt (le_of_lt hD_pos)
    have h1 : (10 : ℝ) ^ 2 * ((9 - Real.sqrt (81 - 1 / 625)) / 2) ^ 2 -
        9 * (10 : ℝ) ^ 2 * ((9 - Real.sqrt (81 - 1 / 625)) / 2) +
        (1 / 5 : ℝ) * (1 / 5 : ℝ) = 25 * (Real.sqrt (81 - 1 / 625) ^ 2 - 81) + 1 / 25 := by ring
    rw [h1, hsqD]; norm_num
  · have hratio : msfAlpha2 / msfAlpha1 = 769 / 31 := by
      unfold msfAlpha1 msfAlpha2; norm_num
    refine ⟨hratio, ?_⟩
    intro lam2 lamN hlam2 hle
    have hlamN : 0 < lamN := lt_of_lt_of_le hlam2 hle
    have hlt_iff : msfLower lam2 < msfUpper lamN ↔ lamN / lam2 < 769 / 31 := by
      unfold msfLower msfUpper msfAlpha1 msfAlpha2
      rw [div_lt_div_iff₀ hlam2 hlamN, div_lt_iff₀ hlam2]
      constructor <;> intro h <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨sigma, hs1, hs2⟩
        exact hlt_iff.mp (lt_trans hs1 hs2)
      · intro hrat
        have hlu := hlt_iff.mpr hrat
        exact ⟨msfMidpoint lam2 lamN, by unfold msfMidpoint; linarith, by unfold msfMidpoint; linarith⟩
    · intro hrat
      have hlu := hlt_iff.mpr hrat
      have hmid1 : msfLower lam2 < msfMidpoint lam2 lamN := by unfold msfMidpoint; linarith
      have hmid2 : msfMidpoint lam2 lamN < msfUpper lamN := by unfold msfMidpoint; linarith
      refine ⟨hmid1, hmid2, ?_⟩
      intro lam hl1 hl2
      have hmid_pos : 0 < msfMidpoint lam2 lamN := by
        have : 0 < msfLower lam2 := by unfold msfLower msfAlpha1; positivity
        linarith
      constructor
      · have h1 : msfAlpha1 < msfMidpoint lam2 lamN * lam2 := by
          unfold msfLower at hmid1; exact (div_lt_iff₀ hlam2).mp hmid1
        have h2 : msfMidpoint lam2 lamN * lam2 ≤ msfMidpoint lam2 lamN * lam :=
          mul_le_mul_of_nonneg_left hl1 (le_of_lt hmid_pos)
        linarith
      · have h1 : msfMidpoint lam2 lamN * lamN < msfAlpha2 := by
          unfold msfUpper at hmid2; exact (lt_div_iff₀ hlamN).mp hmid2
        have h2 : msfMidpoint lam2 lamN * lam ≤ msfMidpoint lam2 lamN * lamN :=
          mul_le_mul_of_nonneg_left hl2 (le_of_lt hmid_pos)
        linarith
    · intro hgt
      have hul : msfUpper lamN < msfLower lam2 := by
        unfold msfLower msfUpper msfAlpha1 msfAlpha2
        rw [div_lt_div_iff₀ hlamN hlam2]
        have := (lt_div_iff₀ hlam2).mp hgt
        linarith
      unfold msfMidpoint
      exact ⟨by linarith, by linarith⟩
  · intro n W S hsym hnonneg ⟨i0, hi0⟩ ⟨j0, hj0⟩ hcut0
    set cT : ℝ := ((Finset.univ.filter (fun i : Fin n => S i = true)).card : ℝ)
    set cF : ℝ := ((Finset.univ.filter (fun i : Fin n => S i = false)).card : ℝ)
    have hcT_pos : 0 < cT := by
      dsimp only [cT]
      exact_mod_cast Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
    have hcF_pos : 0 < cF := by
      dsimp only [cF]
      exact_mod_cast Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩⟩
    set v : Fin n → ℝ := fun i => if S i = true then cF else -cT
    have hzero_cross : ∀ i j : Fin n, S i = true → S j = false → W i j = 0 := by
      unfold bipartCut at hcut0
      have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact hnonneg a b
          · exact le_refl 0)).mp hcut0
      intro i j hSi hSj
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        split_ifs
        · exact hnonneg i b
        · exact le_refl 0)).mp (houter i (Finset.mem_univ i))
      have hij := hinner j (Finset.mem_univ j)
      simpa [hSi, hSj] using hij
    refine ⟨v, ⟨i0, j0, ?_⟩, ?_, ?_⟩
    · dsimp only [v]; simp only [hi0, hj0, ↓reduceIte, Bool.false_eq_true]; linarith
    · dsimp only [v]
      have hsplit : (∑ i : Fin n, if S i = true then cF else -cT) =
          (∑ i : Fin n, if S i = true then cF else 0) -
          (∑ i : Fin n, if S i = false then cT else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by cases S i <;> simp
      rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change cT * cF - cF * cT = 0
      ring
    · unfold laplacianQuad
      have hzero : (∑ i : Fin n, ∑ j : Fin n, W i j * (v i - v j) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        dsimp only [v]
        cases hSi : S i <;> cases hSj : S j
        · simp
        · rw [hsym i j, hzero_cross j i hSj hSi, zero_mul]
        · rw [hzero_cross i j hSi hSj, zero_mul]
        · simp
      rw [hzero, mul_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n hn1 hn4
      interval_cases n <;> unfold connectomePint <;> norm_num
    · intro n hn1
      unfold connectomePint
      constructor
      · intro hle
        by_contra hlt
        push Not at hlt
        have hn4 : n ≤ 4 := by omega
        interval_cases n <;> norm_num at hle
      · intro hge5
        have hge4 : 4 ≤ n := by omega
        rw [if_pos hge4]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn_ge : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge5
        rw [div_le_one hn_pos]
        linarith
    · intro f l
      refine ⟨by ring, ?_⟩
      intro heq; linarith
    · intro w Z hw
      have hw0 : w ≠ 0 := by linarith
      have hw1 : w - 1 ≠ 0 := by linarith
      have heq1 : 1 + (w - 1) * (Z / w) = Z + 1 - Z / w := by field_simp [hw0]; ring
      refine ⟨heq1, ?_, ?_⟩
      · rw [heq1]
        constructor
        · intro h
          have : Z / w = 1 := by linarith
          exact (div_eq_one_iff_eq hw0).mp this
        · intro hZw; rw [hZw, div_self hw0]; ring
      · field_simp [hw1]; ring
    · intro f q
      dsimp only
      exact ⟨by ring, fun hq => by linarith⟩

end BioProblems.LargeBrainNetworkInfoIntegration
