import BioProblems.Statements.CorrelatedLowRankRNNDynamics

/-!
# Proofs for Dynamics of Random Recurrent Networks with Correlated Low-Rank Structure

Complete machine-checked Lean 4.33.1 + Mathlib proofs for Friedrich Schuessler,
Alexis Dubreuil, Francesca Mastrogiuseppe, Srdjan Ostojic, and Omri Barak (2020),
*Physical Review Research* 2(1):013111, arXiv:1909.04358 (`q-bio.NC`).
-/

namespace BioProblems.CorrelatedLowRankRNNDynamics

open scoped BigOperators

private lemma smul_mulVec_eq {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (c • A).mulVec v = c • A.mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- Arbitrary-dimension Matrix Determinant Lemma via Schur complement of an `(n+1) × (n+1)`
    block matrix (Sec. III.A `eq:matrix_det_lemma`, L282-L295). -/
private lemma det_add_vecMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (m v : Fin n → ℂ) (hA : IsUnit A.det) :
    (A + Matrix.vecMulVec m v).det = (1 + dotProduct v (A⁻¹.mulVec m)) * A.det := by
  let M : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => m i
  let N : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j => -v j
  let D : Matrix (Fin 1) (Fin 1) ℂ := 1
  let B := Matrix.fromBlocks A M N D
  have h1 : B.det = A.det * (D - N * A⁻¹ * M).det := by
    let : Invertible A := Matrix.invertibleOfIsUnitDet A hA
    have hblk := Matrix.det_fromBlocks₁₁ A M N D
    rw [Matrix.invOf_eq_nonsing_inv A] at hblk
    exact hblk
  have h2 : B.det = (A - M * N).det := by
    let : Invertible D := invertibleOne
    have hblk := Matrix.det_fromBlocks₂₂ A M N D
    have hinv : (⅟D : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      change ⅟(1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
      exact invOf_one
    rw [hinv, Matrix.mul_one, show D.det = 1 from Matrix.det_one, one_mul] at hblk
    exact hblk
  have hschur1 : (D - N * A⁻¹ * M).det = 1 + dotProduct v (A⁻¹.mulVec m) := by
    rw [Matrix.det_fin_one]
    simp only [D, N, M, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec]
    simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, mul_assoc]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hschur2 : A - M * N = A + Matrix.vecMulVec m v := by
    ext i j
    simp [M, N, Matrix.mul_apply, Matrix.vecMulVec, sub_neg_eq_add]
  rw [hschur2] at h2
  rw [hschur1] at h1
  calc (A + Matrix.vecMulVec m v).det
      = B.det := h2.symm
    _ = A.det * (1 + dotProduct v (A⁻¹.mulVec m)) := h1
    _ = (1 + dotProduct v (A⁻¹.mulVec m)) * A.det := mul_comm _ _

/-- Scaling identity `(J - z • 1)⁻¹ = (-z⁻¹) • (1 - z⁻¹ • J)⁻¹` when `z ≠ 0` and
    `IsUnit (J - z • 1).det`. -/
private lemma inv_sub_smul_one {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : z ≠ 0) (hA : IsUnit (J - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :
    (J - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (-z⁻¹) • (1 - z⁻¹ • J)⁻¹ := by
  have hfactor : J - z • (1 : Matrix (Fin n) (Fin n) ℂ) = (-z) • (1 - z⁻¹ • J) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp [hij]; field_simp [hz]; ring
    · simp [hij]; field_simp [hz]
  have hdet_fac :
      (J - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = (-z) ^ n * (1 - z⁻¹ • J).det := by
    rw [hfactor, Matrix.det_smul, Fintype.card_fin]
  have hM_unit : IsUnit (1 - z⁻¹ • J).det := by
    rw [hdet_fac] at hA
    exact isUnit_of_mul_isUnit_right hA
  have hmul : (J - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * ((-z⁻¹) • (1 - z⁻¹ • J)⁻¹) = 1 := by
    rw [hfactor, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hcoeff : (-z) * (-z⁻¹) = 1 := by field_simp [hz]
    rw [hcoeff, one_smul, Matrix.mul_nonsing_inv _ hM_unit]
  calc (J - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
      = (J - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (J - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
          ((J - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * ((-z⁻¹) • (1 - z⁻¹ • J)⁻¹)) := by
          rw [hmul]
    _ = ((J - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
          (J - z • (1 : Matrix (Fin n) (Fin n) ℂ))) * ((-z⁻¹) • (1 - z⁻¹ • J)⁻¹) := by
          rw [Matrix.mul_assoc]
    _ = 1 * ((-z⁻¹) • (1 - z⁻¹ • J)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hA]
    _ = (-z⁻¹) • (1 - z⁻¹ • J)⁻¹ := Matrix.one_mul _

theorem solution_outlier_spectrum_and_overlaps :
    StatementOutlierSpectrumAndOverlaps := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A m v hA
    exact det_add_vecMulVec A m v hA
  · intro n J m v z hz hA
    have hrew : (J + Matrix.vecMulVec m v) - z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        (J - z • (1 : Matrix (Fin n) (Fin n) ℂ)) + Matrix.vecMulVec m v := by
      abel
    rw [hrew, det_add_vecMulVec _ m v hA]
    have hdet_ne : (J - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := hA.ne_zero
    rw [mul_eq_zero, or_iff_left hdet_ne, inv_sub_smul_one J z hz hA]
    have hdot :
        dotProduct v (((-z⁻¹) • (1 - z⁻¹ • J)⁻¹).mulVec m) =
          (-z⁻¹) * dotProduct v ((1 - z⁻¹ • J)⁻¹.mulVec m) := by
      rw [smul_mulVec_eq, dotProduct_smul, smul_eq_mul]
    rw [hdot]
    constructor
    · intro h
      have h1 : z * (1 + -z⁻¹ * dotProduct v ((1 - z⁻¹ • J)⁻¹.mulVec m)) = 0 := by
        rw [h, mul_zero]
      have h2 : z - dotProduct v ((1 - z⁻¹ • J)⁻¹.mulVec m) = 0 := by
        calc z - dotProduct v ((1 - z⁻¹ • J)⁻¹.mulVec m)
            = z * (1 + -z⁻¹ * dotProduct v ((1 - z⁻¹ • J)⁻¹.mulVec m)) := by
              field_simp [hz]; ring
          _ = 0 := h1
      exact sub_eq_zero.mp h2
    · intro h
      rw [← h]
      field_simp [hz]
      ring
  · intro theta0 theta1 hdisc
    have hnonneg : 0 ≤ (theta0 / 2) ^ 2 + theta1 := by linarith
    have hsq : Real.sqrt ((theta0 / 2) ^ 2 + theta1) ^ 2 = (theta0 / 2) ^ 2 + theta1 :=
      Real.sq_sqrt hnonneg
    dsimp only
    refine ⟨?_, ?_, by ring, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · intro theta0 theta1 hdisc
    have hpos : 0 < -theta1 - (theta0 / 2) ^ 2 := by linarith
    have hom_pos : 0 < Real.sqrt (-theta1 - (theta0 / 2) ^ 2) := Real.sqrt_pos.mpr hpos
    have hom_sq : Real.sqrt (-theta1 - (theta0 / 2) ^ 2) ^ 2 = -theta1 - (theta0 / 2) ^ 2 :=
      Real.sq_sqrt (le_of_lt hpos)
    dsimp only
    set omega := Real.sqrt (-theta1 - (theta0 / 2) ^ 2)
    set lp : ℂ := ((theta0 / 2 : ℝ) : ℂ) + (omega : ℂ) * Complex.I
    set lm : ℂ := ((theta0 / 2 : ℝ) : ℂ) - (omega : ℂ) * Complex.I
    have hlp_ne : lp ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [lp] at him
      linarith
    have hlm_ne : lm ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [lm] at him
      linarith
    have hom_sq_c : (omega : ℂ) ^ 2 = -(theta1 : ℂ) - ((theta0 : ℂ) / 2) ^ 2 := by
      have h : ((omega ^ 2 : ℝ) : ℂ) = ((-theta1 - (theta0 / 2) ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hom_sq
      push_cast at h
      exact h
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hqp : lp ^ 2 - (theta0 : ℂ) * lp - (theta1 : ℂ) = 0 := by
      dsimp only [lp]
      push_cast
      linear_combination (omega : ℂ) ^ 2 * hI2 - hom_sq_c
    have hqm : lm ^ 2 - (theta0 : ℂ) * lm - (theta1 : ℂ) = 0 := by
      dsimp only [lm]
      push_cast
      linear_combination (omega : ℂ) ^ 2 * hI2 - hom_sq_c
    refine ⟨hom_pos, hlp_ne, hlm_ne, ?_, ?_, ?_⟩
    · apply sub_eq_zero.mp
      have hmul : (lp - ((theta0 : ℂ) + (theta1 : ℂ) / lp)) * lp = 0 := by
        calc (lp - ((theta0 : ℂ) + (theta1 : ℂ) / lp)) * lp
            = lp ^ 2 - (theta0 : ℂ) * lp - (theta1 : ℂ) := by field_simp [hlp_ne]; ring
          _ = 0 := hqp
      exact (mul_eq_zero.mp hmul).resolve_right hlp_ne
    · apply sub_eq_zero.mp
      have hmul : (lm - ((theta0 : ℂ) + (theta1 : ℂ) / lm)) * lm = 0 := by
        calc (lm - ((theta0 : ℂ) + (theta1 : ℂ) / lm)) * lm
            = lm ^ 2 - (theta0 : ℂ) * lm - (theta1 : ℂ) := by field_simp [hlm_ne]; ring
          _ = 0 := hqm
      exact (mul_eq_zero.mp hmul).resolve_right hlm_ne
    · dsimp only [lp, lm]
      push_cast
      ring
  · intro theta0 b lam hlam hnorm
    have hsub_ne : lam - b ≠ 0 := by
      intro h0
      have hbl : b / lam = 1 := by
        rw [div_eq_one_iff_eq hlam]
        exact (sub_eq_zero.mp h0).symm
      rw [hbl, norm_one] at hnorm
      linarith
    have htsum : (∑' k : ℕ, (theta0 * b ^ k) / lam ^ k) = theta0 * lam / (lam - b) := by
      have hrew : (fun k : ℕ => (theta0 * b ^ k) / lam ^ k) =
          (fun k : ℕ => theta0 * (b / lam) ^ k) := by
        ext k
        rw [div_pow, mul_div_assoc]
      rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
      field_simp [hlam, hsub_ne]
    refine ⟨htsum, ?_⟩
    rw [htsum]
    constructor
    · intro h
      have h1 : lam - b = theta0 := by
        have := congrArg (fun x => x * (lam - b)) h
        field_simp [hlam, hsub_ne] at this
        exact this
      linear_combination h1
    · intro h
      rw [h]
      have hsub2 : theta0 + b - b ≠ 0 := by rwa [← h]
      field_simp [hsub2]
      ring
  · intro K a b lam hlam hnorm
    have hsumm : ∀ alpha : Fin K, Summable (fun k : ℕ => a alpha * (b alpha / lam) ^ k) := by
      intro alpha
      exact (summable_geometric_of_norm_lt_one (hnorm alpha)).mul_left (a alpha)
    have htsum :
        (∑' k : ℕ, (∑ alpha : Fin K, a alpha * (b alpha) ^ k) / lam ^ k) =
          lam * ∑ alpha : Fin K, a alpha / (lam - b alpha) := by
      have hrew :
          (fun k : ℕ => (∑ alpha : Fin K, a alpha * (b alpha) ^ k) / lam ^ k) =
            (fun k : ℕ => ∑ alpha : Fin K, a alpha * (b alpha / lam) ^ k) := by
        ext k
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun alpha _ => ?_
        rw [div_pow, mul_div_assoc]
      rw [hrew, Summable.tsum_finsetSum (fun alpha _ => hsumm alpha), Finset.mul_sum]
      refine Finset.sum_congr rfl fun alpha _ => ?_
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (hnorm alpha)]
      have hsub_ne : lam - b alpha ≠ 0 := by
        intro h0
        have hbl : b alpha / lam = 1 := by
          rw [div_eq_one_iff_eq hlam]
          exact (sub_eq_zero.mp h0).symm
        have hn := hnorm alpha
        rw [hbl, norm_one] at hn
        linarith
      field_simp [hlam, hsub_ne]
    refine ⟨htsum, ?_⟩
    rw [htsum]
    constructor
    · intro h
      have h1 : lam * (1 - ∑ alpha : Fin K, a alpha / (lam - b alpha)) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hlam)
    · intro h
      rw [← h, mul_one]

/-- Helper polynomial uniqueness: a polynomial over `ℝ` with `natDegree < K` vanishing on
    `K` distinct points is identically zero. -/
private lemma poly_eq_zero_of_eval_fin {K : ℕ} (P : Polynomial ℝ)
    (pts : Fin K → ℝ) (hinj : Function.Injective pts)
    (hdeg : P.natDegree < K) (heval : ∀ i : Fin K, P.eval (pts i) = 0) :
    P = 0 := by
  by_contra hne
  have hsub : Finset.univ.image pts ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact heval i
  have hcard1 : K = (Finset.univ.image pts).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard2 : (Finset.univ.image pts).card ≤ P.roots.toFinset.card :=
    Finset.card_le_card hsub
  have hcard3 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have hcard4 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Helper: for any `K : ℕ` and vectors `p, lam, a : Fin K → ℝ`, `D - S - Q` either vanishes
    (when `K = 0`) or has `natDegree < K`. -/
private lemma poly_sub_monic_prod_deg {K : ℕ} (p lam : Fin K → ℝ) (a : Fin K → ℝ) :
    let D : Polynomial ℝ := ∏ beta : Fin K, (Polynomial.X - Polynomial.C (p beta))
    let Q : Polynomial ℝ := ∏ alpha : Fin K, (Polynomial.X - Polynomial.C (lam alpha))
    let S : Polynomial ℝ :=
      ∑ beta : Fin K,
        Polynomial.C (a beta) *
          ∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))
    D - S - Q = 0 ∨ (D - S - Q).natDegree < K := by
  intro D Q S
  by_cases hK0 : K = 0
  · left
    subst hK0
    simp [D, Q, S]
  · right
    have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
    have hD_monic : D.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hD_deg : D.natDegree = K := by
      dsimp only [D]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hQ_deg : Q.natDegree = K := by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hDQ_lt : (D - Q).natDegree < K := by
      by_cases hDQ : D - Q = 0
      · rw [hDQ, Polynomial.natDegree_zero]; exact hKpos
      · have hle : (D - Q).natDegree ≤ K := by
          calc (D - Q).natDegree ≤ max D.natDegree Q.natDegree := Polynomial.natDegree_sub_le D Q
            _ = K := by rw [hD_deg, hQ_deg, max_self]
        have hne : (D - Q).natDegree ≠ K := by
          intro heq
          have hDc : D.coeff K = 1 := by rw [← hD_deg]; exact hD_monic.coeff_natDegree
          have hQc : Q.coeff K = 1 := by rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
          have hlc : (D - Q).coeff K = 0 := by
            rw [Polynomial.coeff_sub, hDc, hQc, sub_self]
          have hlc_ne : (D - Q).coeff (D - Q).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr hDQ
          rw [heq] at hlc_ne
          exact hlc_ne hlc
        omega
    have hS_lt : S.natDegree < K := by
      have hterm : ∀ beta ∈ (Finset.univ : Finset (Fin K)),
          (Polynomial.C (a beta) *
            ∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))).natDegree < K := by
        intro beta _
        have hprod_deg :
            (∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))).natDegree =
              K - 1 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
          simp [Finset.card_erase_of_mem (Finset.mem_univ beta)]
        have hle : (Polynomial.C (a beta) *
            ∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))).natDegree ≤
              K - 1 := by
          calc _ ≤ (Polynomial.C (a beta)).natDegree +
                (∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 0 + (K - 1) := by rw [Polynomial.natDegree_C, hprod_deg]
            _ = K - 1 := zero_add _
        omega
      have hle_sum : S.natDegree ≤ K - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
        intro beta hbeta
        have := hterm beta hbeta
        omega
      omega
    have hrew : D - S - Q = (D - Q) - S := by ring
    rw [hrew]
    calc ((D - Q) - S).natDegree ≤ max (D - Q).natDegree S.natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ < K := max_lt hDQ_lt hS_lt

theorem solution_least_squares_cauchy_norm_exact :
    StatementLeastSquaresCauchyNormExact := by
  refine ⟨?_, ?_, ?_⟩
  · intro N g lam1 lam2 h1 h2 hlt
    have hnorm : ‖g ^ 2 / (lam1 * lam2)‖ < 1 := by rwa [Real.norm_eq_abs]
    rw [tsum_geometric_of_norm_lt_one hnorm]
    have hprod_ne : lam1 * lam2 ≠ 0 := mul_ne_zero h1 h2
    have hsub_ne : lam1 * lam2 - g ^ 2 ≠ 0 := by
      intro h0
      have heq : g ^ 2 / (lam1 * lam2) = 1 := by
        rw [div_eq_one_iff_eq hprod_ne]
        linarith
      rw [heq, abs_one] at hlt
      linarith
    field_simp [hprod_ne, hsub_ne]
  · intro K g lam hg hinj hlam_ne hprod_ne
    let p : Fin K → ℝ := fun beta => g ^ 2 / lam beta
    have hp_inj : Function.Injective p := by
      intro b1 b2 h
      dsimp only [p] at h
      have h1 : lam b1 ≠ 0 := hlam_ne b1
      have h2 : lam b2 ≠ 0 := hlam_ne b2
      have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
      field_simp [h1, h2, hg2] at h
      exact hinj h.symm
    have hp_ne_zero : ∀ beta : Fin K, p beta ≠ 0 := by
      intro beta
      exact div_ne_zero (pow_ne_zero 2 hg) (hlam_ne beta)
    have hlam_sub_p_ne : ∀ alpha beta : Fin K, lam alpha - p beta ≠ 0 := by
      intro alpha beta h0
      have h1 : lam alpha * lam beta = g ^ 2 := by
        dsimp only [p] at h0
        have hb : lam beta ≠ 0 := hlam_ne beta
        field_simp [hb] at h0
        linarith
      exact hprod_ne alpha beta h1
    let D : Polynomial ℝ := ∏ beta : Fin K, (Polynomial.X - Polynomial.C (p beta))
    let Q : Polynomial ℝ := ∏ alpha : Fin K, (Polynomial.X - Polynomial.C (lam alpha))
    have h1_res :
        ∀ alpha : Fin K,
          ∑ beta : Fin K, cauchyResidue g lam beta / (lam alpha - g ^ 2 / lam beta) = 1 := by
      let a : Fin K → ℝ := cauchyResidue g lam
      let S : Polynomial ℝ :=
        ∑ beta : Fin K,
          Polynomial.C (a beta) *
            ∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))
      have hpoly_eq : D - S - Q = 0 := by
        rcases poly_sub_monic_prod_deg p lam a with h0 | hlt
        · exact h0
        · refine poly_eq_zero_of_eval_fin (D - S - Q) p hp_inj hlt ?_
          intro delta
          simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X, D, Q, S]
          have hD_eval : (∏ beta : Fin K, (p delta - p beta)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ delta) (sub_self _)
          have hS_eval :
              (∑ beta : Fin K, a beta * ∏ gamma ∈ Finset.univ.erase beta, (p delta - p gamma)) =
                a delta * ∏ gamma ∈ Finset.univ.erase delta, (p delta - p gamma) := by
            refine Finset.sum_eq_single delta ?_ (fun h => (h (Finset.mem_univ delta)).elim)
            intro beta _ hne
            have hmem : delta ∈ Finset.univ.erase beta :=
              Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ delta⟩
            rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
          have hden_ne : (∏ gamma ∈ Finset.univ.erase delta, (p delta - p gamma)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun gamma hgamma => ?_
            have hne : gamma ≠ delta := (Finset.mem_erase.mp hgamma).1
            exact sub_ne_zero.mpr (fun heq => hne (hp_inj heq).symm)
          rw [hD_eval, hS_eval, zero_sub]
          have ha_def :
              a delta = -(∏ alpha : Fin K, (p delta - lam alpha)) /
                (∏ gamma ∈ Finset.univ.erase delta, (p delta - p gamma)) := rfl
          rw [ha_def, div_mul_cancel₀ _ hden_ne]
          ring
      intro alpha
      have heval_alpha := congrArg (Polynomial.eval (lam alpha)) hpoly_eq
      simp only [Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X,
        D, Q, S] at heval_alpha
      have hQ_eval : (∏ i : Fin K, (lam alpha - lam i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ alpha) (sub_self _)
      rw [hQ_eval, sub_zero] at heval_alpha
      have hD_ne : (∏ beta : Fin K, (lam alpha - p beta)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun beta _ => hlam_sub_p_ne alpha beta)
      have hsum_eq :
          (∑ beta : Fin K, a beta * ∏ gamma ∈ Finset.univ.erase beta, (lam alpha - p gamma)) =
            ∏ beta : Fin K, (lam alpha - p beta) := by linarith
      have hterm_eq :
          ∀ beta : Fin K,
            a beta / (lam alpha - p beta) * (∏ gamma : Fin K, (lam alpha - p gamma)) =
              a beta * ∏ gamma ∈ Finset.univ.erase beta, (lam alpha - p gamma) := by
        intro beta
        rw [← Finset.mul_prod_erase Finset.univ (fun gamma => lam alpha - p gamma)
          (Finset.mem_univ beta)]
        have hne := hlam_sub_p_ne alpha beta
        field_simp [hne]
      have hmul :
          (∑ beta : Fin K, a beta / (lam alpha - p beta)) *
            (∏ gamma : Fin K, (lam alpha - p gamma)) =
              ∏ gamma : Fin K, (lam alpha - p gamma) := by
        rw [Finset.sum_mul]
        calc ∑ beta : Fin K, a beta / (lam alpha - p beta) * ∏ gamma : Fin K, (lam alpha - p gamma)
            = ∑ beta : Fin K, a beta * ∏ gamma ∈ Finset.univ.erase beta, (lam alpha - p gamma) :=
              Finset.sum_congr rfl (fun beta _ => hterm_eq beta)
          _ = ∏ gamma : Fin K, (lam alpha - p gamma) := hsum_eq
      exact mul_right_cancel₀ hD_ne (by simpa only [one_mul] using hmul)
    have h2_norm :
        ∀ a : Fin K → ℝ,
          (∀ alpha : Fin K, ∑ beta : Fin K, a beta / (lam alpha - g ^ 2 / lam beta) = 1) →
          ∑ beta : Fin K, lam beta * a beta =
            g ^ 2 * ((∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2) - 1) := by
      intro a ha
      let S : Polynomial ℝ :=
        ∑ beta : Fin K,
          Polynomial.C (a beta) *
            ∏ gamma ∈ Finset.univ.erase beta, (Polynomial.X - Polynomial.C (p gamma))
      have hpoly_eq : D - S - Q = 0 := by
        rcases poly_sub_monic_prod_deg p lam a with h0 | hlt
        · exact h0
        · refine poly_eq_zero_of_eval_fin (D - S - Q) lam hinj hlt ?_
          intro alpha
          simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X, D, Q, S]
          have hQ_eval : (∏ i : Fin K, (lam alpha - lam i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ alpha) (sub_self _)
          have hS_eval :
              (∑ beta : Fin K, a beta * ∏ gamma ∈ Finset.univ.erase beta, (lam alpha - p gamma)) =
                (∏ gamma : Fin K, (lam alpha - p gamma)) *
                  ∑ beta : Fin K, a beta / (lam alpha - p beta) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun beta _ => ?_
            rw [← Finset.mul_prod_erase Finset.univ (fun gamma => lam alpha - p gamma)
              (Finset.mem_univ beta)]
            have hne := hlam_sub_p_ne alpha beta
            field_simp [hne]
          rw [hQ_eval, sub_zero, hS_eval, ha alpha, mul_one, sub_self]
      have heval0 := congrArg (Polynomial.eval 0) hpoly_eq
      simp only [Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X,
        zero_sub, D, Q, S] at heval0
      have hD0_ne : (∏ beta : Fin K, -p beta) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun beta _ => neg_ne_zero.mpr (hp_ne_zero beta))
      have hS0 :
          (∑ beta : Fin K, a beta * ∏ gamma ∈ Finset.univ.erase beta, -p gamma) =
            -(∏ gamma : Fin K, -p gamma) * (1 / g ^ 2 * ∑ beta : Fin K, lam beta * a beta) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun beta _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun gamma => -p gamma) (Finset.mem_univ beta)]
        dsimp only [p]
        have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
        have hlb : lam beta ≠ 0 := hlam_ne beta
        field_simp [hg2, hlb]
      rw [hS0] at heval0
      have hratio :
          (∏ alpha : Fin K, -lam alpha) / (∏ beta : Fin K, -p beta) =
            ∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2 := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun alpha _ => ?_
        dsimp only [p]
        have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
        have hla : lam alpha ≠ 0 := hlam_ne alpha
        field_simp [hg2, hla]
      have heq1 :
          (∏ beta : Fin K, -p beta) * (1 + 1 / g ^ 2 * ∑ beta : Fin K, lam beta * a beta) =
            ∏ alpha : Fin K, -lam alpha := by linarith
      have heq2 :
          1 + 1 / g ^ 2 * ∑ beta : Fin K, lam beta * a beta =
            ∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2 := by
        rw [← hratio, eq_div_iff hD0_ne]
        linarith
      have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
      have hmul := congrArg (fun t => g ^ 2 * (t - 1)) heq2
      calc ∑ beta : Fin K, lam beta * a beta
          = g ^ 2 * (1 + 1 / g ^ 2 * (∑ beta : Fin K, lam beta * a beta) - 1) := by
            field_simp [hg2]; ring
        _ = g ^ 2 * ((∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2) - 1) := hmul
    refine ⟨h1_res, h2_norm, ?_⟩
    intro N c hN hc
    let a : Fin K → ℝ := fun beta => N * c beta / lam beta
    have ha : ∀ alpha : Fin K, ∑ beta : Fin K, a beta / (lam alpha - g ^ 2 / lam beta) = 1 := by
      intro alpha
      rw [← hc alpha]
      refine Finset.sum_congr rfl fun beta _ => ?_
      dsimp only [a]
      have hlb : lam beta ≠ 0 := hlam_ne beta
      have hsub : lam alpha * lam beta - g ^ 2 ≠ 0 := sub_ne_zero.mpr (hprod_ne alpha beta)
      have hsub2 : lam alpha - g ^ 2 / lam beta ≠ 0 := hlam_sub_p_ne alpha beta
      field_simp [hlb, hsub, hsub2]
    have hsum_a := h2_norm a ha
    have hsum_c : ∑ beta : Fin K, lam beta * a beta = N * ∑ beta : Fin K, c beta := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun beta _ => ?_
      dsimp only [a]
      have hlb : lam beta ≠ 0 := hlam_ne beta
      field_simp [hlb]
    rw [hsum_c] at hsum_a
    have hN_ne : N ≠ 0 := ne_of_gt hN
    have := congrArg (fun t => t / N) hsum_a
    calc ∑ beta : Fin K, c beta
        = (N * ∑ beta : Fin K, c beta) / N := by field_simp [hN_ne]
      _ = g ^ 2 * ((∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2) - 1) / N := this
      _ = (g ^ 2 / N) * ((∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2) - 1) := by ring
  · intro g1 g2 lam hg1 hg12 hg2
    have hlt_sq : g2 ^ 2 < lam ^ 2 := by
      have h1 : g2 ^ 2 < |lam| ^ 2 := by nlinarith
      rwa [sq_abs] at h1
    have hnonneg : 0 ≤ lam ^ 2 - g2 ^ 2 := by linarith
    have hlt : lam ^ 2 - g2 ^ 2 < lam ^ 2 - g1 ^ 2 := by nlinarith
    exact Real.sqrt_lt_sqrt hnonneg hlt

theorem solution_mean_field_self_consistency_and_autonomous_stability :
    StatementMeanFieldSelfConsistencyAndAutonomousStability := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kappa dphi Sm SI hden
    constructor
    · intro h
      have h1 : kappa * (1 - dphi * Sm) = dphi * SI := by linarith
      exact (eq_div_iff hden).mpr h1
    · intro h
      have h1 : kappa * (1 - dphi * Sm) = dphi * SI := (eq_div_iff hden).mp h
      linarith
  · intro kappa dphi S hkap hd0 hd1
    have hd_ne : dphi ≠ 0 := ne_of_gt hd0
    have hinv_gt : 1 < 1 / dphi := (one_lt_div hd0).mpr hd1
    constructor
    · intro h
      refine ⟨?_, hinv_gt⟩
      have h1 : kappa * (1 - dphi * S) = 0 := by linarith
      have h2 : 1 - dphi * S = 0 := (mul_eq_zero.mp h1).resolve_left hkap
      exact (div_eq_iff hd_ne).mpr (by linarith)
    · rintro ⟨hS, _⟩
      rw [← hS]
      field_simp [hd_ne]
  · intro n A a ha h1 h2
    have hsub_ne : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr ha.symm
    set M : Matrix (Fin n) (Fin n) ℂ := 1 - A
    set Ma : Matrix (Fin n) (Fin n) ℂ := 1 - a • A
    have hmid : Ma * (M⁻¹ - a • Ma⁻¹) * M = Ma - a • M := by
      have hL : Ma * (M⁻¹ - a • Ma⁻¹) = Ma * M⁻¹ - a • (Ma * Ma⁻¹) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
      rw [hL, Matrix.mul_nonsing_inv _ h2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.mul_one]
    have halg : Ma * ((1 - a)⁻¹ • (M⁻¹ - a • Ma⁻¹)) * M = 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hmid]
      ext i j
      simp only [M, Ma, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · simp [hij]; field_simp [hsub_ne]; ring
      · simp [hij]
    calc (1 - a)⁻¹ • (M⁻¹ - a • Ma⁻¹)
        = 1 * ((1 - a)⁻¹ • (M⁻¹ - a • Ma⁻¹)) * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Ma⁻¹ * Ma) * ((1 - a)⁻¹ • (M⁻¹ - a • Ma⁻¹)) * (M * M⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ h2, Matrix.mul_nonsing_inv _ h1]
      _ = Ma⁻¹ * (Ma * ((1 - a)⁻¹ • (M⁻¹ - a • Ma⁻¹)) * M) * M⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Ma⁻¹ * M⁻¹ := by rw [halg, Matrix.mul_one]
  · intro lam gamma q kappa d3phi Sm _ hgq hg1
    have hden_ne : (gamma - q) * (gamma - 1) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hgq) (sub_ne_zero.mpr hg1)
    constructor
    · constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    · constructor
      · intro h
        have h1 : (d3phi * kappa ^ 2 * lam * gamma / ((gamma - q) * (gamma - 1)) - 1) *
            ((gamma - q) * (gamma - 1)) = 0 := by rw [h, zero_mul]
        have h2 : d3phi * kappa ^ 2 * lam * gamma - (gamma - q) * (gamma - 1) = 0 := by
          field_simp [hden_ne] at h1
          exact h1
        linear_combination -h2
      · intro h
        have h2 : d3phi * kappa ^ 2 * lam * gamma - (gamma - q) * (gamma - 1) = 0 := by
          linear_combination -h
        rw [sub_eq_zero, div_eq_iff hden_ne, one_mul]
        exact sub_eq_zero.mp h2
  · intro lam_i lam_j hli
    rw [Complex.div_ofReal_re]
    exact one_lt_div hli
  · intro x
    dsimp only
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hcosh_ne : Real.cosh x ≠ 0 := ne_of_gt hcosh_pos
    have hid : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hcs := Real.cosh_sq_sub_sinh_sq x
      field_simp [hcosh_ne]
      linarith
    have hdphi_pos : 0 < 1 - Real.tanh x ^ 2 := by
      rw [hid]; positivity
    have hdphi_le : 1 - Real.tanh x ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (Real.tanh x)]
    have hprod_le : -2 * Real.tanh x * (1 - Real.tanh x ^ 2) * Real.tanh x ≤ 0 := by
      have : -2 * Real.tanh x * (1 - Real.tanh x ^ 2) * Real.tanh x =
          -2 * (Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2)) := by ring
      rw [this]
      nlinarith [sq_nonneg (Real.tanh x)]
    refine ⟨hdphi_pos, hdphi_le, hprod_le, by linarith, ?_⟩
    intro hx
    have hsinh_ne : Real.sinh x ≠ 0 := by
      intro h0
      exact hx (Real.sinh_strictMono.injective (h0.trans Real.sinh_zero.symm))
    have ht_ne : Real.tanh x ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero hsinh_ne hcosh_ne
    have ht_sq : 0 < Real.tanh x ^ 2 := sq_pos_of_ne_zero ht_ne
    have : -2 * Real.tanh x * (1 - Real.tanh x ^ 2) * Real.tanh x =
        -2 * (Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2)) := by ring
    rw [this]
    nlinarith
  · intro q r kappa dphi d3phi hr0 hr1 hq0 hqr hkap hdphi hd3 hbeta_lt
    dsimp only
    set beta := -(kappa ^ 2 * (d3phi / dphi))
    have hbeta_pos : 0 < beta := by
      dsimp only [beta]
      have hkap2 : 0 < kappa ^ 2 := sq_pos_of_ne_zero hkap
      have hdiv_neg : d3phi / dphi < 0 := div_neg_of_neg_of_pos hd3 hdphi
      nlinarith
    have hc_eq : stabilityQuadC q kappa dphi d3phi = 1 + q - beta := by
      unfold stabilityQuadC
      dsimp only [beta]
      ring
    set c := stabilityQuadC q kappa dphi d3phi
    have hq_lt_one : q < 1 := by nlinarith
    have hqc : q < c := by linarith
    have hc0 : 0 < c := by linarith
    have hc2_lt : c / 2 < 1 := by linarith
    refine ⟨hqc, hc0, hc2_lt, ?_, ?_⟩
    · intro hdisc
      set w := Real.sqrt (q - (c / 2) ^ 2)
      have hw_sq : w ^ 2 = q - (c / 2) ^ 2 := Real.sq_sqrt (by linarith)
      have hw_sq_c : (w : ℂ) ^ 2 = (q : ℂ) - ((c : ℂ) / 2) ^ 2 := by
        have h : ((w ^ 2 : ℝ) : ℂ) = ((q - (c / 2) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hw_sq
        push_cast at h
        exact h
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      refine ⟨?_, ?_, ?_⟩
      · push_cast
        linear_combination (w : ℂ) ^ 2 * hI2 - hw_sq_c
      · simpa using hc2_lt
      · have hre : (((c / 2 : ℝ) : ℂ) + (w : ℂ) * Complex.I).re = c / 2 := by simp
        have him : (((c / 2 : ℝ) : ℂ) + (w : ℂ) * Complex.I).im = w := by simp
        rw [Complex.normSq_apply, hre, him]
        nlinarith
    · intro hdisc
      set s := Real.sqrt ((c / 2) ^ 2 - q)
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = (c / 2) ^ 2 - q := Real.sq_sqrt (by linarith)
      have hgm_pos : 0 < c / 2 - s := by
        have hlt_sq : s ^ 2 < (c / 2) ^ 2 := by linarith
        nlinarith
      have hgp_lt1 : c / 2 + s < 1 := by
        have hlt_sq : s ^ 2 < (1 - c / 2) ^ 2 := by
          have : (1 - c / 2) ^ 2 - s ^ 2 = beta := by rw [hs_sq, hc_eq]; ring
          linarith
        nlinarith
      have hgm_lt_r : c / 2 - s < r := by
        have hprod : (c / 2 - s) * (c / 2 + s) = q := by nlinarith
        have hsq_le : (c / 2 - s) ^ 2 ≤ q := by nlinarith
        have hsq_lt : (c / 2 - s) ^ 2 < r ^ 2 := by linarith
        nlinarith
      refine ⟨by nlinarith, by nlinarith, hgm_pos, by linarith, hgp_lt1, hgm_lt_r⟩

theorem solution_rank_two_stability_factorization :
    StatementRankTwoStabilityFactorization := by
  refine ⟨?_, ?_, ?_⟩
  · intro n J m u n1 v lam hlam hA
    dsimp only
    set A : Matrix (Fin n) (Fin n) ℂ := J - lam • (1 : Matrix (Fin n) (Fin n) ℂ)
    set Mlam : Matrix (Fin n) (Fin n) ℂ := (1 - lam⁻¹ • J)⁻¹
    set Qlam : Matrix (Fin 2) (Fin 2) ℂ :=
      !![dotProduct n1 (Mlam.mulVec m), dotProduct n1 (Mlam.mulVec u);
         dotProduct v (Mlam.mulVec m), dotProduct v (Mlam.mulVec u)]
    let U : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j => ![m i, u i] j
    let V : Matrix (Fin 2) (Fin n) ℂ := Matrix.of fun j i => -(![n1 i, v i] j)
    let D : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B := Matrix.fromBlocks A U V D
    have h1 : B.det = A.det * (D - V * A⁻¹ * U).det := by
      let : Invertible A := Matrix.invertibleOfIsUnitDet A hA
      have hblk := Matrix.det_fromBlocks₁₁ A U V D
      rw [Matrix.invOf_eq_nonsing_inv A] at hblk
      exact hblk
    have h2 : B.det = (A - U * V).det := by
      let : Invertible D := invertibleOne
      have hblk := Matrix.det_fromBlocks₂₂ A U V D
      have hinv : (⅟D : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        change ⅟(1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
        exact invOf_one
      rw [hinv, Matrix.mul_one, show D.det = 1 from Matrix.det_one, one_mul] at hblk
      exact hblk
    have hschur2 : A - U * V =
        (J + Matrix.vecMulVec m n1 + Matrix.vecMulVec u v) -
          lam • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [A, U, V, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.vecMulVec, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hAinv : A⁻¹ = (-lam⁻¹) • Mlam := inv_sub_smul_one J lam hlam hA
    have hschur1 : D - V * A⁻¹ * U = 1 - lam⁻¹ • Qlam := by
      rw [hAinv]
      ext a b
      fin_cases a <;> fin_cases b <;>
      · simp only [D, U, V, Qlam, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct, Matrix.mulVec,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
        simp only [Finset.sum_mul, Finset.mul_sum, neg_mul, mul_neg, neg_neg]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    have hdet2 : (1 - lam⁻¹ • Qlam).det =
        lam⁻¹ ^ 2 * (lam ^ 2 - lam * Qlam.trace + Qlam.det) := by
      simp only [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.reduceEq, ↓reduceIte]
      field_simp [hlam]
      ring
    have hmain :
        ((J + Matrix.vecMulVec m n1 + Matrix.vecMulVec u v) -
            lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
          A.det * lam⁻¹ ^ 2 * (lam ^ 2 - lam * Qlam.trace + Qlam.det) := by
      rw [hschur2] at h2
      rw [hschur1, hdet2] at h1
      rw [← h2, h1, mul_assoc]
    refine ⟨hmain, ?_⟩
    rw [hmain]
    have hfac_ne : A.det * lam⁻¹ ^ 2 ≠ 0 :=
      mul_ne_zero hA.ne_zero (pow_ne_zero 2 (inv_ne_zero hlam))
    rw [mul_eq_zero, or_iff_right hfac_ne]
  · intro lam Delta0 g mPhi2 theta hle
    dsimp only
    have hsq : Real.sqrt (Delta0 - g ^ 2 * mPhi2) ^ 2 = Delta0 - g ^ 2 * mPhi2 :=
      Real.sq_sqrt (by linarith)
    have hcs := Real.cos_sq_add_sin_sq theta
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc g ^ 2 * mPhi2 + (Real.sqrt (Delta0 - g ^ 2 * mPhi2) * Real.cos theta) ^ 2 +
            (Real.sqrt (Delta0 - g ^ 2 * mPhi2) * Real.sin theta) ^ 2
          = g ^ 2 * mPhi2 +
              Real.sqrt (Delta0 - g ^ 2 * mPhi2) ^ 2 *
                (Real.cos theta ^ 2 + Real.sin theta ^ 2) := by ring
        _ = Delta0 := by rw [hsq, hcs]; ring
  · intro lam gamma A Qlg Ql kv hlam hkv
    dsimp only
    have hDQ : (gamma • Ql - Qlg).mulVec kv = (gamma * lam) • kv - Qlg.mulVec kv := by
      rw [Matrix.sub_mulVec, smul_mulVec_eq, hkv, smul_smul]
    have hQt :
        rankTwoQtilde lam gamma A Qlg Ql kv =
          lam⁻¹ • (Qlg + A • Matrix.vecMulVec ((gamma * lam) • kv - Qlg.mulVec kv) kv) := by
      unfold rankTwoQtilde
      rw [hDQ]
    rw [hQt]
    simp only [Matrix.trace, Matrix.diag, Matrix.det_fin_two, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hlam]
    ring

theorem solution_published_errata_audit :
    StatementPublishedErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g N hg hN
    have hN_ne : N ≠ 0 := ne_of_gt hN
    have hg4_pos : 0 < g ^ 4 := by positivity
    have hg4_ne : g ^ 4 ≠ 0 := ne_of_gt hg4_pos
    unfold varMJTJmExact varMJTJmPrintedL1298
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hN_ne]; ring
    · field_simp [hN_ne]; ring
    · field_simp [hN_ne]; ring
    · have hdiff : (4 * g ^ 4 / N + 4 * g ^ 4 / N ^ 2) - 2 * g ^ 4 / N =
          2 * g ^ 4 / N + 4 * g ^ 4 / N ^ 2 := by ring
      have hpos : 0 < 2 * g ^ 4 / N + 4 * g ^ 4 / N ^ 2 := by positivity
      linarith
    · field_simp [hN_ne, hg4_ne]; ring
  · intro sigmaN rho hsn
    unfold varNPrintedL1502 varNCorrected
    refine ⟨by ring, by ring, ?_⟩
    intro hr0 hr1 heq
    have hmul : sigmaN ^ 2 * rho * (rho - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · rcases mul_eq_zero.mp h1 with hsn2 | hr
      · exact hsn (sq_eq_zero_iff.mp hsn2)
      · exact hr0 hr
    · exact hr1 (sub_eq_zero.mp h2)
  · intro sigmaN hsn
    have hsn_ne : sigmaN ≠ 0 := ne_of_gt hsn
    unfold varNPrintedL1502 varNCorrected corrNPrintedL1502
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
    have hcorr_half : (1 / 2 : ℝ) / Real.sqrt (1 - 1 / 2 + (1 / 2) ^ 2) = 1 / Real.sqrt 3 := by
      have harg : (1 - 1 / 2 + (1 / 2) ^ 2 : ℝ) = 3 / 4 := by norm_num
      rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp [hsqrt3_ne]
    refine ⟨by ring, by ring, hcorr_half, ?_, ?_⟩
    · rw [hcorr_half]
      intro heq
      have h2 : Real.sqrt 3 = 2 := by
        field_simp [hsqrt3_ne] at heq
        linarith
      have hsq : Real.sqrt 3 ^ 2 = 4 := by rw [h2]; norm_num
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
      norm_num at hsq
    · intro rho _ _
      have hvar : sigmaN ^ 2 * (1 - rho ^ 2) + sigmaN ^ 2 * rho ^ 2 = sigmaN ^ 2 := by ring
      rw [hvar, Real.sqrt_sq (le_of_lt hsn)]
      field_simp [hsn_ne]
  · intro heq
    set B : Matrix (Fin 1) (Fin 1) ℂ := (0 : Matrix (Fin 1) (Fin 1) ℂ) - (2 : ℂ) • 1
    have hBdet : B.det = -2 := by
      dsimp only [B]
      rw [Matrix.det_fin_one]
      simp
    have hBunit : IsUnit B.det := by
      rw [hBdet]
      exact Ne.isUnit (by norm_num)
    have hBinv : B⁻¹ = (-(1 / 2 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      have hmul : B * ((-(1 / 2 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [B, Matrix.mul_apply]
      calc B⁻¹ = B⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = B⁻¹ * (B * ((-(1 / 2 : ℂ)) • 1)) := by rw [hmul]
        _ = (B⁻¹ * B) * ((-(1 / 2 : ℂ)) • 1) := by rw [Matrix.mul_assoc]
        _ = (-(1 / 2 : ℂ)) • 1 := by rw [Matrix.nonsing_inv_mul _ hBunit, Matrix.one_mul]
    change B.det = (1 + dotProduct (![1] : Fin 1 → ℂ) (B⁻¹.mulVec (![1] : Fin 1 → ℂ))) * B.det at heq
    rw [hBdet, hBinv] at heq
    simp [Matrix.mulVec, dotProduct] at heq
  · intro n J R' m v gamma hunit
    have hrew : ((J + Matrix.vecMulVec m v) * R') - gamma • (1 : Matrix (Fin n) (Fin n) ℂ) =
        (J * R' - gamma • (1 : Matrix (Fin n) (Fin n) ℂ)) +
          Matrix.vecMulVec m (R'.transpose.mulVec v) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec,
        Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.one_apply]
      rw [Finset.mul_sum]
      have hsum :
          ∑ k : Fin n, (J i k + m i * v k) * R' k j =
            (∑ k : Fin n, J i k * R' k j) + ∑ k : Fin n, m i * (R' k j * v k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsum]
      ring
    rw [hrew]
    exact det_add_vecMulVec (J * R' - gamma • 1) m (R'.transpose.mulVec v) hunit

end BioProblems.CorrelatedLowRankRNNDynamics
