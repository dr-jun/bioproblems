import BioProblems.Statements.DoublePhosphorylationHopf

/-!
# Proofs for On the Existence of Hopf Bifurcations in the Sequential and Distributive Double Phosphorylation Cycle

Complete machine-verified Lean 4 proofs for Carsten Conradi, Elisenda Feliu, and Maya Mincheva
(2020), *Mathematical Biosciences and Engineering* 17(1):494-513, `arXiv:1905.08129`.

Highlights:
- Elementary algebraic proof of Proposition 1 (`prop:yang`) and Theorem 1 (`thm:hopf`) for `s = 4`,
  plus Definition 1 (L415) missing-`\det` erratum repair (`\det H_4 = a_4 \det H_3`, `\det H_6 = a_6 \det H_5`).
- Full proof of Proposition 2 (`prop:correspondence`) and rate-scaling invariance.
- Exact unimodular `7 x 7 -> 4 x 4` block-triangular characteristic-polynomial factorizations for
  all four two-intermediate networks `\mathcal{N}_1`-`\mathcal{N}_4`.
- Maple-free elementary positive-certificate proof of Proposition 3 (`lem:no-hopf-N1`: `a_4 >= 0 -> \det H_3 > 0`)
  and Theorem 2 (`thm:main`) for `\mathcal{N}_1`-`\mathcal{N}_4` via exact splits `2 H_3 = a_3 P_1 + a_1 P_2`.
- Formal refutation and repair of the published Section 6 `E_f^T` erratum (L1206-L1212) and
  IVT proof of a strictly positive real eigenvalue at the Errami et al. candidate Hopf point (L1232-L1264).
-/

namespace BioProblems.DoublePhosphorylationHopf

/-! ### Private Matrix & Determinant Helpers -/

private lemma det_row_zero_single {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h0 : ∀ j : Fin (n + 1), j ≠ 0 → M 0 j = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp [Fin.succAbove_zero]
  · intro j _ hj
    rw [h0 j hj]
    simp
  · intro h
    exact absurd (Finset.mem_univ 0) h

private lemma det_last_row_single {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hlast : ∀ j : Fin (n + 1), j ≠ Fin.last n → M (Fin.last n) j = 0) :
    M.det = M (Fin.last n) (Fin.last n) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · simp [Fin.succAbove_last]
  · intro j _ hj
    rw [hlast j hj]
    simp
  · intro h
    exact absurd (Finset.mem_univ (Fin.last n)) h

private lemma det_block_lower_7x7 (J Q P : Matrix (Fin 7) (Fin 7) ℝ)
    (Jred : Matrix (Fin 4) (Fin 4) ℝ)
    (hQP : Q * P = 1)
    (htop : ∀ i : Fin 3, ∀ j : Fin 7, (Q * J * P) (Fin.castAdd 4 i) j = 0)
    (hbot : ∀ i j : Fin 4, (Q * J * P) (Fin.natAdd 3 i) (Fin.natAdd 3 j) = Jred i j)
    (z : ℝ) :
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J).det =
      z ^ 3 * (z • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Jred).det := by
  have hdetQP : Q.det * P.det = 1 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_one]
  set A : Matrix (Fin 7) (Fin 7) ℝ := z • 1 - J
  set M : Matrix (Fin 7) (Fin 7) ℝ := z • 1 - Q * J * P
  have hsim : M = Q * A * P := by
    dsimp only [M, A]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]
  have hdet_eq : A.det = M.det := by
    rw [hsim, Matrix.det_mul, Matrix.det_mul]
    calc A.det = (Q.det * P.det) * A.det := by rw [hdetQP, one_mul]
      _ = Q.det * A.det * P.det := by ring
  rw [hdet_eq]
  have hM0 : M 0 0 = z := by
    have h00 := htop 0 0
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    change z - (Q * J * P) (Fin.castAdd 4 0) 0 = z
    rw [h00, sub_zero]
  have hM0j : ∀ j : Fin 7, j ≠ 0 → M 0 j = 0 := by
    intro j hj
    have h0j := htop 0 j
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj),
      smul_eq_mul, mul_zero]
    change 0 - (Q * J * P) (Fin.castAdd 4 0) j = 0
    rw [h0j, sub_zero]
  rw [det_row_zero_single M hM0j, hM0]
  set M1 : Matrix (Fin 6) (Fin 6) ℝ := M.submatrix Fin.succ Fin.succ
  have hM10 : M1 0 0 = z := by
    have h11 := htop 1 1
    simp only [M1, M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    change z - (Q * J * P) (Fin.castAdd 4 1) 1 = z
    rw [h11, sub_zero]
  have hM10j : ∀ j : Fin 6, j ≠ 0 → M1 0 j = 0 := by
    intro j hj
    have h1j := htop 1 j.succ
    have hne : (0 : Fin 6).succ ≠ j.succ := fun h => hj (Fin.succ_injective _ h).symm
    simp only [M1, M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_eq_mul, mul_zero]
    change 0 - (Q * J * P) (Fin.castAdd 4 1) j.succ = 0
    rw [h1j, sub_zero]
  rw [det_row_zero_single M1 hM10j, hM10]
  set M2 : Matrix (Fin 5) (Fin 5) ℝ := M1.submatrix Fin.succ Fin.succ
  have hM20 : M2 0 0 = z := by
    have h22 := htop 2 2
    simp only [M2, M1, M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    change z - (Q * J * P) (Fin.castAdd 4 2) 2 = z
    rw [h22, sub_zero]
  have hM20j : ∀ j : Fin 5, j ≠ 0 → M2 0 j = 0 := by
    intro j hj
    have h2j := htop 2 j.succ.succ
    have hne : ((0 : Fin 5).succ.succ) ≠ j.succ.succ :=
      fun h => hj (Fin.succ_injective _ (Fin.succ_injective _ h)).symm
    simp only [M2, M1, M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_eq_mul, mul_zero]
    change 0 - (Q * J * P) (Fin.castAdd 4 2) j.succ.succ = 0
    rw [h2j, sub_zero]
  rw [det_row_zero_single M2 hM20j, hM20]
  have hM3 : M2.submatrix Fin.succ Fin.succ = z • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Jred := by
    ext i j
    have hij := hbot i j
    have hidx : ∀ k : Fin 4, k.succ.succ.succ = Fin.natAdd 3 k := by
      intro k; ext; simp [Fin.natAdd]; omega
    simp only [M2, M1, M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      hidx i, hidx j, hij]
    by_cases heq : i = j
    · subst heq; simp
    · have heq' : Fin.natAdd 3 i ≠ Fin.natAdd 3 j := by
        intro h; apply heq; ext; have := congrArg Fin.val h; simp [Fin.natAdd] at this; exact this
      simp [Matrix.one_apply_ne heq, Matrix.one_apply_ne heq']
  rw [hM3]
  ring

private lemma det_fin_four_expand (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
               A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
               A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
               A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
               A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
               A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
               A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
               A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
               A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove_zero]
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [h10, h11, h12, h20, h21, h22, h30, h31, h32, h3v, hs2]
  ring

private lemma det_fin_four_of
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℝ) :
    (!![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33] :
      Matrix (Fin 4) (Fin 4) ℝ).det =
      a00 * (a11 * a22 * a33 - a11 * a23 * a32 - a12 * a21 * a33 + a12 * a23 * a31 +
             a13 * a21 * a32 - a13 * a22 * a31) -
      a01 * (a10 * a22 * a33 - a10 * a23 * a32 - a12 * a20 * a33 + a12 * a23 * a30 +
             a13 * a20 * a32 - a13 * a22 * a30) +
      a02 * (a10 * a21 * a33 - a10 * a23 * a31 - a11 * a20 * a33 + a11 * a23 * a30 +
             a13 * a20 * a31 - a13 * a21 * a30) -
      a03 * (a10 * a21 * a32 - a10 * a22 * a31 - a11 * a20 * a32 + a11 * a22 * a30 +
             a12 * a20 * a31 - a12 * a21 * a30) := by
  rw [det_fin_four_expand]
  rfl

private lemma convexJacobian_apply {n r l : ℕ} (N : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (E : Matrix (Fin r) (Fin l) ℝ)
    (h : Fin n → ℝ) (lam : Fin l → ℝ) (i j : Fin n) :
    convexJacobian N Y E h lam i j =
      (∑ k : Fin r, N i k * (E.mulVec lam k) * (Y j k : ℝ)) * h j := by
  unfold convexJacobian
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply]

/-! ### Theorem 1: Hurwitz Hopf Criterion, Def 1 L415 Erratum, and Convex Parameterization -/

theorem solution_hurwitz_hopf_criterion_and_convex_param :
    StatementHurwitzHopfCriterionAndConvexParam := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a1) det H_3 and det H_4 = a_4 * det H_3 (Def 1 L415 repair)
    intro a1 a2 a3 a4
    constructor
    · unfold hurwitzMat3 hurwitzDet3
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val]
      ring
    · have hlast : ∀ j : Fin 4, j ≠ Fin.last 3 → hurwitzMat4 a1 a2 a3 a4 (Fin.last 3) j = 0 := by
        intro j hj
        fin_cases j
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hj
      rw [det_last_row_single (hurwitzMat4 a1 a2 a3 a4) hlast]
      have hsub : (hurwitzMat4 a1 a2 a3 a4).submatrix Fin.castSucc Fin.castSucc =
          hurwitzMat3 a1 a2 a3 a4 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hsub]
      rfl
  · -- (a2) det H_6 = a_6 * det H_5 (Def 1 L415 repair for s = 6)
    intro a1 a2 a3 a4 a5 a6
    have hlast : ∀ j : Fin 6, j ≠ Fin.last 5 →
        hurwitzMat6 a1 a2 a3 a4 a5 a6 (Fin.last 5) j = 0 := by
      intro j hj
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hj
    rw [det_last_row_single (hurwitzMat6 a1 a2 a3 a4 a5 a6) hlast]
    have hsub : (hurwitzMat6 a1 a2 a3 a4 a5 a6).submatrix Fin.castSucc Fin.castSucc =
        hurwitzMat5 a1 a2 a3 a4 a5 a6 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub]
    rfl
  · -- (b) Proposition 1 & Theorem 1 for s = 4
    intro a1 a2 a3 a4 hH1 hH2
    unfold hurwitzDet1 at hH1
    unfold hurwitzDet2 at hH2
    have hre_im : ∀ ω : ℝ,
        monicQuarticC a1 a2 a3 a4 ((ω : ℂ) * Complex.I) =
          (((ω ^ 4 - a2 * ω ^ 2 + a4 : ℝ) : ℂ) +
           ((ω * (a3 - a1 * ω ^ 2) : ℝ) : ℂ) * Complex.I) := by
      intro ω
      unfold monicQuarticC
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [hI2]; ring
      have hI4 : Complex.I ^ 4 = 1 := by
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hI2]; norm_num
      push_cast
      linear_combination (ω : ℂ) ^ 4 * hI4 + (a1 : ℂ) * (ω : ℂ) ^ 3 * hI3 +
        (a2 : ℂ) * (ω : ℂ) ^ 2 * hI2
    constructor
    · constructor
      · rintro ⟨ω, hω, hroot⟩
        rw [hre_im ω] at hroot
        have hre : ω ^ 4 - a2 * ω ^ 2 + a4 = 0 := by
          have := congrArg Complex.re hroot
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, Complex.zero_re] at this
          linarith
        have him : ω * (a3 - a1 * ω ^ 2) = 0 := by
          have := congrArg Complex.im hroot
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.ofReal_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
            Complex.zero_im] at this
          exact this
        have ha3 : a3 = a1 * ω ^ 2 := by
          have h0 : a3 - a1 * ω ^ 2 = 0 := (mul_eq_zero.mp him).resolve_left hω
          linarith
        have hH3 : hurwitzDet3 a1 a2 a3 a4 = 0 := by
          unfold hurwitzDet3
          rw [ha3]
          nlinarith
        have ha4 : 0 < a4 := by
          have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
          have hprod : a1 * a4 = ω ^ 2 * (a1 * a2 - a3) := by
            rw [ha3]; nlinarith
          have hpos : 0 < a1 * a4 := by rw [hprod]; positivity
          exact pos_of_mul_pos_right hpos (le_of_lt hH1)
        exact ⟨hH3, ha4⟩
      · rintro ⟨hH3, ha4⟩
        unfold hurwitzDet3 at hH3
        have ha3_pos : 0 < a3 := by
          have hprod : a3 * (a1 * a2 - a3) = a1 ^ 2 * a4 := by linarith
          have hpos : 0 < a3 * (a1 * a2 - a3) := by rw [hprod]; positivity
          exact pos_of_mul_pos_left hpos (le_of_lt hH2)
        have hdiv_pos : 0 < a3 / a1 := div_pos ha3_pos hH1
        refine ⟨Real.sqrt (a3 / a1), ne_of_gt (Real.sqrt_pos.mpr hdiv_pos), ?_⟩
        rw [hre_im]
        have hsq : Real.sqrt (a3 / a1) ^ 2 = a3 / a1 := Real.sq_sqrt (le_of_lt hdiv_pos)
        have ha1ne : a1 ≠ 0 := ne_of_gt hH1
        have hre0 : Real.sqrt (a3 / a1) ^ 4 - a2 * Real.sqrt (a3 / a1) ^ 2 + a4 = 0 := by
          have hpow4 : Real.sqrt (a3 / a1) ^ 4 = (a3 / a1) ^ 2 := by
            calc Real.sqrt (a3 / a1) ^ 4 = (Real.sqrt (a3 / a1) ^ 2) ^ 2 := by ring
              _ = (a3 / a1) ^ 2 := by rw [hsq]
          rw [hpow4, hsq]
          field_simp [ha1ne]
          linarith
        have him0 : Real.sqrt (a3 / a1) * (a3 - a1 * Real.sqrt (a3 / a1) ^ 2) = 0 := by
          rw [hsq]
          field_simp [ha1ne]
          ring
        rw [hre0, him0]
        simp
    · intro hH3 ha4
      unfold hurwitzDet3 at hH3
      have ha3_nonpos : a3 ≤ 0 := by
        have hprod : a3 * (a1 * a2 - a3) = a1 ^ 2 * a4 := by linarith
        have hle : a3 * (a1 * a2 - a3) ≤ 0 := by
          rw [hprod]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a1) ha4
        by_contra hgt
        push Not at hgt
        have : 0 < a3 * (a1 * a2 - a3) := mul_pos hgt hH2
        linarith
      have hdiv_nonneg : 0 ≤ -a3 / a1 := div_nonneg (by linarith) (le_of_lt hH1)
      refine ⟨Real.sqrt (-a3 / a1), Real.sqrt_nonneg _, ?_, ?_⟩
      · unfold monicQuarticR
        have hsq : Real.sqrt (-a3 / a1) ^ 2 = -a3 / a1 := Real.sq_sqrt hdiv_nonneg
        have hpow3 : Real.sqrt (-a3 / a1) ^ 3 = (-a3 / a1) * Real.sqrt (-a3 / a1) := by
          calc Real.sqrt (-a3 / a1) ^ 3 = Real.sqrt (-a3 / a1) ^ 2 * Real.sqrt (-a3 / a1) := by ring
            _ = (-a3 / a1) * Real.sqrt (-a3 / a1) := by rw [hsq]
        have hpow4 : Real.sqrt (-a3 / a1) ^ 4 = (-a3 / a1) ^ 2 := by
          calc Real.sqrt (-a3 / a1) ^ 4 = (Real.sqrt (-a3 / a1) ^ 2) ^ 2 := by ring
            _ = (-a3 / a1) ^ 2 := by rw [hsq]
        have ha1ne : a1 ≠ 0 := ne_of_gt hH1
        rw [hpow4, hpow3, hsq]
        field_simp [ha1ne]
        linarith
      · unfold monicQuarticR
        have hsq : Real.sqrt (-a3 / a1) ^ 2 = -a3 / a1 := Real.sq_sqrt hdiv_nonneg
        have hpow3 : (-Real.sqrt (-a3 / a1)) ^ 3 = -((-a3 / a1) * Real.sqrt (-a3 / a1)) := by
          calc (-Real.sqrt (-a3 / a1)) ^ 3
              = -(Real.sqrt (-a3 / a1) ^ 2 * Real.sqrt (-a3 / a1)) := by ring
            _ = -((-a3 / a1) * Real.sqrt (-a3 / a1)) := by rw [hsq]
        have hpow4 : (-Real.sqrt (-a3 / a1)) ^ 4 = (-a3 / a1) ^ 2 := by
          calc (-Real.sqrt (-a3 / a1)) ^ 4 = (Real.sqrt (-a3 / a1) ^ 2) ^ 2 := by ring
            _ = (-a3 / a1) ^ 2 := by rw [hsq]
        have hsqn : (-Real.sqrt (-a3 / a1)) ^ 2 = -a3 / a1 := by
          rw [neg_sq, hsq]
        have ha1ne : a1 ≠ 0 := ne_of_gt hH1
        rw [hpow4, hpow3, hsqn]
        field_simp [ha1ne]
        linarith
  · -- (c1) Proposition 2 (convex parameterization correspondence)
    intro n r l N Y E h lam hNE hh hElam
    dsimp only
    have hxPos : ∀ i, 0 < (h i)⁻¹ := fun i => inv_pos.mpr (hh i)
    have hmonPos : ∀ j, 0 < monomialVec Y h j := fun j =>
      Finset.prod_pos fun i _ => pow_pos (hh i) _
    have hkPos : ∀ j, 0 < monomialVec Y h j * E.mulVec lam j := fun j =>
      mul_pos (hmonPos j) (hElam j)
    have hrate : massActionRate Y (fun j => monomialVec Y h j * E.mulVec lam j)
        (fun i => (h i)⁻¹) = E.mulVec lam := by
      funext j
      unfold massActionRate monomialVec
      have hprod : (∏ i : Fin n, h i ^ Y i j) * (∏ i : Fin n, (h i)⁻¹ ^ Y i j) = 1 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro i _
        rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt (hh i)), one_pow]
      calc (∏ i : Fin n, h i ^ Y i j) * E.mulVec lam j * (∏ i : Fin n, (h i)⁻¹ ^ Y i j)
          = ((∏ i : Fin n, h i ^ Y i j) * (∏ i : Fin n, (h i)⁻¹ ^ Y i j)) * E.mulVec lam j := by ring
        _ = 1 * E.mulVec lam j := by rw [hprod]
        _ = E.mulVec lam j := one_mul _
    refine ⟨hxPos, hkPos, hrate, ?_, ?_⟩
    · rw [hrate, Matrix.mulVec_mulVec, hNE, Matrix.zero_mulVec]
    · unfold massActionJacobian convexJacobian
      rw [hrate]
      have hinv : (fun i => ((h i)⁻¹)⁻¹) = h := by funext i; exact inv_inv (h i)
      rw [hinv]
  · -- (c2) Rate-scaling invariance J(h, α λ) = α • J(h, λ)
    intro n r l N Y E h lam α
    unfold convexJacobian
    have hmv : E.mulVec (fun i => α * lam i) = α • E.mulVec lam := by
      change E.mulVec (α • lam) = α • E.mulVec lam
      exact Matrix.mulVec_smul E α lam
    rw [hmv, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

/-! ### Theorem 2: Stoichiometry, Conservation Laws, Convex Jacobians, and 7x7 -> 4x4 Reductions -/

private lemma convexJacobian_N1_eq (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) :
    convexJacobian N1 Y1 E1 ![h1, h2, h3, h4, h5, h6, h7] ![1, lam] =
      J1Printed h1 h2 h3 h4 h5 h6 h7 lam := by
  ext i j; rw [convexJacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [N1, Y1, E1, J1Printed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] <;>
    ring

private lemma convexJacobian_N2_eq (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) :
    convexJacobian N2 Y2 E2 ![h1, h2, h3, h4, h5, h6, h7] ![1, lam] =
      J2Printed h1 h2 h3 h4 h5 h6 h7 lam := by
  ext i j; rw [convexJacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [N2, Y2, E2, J2Printed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] <;>
    ring

private lemma convexJacobian_N3_eq (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) :
    convexJacobian N3 Y3 E3 ![h1, h2, h3, h4, h5, h6, h7] ![1, lam] =
      J3Printed h1 h2 h3 h4 h5 h6 h7 lam := by
  ext i j; rw [convexJacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [N3, Y3, E3, J3Printed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] <;>
    ring

private lemma convexJacobian_N4_eq (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) :
    convexJacobian N4 Y4 E4 ![h1, h2, h3, h4, h5, h6, h7] ![1, lam] =
      J4Printed h1 h2 h3 h4 h5 h6 h7 lam := by
  ext i j; rw [convexJacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [N4, Y4, E4, J4Printed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] <;>
    ring

private lemma Q124_P124_inv : Q124 * P124 = 1 ∧ P124 * Q124 = 1 := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, Matrix.mul_apply, Fin.sum_univ_seven])

private lemma Q3_P3_inv : Q3 * P3 = 1 ∧ P3 * Q3 = 1 := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q3, P3, Matrix.mul_apply, Fin.sum_univ_seven])

private lemma charpoly_N1_eq (h1 h2 h3 h4 h5 h6 h7 lam z : ℝ) :
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J1Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) (a4N1 h1 h2 h3 h4 h5 h6 h7 lam) z := by
  rw [det_block_lower_7x7 (J1Printed h1 h2 h3 h4 h5 h6 h7 lam) Q124 P124
    (J1Red h1 h2 h3 h4 h5 h6 h7 lam) Q124_P124_inv.1]
  · congr 1
    have hz : z • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J1Red h1 h2 h3 h4 h5 h6 h7 lam =
        !![z - (-h4 * lam - h4), 0, -(h1 * lam + h6), -(h2 + h7 * lam);
           -(h4 * lam), z - (-h5 * lam), h1 * lam, -(h2 * lam);
           h3, h3, z - (-h1 - h3 - h6), h3;
           0, -(h5 * lam), 0, z - (-h2 * lam - h7 * lam)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J1Red]
    rw [hz, det_fin_four_of]
    unfold monicQuarticR a1N1 a2N1 a3N1 a4N1 c0N1
    ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, J1Printed, Matrix.mul_apply, Fin.sum_univ_seven, Fin.castAdd]
    ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, J1Printed, J1Red, Matrix.mul_apply, Fin.sum_univ_seven, Fin.natAdd] <;> ring

private lemma charpoly_N2_eq (h1 h2 h3 h4 h5 h6 h7 lam z : ℝ) :
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J2Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) z := by
  rw [det_block_lower_7x7 (J2Printed h1 h2 h3 h4 h5 h6 h7 lam) Q124 P124
    (J2Red h1 h2 h3 h4 h5 h6 h7 lam) Q124_P124_inv.1]
  · congr 1
    have hz : z • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J2Red h1 h2 h3 h4 h5 h6 h7 lam =
        !![z - (-h4 * lam - h4), -(h5 * lam), -(h1 * lam + h6), -(-h2 * lam + h2);
           -(h4 * lam), z - (-h5 * lam), h1 * lam, -(h2 * lam);
           h3, h3, z - (-h1 - h3 - h6), h3;
           -h4, 0, 0, z - (-h2 - h7)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J2Red]
    rw [hz, det_fin_four_of]
    unfold monicQuarticR a1N2 a2N2 a3N2 a4N2
    ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, J2Printed, Matrix.mul_apply, Fin.sum_univ_seven, Fin.castAdd] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, J2Printed, J2Red, Matrix.mul_apply, Fin.sum_univ_seven, Fin.natAdd] <;> ring

private lemma charpoly_N3_eq (h1 h2 h3 h4 h5 h6 h7 lam z : ℝ) :
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J3Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) z := by
  rw [det_block_lower_7x7 (J3Printed h1 h2 h3 h4 h5 h6 h7 lam) Q3 P3
    (J3Red h1 h2 h3 h4 h5 h6 h7 lam) Q3_P3_inv.1]
  · congr 1
    have hz : z • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J3Red h1 h2 h3 h4 h5 h6 h7 lam =
        !![z - (-h4 * lam - h4), -(h5 * lam), -(h1 * lam + h6), -(h1 * lam);
           0, z - (-h5 * lam), 0, -(h7 * lam);
           h3, h3, z - (-h1 - h3 - h6), -(-h1 - h3);
           -(h4 * lam), 0, h1 * lam, z - (-h1 * lam - h7 * lam)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J3Red]
    rw [hz, det_fin_four_of]
    unfold monicQuarticR a1N3 a2N3 a3N3 a4N3
    ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q3, P3, J3Printed, Matrix.mul_apply, Fin.sum_univ_seven, Fin.castAdd] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q3, P3, J3Printed, J3Red, Matrix.mul_apply, Fin.sum_univ_seven, Fin.natAdd] <;> ring

private lemma charpoly_N4_eq (h1 h2 h3 h4 h5 h6 h7 lam z : ℝ) :
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J4Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) z := by
  rw [det_block_lower_7x7 (J4Printed h1 h2 h3 h4 h5 h6 h7 lam) Q124 P124
    (J4Red h1 h2 h3 h4 h5 h6 h7 lam) Q124_P124_inv.1]
  · congr 1
    have hz : z • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J4Red h1 h2 h3 h4 h5 h6 h7 lam =
        !![z - (-h3 - h4 * lam - h4), -(-h3 + h5 * lam), -(h1 * lam - h1 - h3), -(-h2 * lam + h2 - h3);
           0, z - (-h5 * lam), -(h6 * lam), -(h2 * lam);
           -(h4 * lam), 0, z - (-h1 * lam - h6 * lam), 0;
           -h4, 0, 0, z - (-h2 - h7)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J4Red]
    rw [hz, det_fin_four_of]
    unfold monicQuarticR a1N4 a2N4 a3N4 a4N4
    ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, J4Printed, Matrix.mul_apply, Fin.sum_univ_seven, Fin.castAdd] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q124, P124, J4Printed, J4Red, Matrix.mul_apply, Fin.sum_univ_seven, Fin.natAdd] <;> ring

theorem solution_stoichiometry_conservation_and_jacobians :
    StatementStoichiometryConservationAndJacobians := by
  have hNE1 : N1 * E1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N1, E1, Matrix.mul_apply, Fin.sum_univ_six]
  have hNE2 : N2 * E2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N2, E2, Matrix.mul_apply, Fin.sum_univ_six]
  have hNE3 : N3 * E3 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N3, E3, Matrix.mul_apply, Fin.sum_univ_six]
  have hNE4 : N4 * E4 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N4, E4, Matrix.mul_apply, Fin.sum_univ_six]
  have hWN1 : W124 * N1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W124, N1, Matrix.mul_apply, Fin.sum_univ_seven]
  have hWN2 : W124 * N2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W124, N2, Matrix.mul_apply, Fin.sum_univ_seven]
  have hWN3 : W3 * N3 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W3, N3, Matrix.mul_apply, Fin.sum_univ_seven]
  have hWN4 : W124 * N4 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W124, N4, Matrix.mul_apply, Fin.sum_univ_seven]
  refine ⟨⟨hNE1, hNE2, hNE3, hNE4⟩, ⟨hWN1, hWN2, hWN3, hWN4⟩,
    ⟨Q124_P124_inv.1, Q124_P124_inv.2, Q3_P3_inv.1, Q3_P3_inv.2⟩, ?_⟩
  intro h1 h2 h3 h4 h5 h6 h7 lam z
  exact ⟨convexJacobian_N1_eq h1 h2 h3 h4 h5 h6 h7 lam,
         convexJacobian_N2_eq h1 h2 h3 h4 h5 h6 h7 lam,
         convexJacobian_N3_eq h1 h2 h3 h4 h5 h6 h7 lam,
         convexJacobian_N4_eq h1 h2 h3 h4 h5 h6 h7 lam,
         charpoly_N1_eq h1 h2 h3 h4 h5 h6 h7 lam z,
         charpoly_N2_eq h1 h2 h3 h4 h5 h6 h7 lam z,
         charpoly_N3_eq h1 h2 h3 h4 h5 h6 h7 lam z,
         charpoly_N4_eq h1 h2 h3 h4 h5 h6 h7 lam z⟩

/-! ### Private Positive-Certificate Lemmas for N_1, N_2, N_3, N_4 -/

private lemma N1_P1_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    0 < a1N1 h1 h2 h3 h4 h5 h6 h7 lam * a2N1 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a3N1 h1 h2 h3 h4 h5 h6 h7 lam := by
  set p0 := h4 ^ 2 * (h3 + h1 + h6) + h4 * (h3 ^ 2 + h3 * (h1 * 2 + h6 * 3) + h1 ^ 2 + h1 * h6 * 2 + h6 ^ 2) +
    h3 ^ 2 * h6 + h3 * (h1 * h6 + h6 ^ 2)
  set p1 := h4 ^ 2 * (h3 * 2 + h5 + h1 * 2 + h2 + h6 * 2 + h7) +
    h4 * (h3 ^ 2 + h3 * (h5 + h1 * 4 + h2 + h6 + h7) + h5 * (h1 + h6) + h1 ^ 2 +
      h1 * (h2 + h6 * 2 + h7) + h2 * h6 + h6 ^ 2 + h6 * h7) +
    h3 ^ 2 * (h5 + h2 + h7) + h3 * (h5 * (h1 * 2 + h6) + h1 * (h2 * 2 + h7 * 2) + h2 * h6 + h6 * h7) +
    h5 * (h1 ^ 2 + h1 * h6 * 2 + h6 ^ 2) + h1 ^ 2 * (h2 + h7) + h1 * (h2 * h6 * 2 + h6 * h7 * 2) +
    h2 * h6 ^ 2 + h6 ^ 2 * h7
  set p2 := h4 ^ 2 * (h3 + h5 * 2 + h1 + h2 * 2 + h6 + h7 * 2) +
    h4 * (h3 * (h5 + h2 + h7) + h5 ^ 2 + h5 * (h1 + h2 * 4 + h6 + h7) + h1 * (h2 + h7) +
      h2 ^ 2 + h2 * (h6 + h7 * 2) + h6 * h7 + h7 ^ 2) +
    h3 * (h5 ^ 2 + h5 * (h2 * 2 + h7) + h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) +
    h5 ^ 2 * (h1 + h6) + h5 * (h1 * (h2 * 2 + h7) + h2 * h6 * 2 + h6 * h7) +
    h1 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2
  set p3 := h4 ^ 2 * (h5 + h2 + h7) + h4 * (h5 ^ 2 + h5 * (h2 * 2 + h7 * 3) + h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) +
    h5 ^ 2 * h7 + h5 * (h2 * h7 + h7 ^ 2)
  have hid : a1N1 h1 h2 h3 h4 h5 h6 h7 lam * a2N1 h1 h2 h3 h4 h5 h6 h7 lam -
      2 * a3N1 h1 h2 h3 h4 h5 h6 h7 lam = p0 + lam * p1 + lam ^ 2 * p2 + lam ^ 3 * p3 := by
    unfold a1N1 a2N1 a3N1
    dsimp only [p0, p1, p2, p3]
    ring
  rw [hid]
  positivity

private lemma N1_Rem2_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    let QU := (h1 + h3 + h6) * h4 * (lam + 1) + h3 * h6
    let QV := (h2 + h5 + h7) * h4 * (lam + 1) + h5 * h7 * lam
    let U2 := h3 * h4 * lam * (h6 - h1) * QU
    let V2 := h4 * h5 * lam ^ 3 * (h7 - h2) * QV
    let C5 := lam * QU ^ 2 + h3 * h4 * lam ^ 2 * (h1 - h6) * (h1 + h3 + h4 * lam + h4 + h6)
    0 < a2N1 h1 h2 h3 h4 h5 h6 h7 lam * a3N1 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a1N1 h1 h2 h3 h4 h5 h6 h7 lam * a4N1 h1 h2 h3 h4 h5 h6 h7 lam -
        U2 - V2 - h5 * C5 := by
  dsimp only
  set r1 := h4 ^ 2 * (h3 ^ 2 * (h2 + h7) + h3 * (h1 * (h2 * 2 + h7 * 2) + h2 * h6 * 2 + h6 * h7 * 2) +
    h1 ^ 2 * (h2 + h7) + h1 * (h2 * h6 * 2 + h6 * h7 * 2) + h2 * h6 ^ 2 + h6 ^ 2 * h7) +
    h4 * (h3 ^ 2 * (h2 * h6 * 2 + h6 * h7 * 2) + h3 * (h1 * (h2 * h6 * 2 + h6 * h7 * 2) +
      h2 * h6 ^ 2 * 2 + h6 ^ 2 * h7 * 2)) + h3 ^ 2 * (h2 * h6 ^ 2 + h6 ^ 2 * h7)
  set r2 := h4 ^ 2 * (h3 ^ 2 * (h2 * 2 + h7 * 2) +
    h3 * (h5 ^ 2 + h5 * (h2 * 3 + h7) + h1 * (h2 * 5 + h7 * 5) + h2 ^ 2 +
      h2 * (h6 * 3 + h7 * 2) + h6 * h7 * 3 + h7 ^ 2) +
    h5 ^ 2 * (h1 + h6) + h5 * (h1 * (h2 * 3 + h7) + h2 * h6 * 3 + h6 * h7) +
    h1 ^ 2 * (h2 * 2 + h7 * 2) + h1 * (h2 ^ 2 + h2 * (h6 * 4 + h7 * 2) + h6 * h7 * 4 + h7 ^ 2) +
    h2 ^ 2 * h6 + h2 * (h6 ^ 2 * 2 + h6 * h7 * 2) + h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h2 * 4 + h7) + h1 * (h2 + h7) + h2 ^ 2 +
      h2 * (h6 + h7 * 2) + h6 * h7 + h7 ^ 2) +
    h3 * (h5 ^ 2 * (h1 * 2 + h6 * 3) + h5 * (h1 * (h2 * 10 + h7 * 2) + h2 * h6 * 9 + h6 * h7 * 3) +
      h1 ^ 2 * (h2 + h7) + h1 * (h2 ^ 2 * 2 + h2 * (h6 * 2 + h7 * 4) + h6 * h7 * 2 + h7 ^ 2 * 2) +
      h2 ^ 2 * h6 * 3 + h2 * (h6 ^ 2 + h6 * h7 * 6) + h6 ^ 2 * h7 + h6 * h7 ^ 2 * 3) +
    h5 ^ 2 * (h1 ^ 2 + h1 * h6 * 2 + h6 ^ 2) +
    h5 * (h1 ^ 2 * (h2 * 4 + h7) + h1 * (h2 * h6 * 8 + h6 * h7 * 2) + h2 * h6 ^ 2 * 4 + h6 ^ 2 * h7) +
    h1 ^ 2 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h1 * (h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2 * 2) +
    h2 ^ 2 * h6 ^ 2 + h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 ^ 2 * h6 + h5 * (h1 * h2 * 2 + h2 * h6 * 2 + h6 * h7) + h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) +
    h3 * (h5 ^ 2 * (h1 * h6 + h6 ^ 2) + h5 * (h1 ^ 2 * h2 * 2 + h1 * (h2 * h6 * 4 + h6 * h7) +
      h2 * h6 ^ 2 * 2 + h6 ^ 2 * h7) + h1 * (h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) +
      h2 ^ 2 * h6 ^ 2 + h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2)
  set r3 := h4 ^ 2 * (h3 ^ 2 * (h2 + h7) +
    h3 * (h5 ^ 2 * 2 + h5 * (h2 * 5 + h7 * 3) + h1 * (h2 * 3 + h7 * 3) + h2 ^ 2 * 2 +
      h2 * (h6 + h7 * 4) + h6 * h7 + h7 ^ 2 * 2) +
    h5 ^ 2 * (h1 * 2 + h6 * 2) + h5 * (h1 * (h2 * 5 + h7 * 3) + h2 * h6 * 5 + h6 * h7 * 3) +
    h1 ^ 2 * (h2 + h7) + h1 * (h2 ^ 2 * 2 + h2 * (h6 * 2 + h7 * 4) + h6 * h7 * 2 + h7 ^ 2 * 2) +
    h2 ^ 2 * h6 * 2 + h2 * (h6 ^ 2 + h6 * h7 * 4) + h6 ^ 2 * h7 + h6 * h7 ^ 2 * 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h2 * 2 + h7 * 3) + h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) +
    h3 * (h5 ^ 2 * (h1 * 4 + h2 + h6 + h7) +
      h5 * (h1 * (h2 * 10 + h7 * 9) + h2 ^ 2 + h2 * (h6 * 2 + h7 * 2) + h6 * h7 * 3 + h7 ^ 2) +
      h1 * (h2 ^ 2 * 4 + h2 * h7 * 8 + h7 ^ 2 * 4) + h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) +
    h5 ^ 2 * (h1 ^ 2 + h1 * (h2 + h6 * 2 + h7) + h2 * h6 + h6 ^ 2 + h6 * h7) +
    h5 * (h1 ^ 2 * (h2 * 2 + h7 * 3) + h1 * (h2 ^ 2 + h2 * (h6 * 4 + h7 * 2) + h6 * h7 * 6 + h7 ^ 2) +
      h2 ^ 2 * h6 + h2 * (h6 ^ 2 * 2 + h6 * h7 * 2) + h6 ^ 2 * h7 * 3 + h6 * h7 ^ 2) +
    h1 ^ 2 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h1 * (h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2 * 2) +
    h2 ^ 2 * h6 ^ 2 + h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 ^ 2 * h7 + h5 * (h2 * h7 + h7 ^ 2)) +
    h3 * (h5 ^ 2 * (h1 * (h2 * 2 + h7 * 2) + h6 * h7) +
      h5 * (h1 * (h2 ^ 2 * 2 + h2 * h7 * 4 + h7 ^ 2 * 2) + h2 * h6 * h7 + h6 * h7 ^ 2)) +
    h5 ^ 2 * (h1 ^ 2 * h7 + h1 * h6 * h7 * 2 + h6 ^ 2 * h7) +
    h5 * (h1 ^ 2 * (h2 * h7 + h7 ^ 2) + h1 * (h2 * h6 * h7 * 2 + h6 * h7 ^ 2 * 2) + h2 * h6 ^ 2 * h7 + h6 ^ 2 * h7 ^ 2)
  set r4 := h4 ^ 2 * (h3 * (h5 ^ 2 + h5 * (h2 * 2 + h7 * 2) + h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) +
    h5 ^ 2 * (h1 + h6) + h5 * (h1 * (h2 * 2 + h7 * 2) + h2 * h6 * 2 + h6 * h7 * 2) +
    h1 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) +
    h4 * (h3 * (h5 ^ 2 * h7 * 2 + h5 * (h2 * h7 * 2 + h7 ^ 2 * 2)) +
      h5 ^ 2 * (h1 * h7 * 2 + h6 * h7 * 2) + h5 * (h1 * (h2 * h7 * 2 + h7 ^ 2 * 2) +
      h2 * h6 * h7 * 2 + h6 * h7 ^ 2 * 2)) + h3 * h5 ^ 2 * h7 ^ 2 + h5 ^ 2 * (h1 * h7 ^ 2 + h6 * h7 ^ 2)
  have hid :
      a2N1 h1 h2 h3 h4 h5 h6 h7 lam * a3N1 h1 h2 h3 h4 h5 h6 h7 lam -
      2 * a1N1 h1 h2 h3 h4 h5 h6 h7 lam * a4N1 h1 h2 h3 h4 h5 h6 h7 lam -
      h3 * h4 * lam * (h6 - h1) * ((h1 + h3 + h6) * h4 * (lam + 1) + h3 * h6) -
      h4 * h5 * lam ^ 3 * (h7 - h2) * ((h2 + h5 + h7) * h4 * (lam + 1) + h5 * h7 * lam) -
      h5 * (lam * ((h1 + h3 + h6) * h4 * (lam + 1) + h3 * h6) ^ 2 +
            h3 * h4 * lam ^ 2 * (h1 - h6) * (h1 + h3 + h4 * lam + h4 + h6)) =
      lam * r1 + lam ^ 2 * r2 + lam ^ 3 * r3 + lam ^ 4 * r4 := by
    unfold a1N1 a2N1 a3N1 a4N1 c0N1
    dsimp only [r1, r2, r3, r4]
    ring
  rw [hid]
  positivity

private lemma N1_H3_pos_of_h2_le_h7 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam)
    (hc0 : 0 ≤ c0N1 h1 h2 h3 h4 h5 h6 h7) (h27 : h2 ≤ h7) :
    0 < hurwitzDet3 (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) (a4N1 h1 h2 h3 h4 h5 h6 h7 lam) := by
  set a1 := a1N1 h1 h2 h3 h4 h5 h6 h7 lam
  set a2 := a2N1 h1 h2 h3 h4 h5 h6 h7 lam
  set a3 := a3N1 h1 h2 h3 h4 h5 h6 h7 lam
  set a4 := a4N1 h1 h2 h3 h4 h5 h6 h7 lam
  set DU := (h2 + h5 + h7) * h4 + h2 * h5
  set DV := (h1 + h3 + h6) * h4 + h3 * h6
  set QU := (h1 + h3 + h6) * h4 * (lam + 1) + h3 * h6
  set QV := (h2 + h5 + h7) * h4 * (lam + 1) + h5 * h7 * lam
  set U2 := h3 * h4 * lam * (h6 - h1) * QU
  set V2 := h4 * h5 * lam ^ 3 * (h7 - h2) * QV
  set C5 := lam * QU ^ 2 + h3 * h4 * lam ^ 2 * (h1 - h6) * (h1 + h3 + h4 * lam + h4 + h6)
  have ha1_pos : 0 < a1 := by dsimp only [a1, a1N1]; positivity
  have hP1_pos : 0 < a1 * a2 - 2 * a3 := N1_P1_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
  have hRem2_pos : 0 < a2 * a3 - 2 * a1 * a4 - U2 - V2 - h5 * C5 :=
    N1_Rem2_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
  have hV2_nonneg : 0 ≤ V2 := by
    have : 0 ≤ h7 - h2 := sub_nonneg.mpr h27
    dsimp only [V2, QV]
    positivity
  have hc0_eq : c0N1 h1 h2 h3 h4 h5 h6 h7 = (h6 - h1) * h3 * DU + (h7 - h2) * h5 * DV := by
    unfold c0N1; dsimp only [DU, DV]; ring
  have ha3_split : a3 = lam * ((h6 - h1) * h3 * h4 + h5 * DV) + lam ^ 2 * ((h7 - h2) * h4 * h5) +
      (lam * (h1 * h2 * h4 + h1 * h4 * h7 + h2 * h3 * h4 + h2 * h3 * h6 + h2 * h4 * h6 +
              h3 * h4 * h7 + h3 * h6 * h7 + h4 * h6 * h7) +
       lam ^ 2 * (h1 * h2 * h4 + h1 * h4 * h5 + h1 * h4 * h7 + h1 * h5 * h7 + h2 * h3 * h4 +
                  h2 * h4 * h6 + h3 * h4 * h5 + h3 * h4 * h7 + h3 * h5 * h7 + h4 * h5 * h6 +
                  h4 * h6 * h7 + h5 * h6 * h7)) := by
    dsimp only [a3, a3N1, DV]; ring
  have hC5_pos : 0 < C5 := by
    have hC5_eq : C5 = lam * (h1 ^ 2 * h3 * h4 * lam + h1 ^ 2 * h4 ^ 2 * lam ^ 2 + 2 * h1 ^ 2 * h4 ^ 2 * lam +
      h1 ^ 2 * h4 ^ 2 + h1 * h3 ^ 2 * h4 * lam + 3 * h1 * h3 * h4 ^ 2 * lam ^ 2 + 5 * h1 * h3 * h4 ^ 2 * lam +
      2 * h1 * h3 * h4 ^ 2 + 2 * h1 * h3 * h4 * h6 * lam + 2 * h1 * h3 * h4 * h6 + 2 * h1 * h4 ^ 2 * h6 * lam ^ 2 +
      4 * h1 * h4 ^ 2 * h6 * lam + 2 * h1 * h4 ^ 2 * h6 + h3 ^ 2 * h4 ^ 2 * lam ^ 2 + 2 * h3 ^ 2 * h4 ^ 2 * lam +
      h3 ^ 2 * h4 ^ 2 + h3 ^ 2 * h4 * h6 * lam + 2 * h3 ^ 2 * h4 * h6 + h3 ^ 2 * h6 ^ 2 +
      h3 * h4 ^ 2 * h6 * lam ^ 2 + 3 * h3 * h4 ^ 2 * h6 * lam + 2 * h3 * h4 ^ 2 * h6 +
      h3 * h4 * h6 ^ 2 * lam + 2 * h3 * h4 * h6 ^ 2 + h4 ^ 2 * h6 ^ 2 * lam ^ 2 +
      2 * h4 ^ 2 * h6 ^ 2 * lam + h4 ^ 2 * h6 ^ 2) := by
      dsimp only [C5, QU]; ring
    rw [hC5_eq]; positivity
  have hmain : 0 < a3 ∧ 0 < U2 + h5 * C5 := by
    by_cases h16 : h1 ≤ h6
    · have h61 : 0 ≤ h6 - h1 := sub_nonneg.mpr h16
      have h72 : 0 ≤ h7 - h2 := sub_nonneg.mpr h27
      have hU2_nonneg : 0 ≤ U2 := by dsimp only [U2, QU]; positivity
      constructor
      · rw [ha3_split]
        have hterm1 : 0 < (h6 - h1) * h3 * h4 + h5 * DV := by dsimp only [DV]; positivity
        have hterm2 : 0 ≤ (h7 - h2) * h4 * h5 := by positivity
        positivity
      · linarith [mul_pos hh5 hC5_pos]
    · push Not at h16
      have h16pos : 0 < h1 - h6 := sub_pos.mpr h16
      have hDV_pos : 0 < DV := by dsimp only [DV]; positivity
      have hbound : (h1 - h6) * h3 * h4 < h5 * DV := by
        have h1_lt : (h1 - h6) * h3 * h4 * (h2 + h5 + h7) < (h1 - h6) * h3 * DU := by
          have : (h1 - h6) * h3 * DU - (h1 - h6) * h3 * h4 * (h2 + h5 + h7) =
              (h1 - h6) * h3 * h2 * h5 := by dsimp only [DU]; ring
          have hpos : 0 < (h1 - h6) * h3 * h2 * h5 := by positivity
          linarith
        have h2_le : (h1 - h6) * h3 * DU ≤ (h7 - h2) * h5 * DV := by linarith
        have h3_lt : (h7 - h2) * h5 * DV < (h2 + h5 + h7) * h5 * DV := by
          have : (h2 + h5 + h7) * h5 * DV - (h7 - h2) * h5 * DV = (2 * h2 + h5) * h5 * DV := by ring
          have hpos : 0 < (2 * h2 + h5) * h5 * DV := by positivity
          linarith
        have hcomb : (h1 - h6) * h3 * h4 * (h2 + h5 + h7) < h5 * DV * (h2 + h5 + h7) := by
          linarith
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      constructor
      · rw [ha3_split]
        have hterm1 : 0 < (h6 - h1) * h3 * h4 + h5 * DV := by linarith
        have hterm2 : 0 ≤ (h7 - h2) * h4 * h5 := by
          have : 0 ≤ h7 - h2 := sub_nonneg.mpr h27; positivity
        positivity
      · have hQU_pos : 0 < QU := by dsimp only [QU]; positivity
        have hDV_lt_QU : DV < QU := by
          have : QU - DV = lam * (h1 + h3 + h6) * h4 := by dsimp only [QU, DV]; ring
          have hpos : 0 < lam * (h1 + h3 + h6) * h4 := by positivity
          linarith
        have hC5_gt : lam * QU ^ 2 < C5 := by
          have : C5 - lam * QU ^ 2 = h3 * h4 * lam ^ 2 * (h1 - h6) * (h1 + h3 + h4 * lam + h4 + h6) := by
            dsimp only [C5]; ring
          have hpos : 0 < h3 * h4 * lam ^ 2 * (h1 - h6) * (h1 + h3 + h4 * lam + h4 + h6) := by positivity
          linarith
        have h1_lt : (h1 - h6) * h3 * h4 * (lam * QU) < h5 * DV * (lam * QU) :=
          mul_lt_mul_of_pos_right hbound (mul_pos hlam hQU_pos)
        have h2_lt : h5 * DV * (lam * QU) < h5 * (lam * QU ^ 2) := by
          have : h5 * (lam * QU ^ 2) - h5 * DV * (lam * QU) = h5 * lam * QU * (QU - DV) := by ring
          have hpos : 0 < h5 * lam * QU * (QU - DV) := by
            have : 0 < QU - DV := sub_pos.mpr hDV_lt_QU; positivity
          linarith
        have h3_lt : h5 * (lam * QU ^ 2) < h5 * C5 := mul_lt_mul_of_pos_left hC5_gt hh5
        have hU2_neg : -U2 = (h1 - h6) * h3 * h4 * (lam * QU) := by dsimp only [U2]; ring
        linarith
  have hP2_pos : 0 < a2 * a3 - 2 * a1 * a4 := by linarith [hmain.2, hV2_nonneg, hRem2_pos]
  have h2H3 : 2 * hurwitzDet3 a1 a2 a3 a4 = a3 * (a1 * a2 - 2 * a3) + a1 * (a2 * a3 - 2 * a1 * a4) := by
    unfold hurwitzDet3; ring
  have hpos : 0 < a3 * (a1 * a2 - 2 * a3) + a1 * (a2 * a3 - 2 * a1 * a4) :=
    add_pos (mul_pos hmain.1 hP1_pos) (mul_pos ha1_pos hP2_pos)
  linarith

/-! ### Theorem 3: Network N_1 Proposition 3 and Absence of Hopf Bifurcations -/

theorem solution_network_N1_no_hopf_and_symmetry :
    StatementNetworkN1NoHopfAndSymmetry := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a1) c_0 = b_0
    intro h1 h2 h3 h4 h5 h6 h7
    unfold c0N1 b0N1
    ring
  · -- (a2) c_0 at v_1 = z_1 equals 0 (L1030-L1035)
    intro h2 h4 h5 h6 v2 v3 hh2 hh4 hh5 hh6 hv2 hv3
    unfold c0N1 z1N1
    have hden : 2 * h2 * h4 * h5 + 2 * h2 * h4 * v3 + h2 * h5 ^ 2 + h2 * h5 * v3 +
        h4 * h5 ^ 2 + h4 * h5 * v3 + h4 * v2 * v3 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden]
    ring
  · -- (b) Sign-indefiniteness witnesses
    refine ⟨?_, ?_, ?_⟩
    · unfold a4N1 c0N1; norm_num
    · unfold a4N1 c0N1; norm_num
    · unfold hurwitzDet3 a1N1 a2N1 a3N1 a4N1 c0N1; norm_num
  · -- (c) Global Hurwitz positivity, strengthened Proposition 3 (a_4 >= 0 => det H_3 > 0), and Theorem 2
    intro h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
    dsimp only
    have hH1 : 0 < hurwitzDet1 (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) := by
      unfold hurwitzDet1 a1N1; positivity
    have hP1 : 0 < a1N1 h1 h2 h3 h4 h5 h6 h7 lam * a2N1 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a3N1 h1 h2 h3 h4 h5 h6 h7 lam :=
      N1_P1_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
    have hH2 : 0 < hurwitzDet2 (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) := by
      unfold hurwitzDet2
      have ha1a2 : 0 < a1N1 h1 h2 h3 h4 h5 h6 h7 lam * a2N1 h1 h2 h3 h4 h5 h6 h7 lam := by
        unfold a1N1 a2N1; positivity
      linarith
    have hProp3 : 0 ≤ a4N1 h1 h2 h3 h4 h5 h6 h7 lam →
        0 < hurwitzDet3 (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
              (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) (a4N1 h1 h2 h3 h4 h5 h6 h7 lam) := by
      intro ha4
      have hc0 : 0 ≤ c0N1 h1 h2 h3 h4 h5 h6 h7 := by
        unfold a4N1 at ha4
        by_contra hlt
        push Not at hlt
        have : lam ^ 2 * c0N1 h1 h2 h3 h4 h5 h6 h7 < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hlam) hlt
        linarith
      by_cases h27 : h2 ≤ h7
      · exact N1_H3_pos_of_h2_le_h7 h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam hc0 h27
      · push Not at h27
        have h16 : h1 ≤ h6 := by
          by_contra hgt
          push Not at hgt
          have hb0 : c0N1 h1 h2 h3 h4 h5 h6 h7 = b0N1 h1 h2 h3 h4 h5 h6 h7 := by
            unfold c0N1 b0N1; ring
          have ht1 : (h6 - h1) * (h2 + h5 + h7) * h3 * h4 < 0 := by
            nlinarith [mul_pos (by positivity : 0 < (h2 + h5 + h7) * h3 * h4) (sub_pos.mpr hgt)]
          have ht2 : (h7 - h2) * (h1 + h3 + h6) * h4 * h5 < 0 := by
            nlinarith [mul_pos (by positivity : 0 < (h1 + h3 + h6) * h4 * h5) (sub_pos.mpr h27)]
          have ht3 : (h6 * h7 - h1 * h2) * h3 * h5 < 0 := by
            have hprod : h6 * h7 < h1 * h2 := mul_lt_mul'' hgt h27 (le_of_lt hh6) (le_of_lt hh7)
            nlinarith [mul_pos (by positivity : 0 < h3 * h5) (sub_pos.mpr hprod)]
          unfold b0N1 at hb0
          linarith
        -- Apply mirror symmetry (h1, h3, h6, lam) <-> (h2, h5, h7, lam⁻¹)
        have hc0_sym : 0 ≤ c0N1 h2 h1 h5 h4 h3 h7 h6 := by
          have : c0N1 h2 h1 h5 h4 h3 h7 h6 = c0N1 h1 h2 h3 h4 h5 h6 h7 := by unfold c0N1; ring
          rw [this]; exact hc0
        have hsym_pos := N1_H3_pos_of_h2_le_h7 h2 h1 h5 h4 h3 h7 h6 lam⁻¹
          hh2 hh1 hh5 hh4 hh3 hh7 hh6 (inv_pos.mpr hlam) hc0_sym h16
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam
        have hsym_a1 : a1N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹ = a1N1 h1 h2 h3 h4 h5 h6 h7 lam / lam := by
          unfold a1N1; field_simp [hlam_ne]; ring
        have hsym_a2 : a2N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹ = a2N1 h1 h2 h3 h4 h5 h6 h7 lam / lam ^ 2 := by
          unfold a2N1; field_simp [hlam_ne]; ring
        have hsym_a3 : a3N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹ = a3N1 h1 h2 h3 h4 h5 h6 h7 lam / lam ^ 3 := by
          unfold a3N1; field_simp [hlam_ne]; ring
        have hsym_a4 : a4N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹ = a4N1 h1 h2 h3 h4 h5 h6 h7 lam / lam ^ 4 := by
          unfold a4N1 c0N1; field_simp [hlam_ne]; ring
        have hsym_H3 :
            hurwitzDet3 (a1N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹) (a2N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹)
              (a3N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹) (a4N1 h2 h1 h5 h4 h3 h7 h6 lam⁻¹) =
            hurwitzDet3 (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
              (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) (a4N1 h1 h2 h3 h4 h5 h6 h7 lam) / lam ^ 6 := by
          rw [hsym_a1, hsym_a2, hsym_a3, hsym_a4]
          unfold hurwitzDet3
          field_simp [hlam_ne]
        rw [hsym_H3] at hsym_pos
        exact (div_pos_iff_of_pos_right (pow_pos hlam 6)).mp hsym_pos
    refine ⟨hH1, hH2, hProp3, ?_⟩
    intro ω hω hroot
    have hcrit := (solution_hurwitz_hopf_criterion_and_convex_param.2.2.1
      (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
      (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) (a4N1 h1 h2 h3 h4 h5 h6 h7 lam) hH1 hH2).1
    have ⟨hH3z, ha4pos⟩ := hcrit.mp ⟨ω, hω, hroot⟩
    have hH3pos := hProp3 (le_of_lt ha4pos)
    linarith

/-! ### Private Positive-Certificate Lemmas for N_2, N_3, N_4 -/

private lemma N2_P1_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    0 < a1N2 h1 h2 h3 h4 h5 h6 h7 lam * a2N2 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a3N2 h1 h2 h3 h4 h5 h6 h7 lam := by
  set p0 := h4 ^ 2 * (h3 + h1 + h6 + h7) +
    h4 * (h3 ^ 2 + h3 * (h1 * 2 + h2 * 2 + h6 + h7) + h1 ^ 2 + h1 * (h2 * 2 + h6 * 2 + h7) +
      h2 * (h6 * 2 + h7) + h6 ^ 2 + h6 * h7 + h7 ^ 2) +
    h3 ^ 2 * (h2 + h6 + h7) + h3 * (h1 * (h2 * 2 + h6 + h7 * 2) + h2 ^ 2 + h2 * (h6 + h7 * 2) +
      h6 ^ 2 + h6 * h7 + h7 ^ 2) + h1 ^ 2 * (h2 + h7) + h1 * (h2 ^ 2 + h2 * (h6 * 2 + h7 * 2) +
      h6 * h7 * 2 + h7 ^ 2) + h2 ^ 2 * h6 + h2 * (h6 ^ 2 + h6 * h7 * 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2
  set p1 := h4 ^ 2 * (h3 * 2 + h5 + h1 * 2 + h2 * 2 + h6 * 2 + h7 * 2) +
    h4 * (h3 ^ 2 + h3 * (h5 + h1 * 2 + h6 + h7) + h5 * (h1 + h2 * 2 + h6 + h7) + h1 ^ 2 +
      h1 * (h6 * 2 + h7) + h2 ^ 2 * 2 + h2 * h7 * 3 + h6 ^ 2 + h6 * h7 + h7 ^ 2) +
    h3 ^ 2 * h5 + h3 * (h5 * (h1 * 2 + h2 + h6 + h7)) +
    h5 * (h1 ^ 2 + h1 * (h2 + h6 * 2 + h7) + h2 ^ 2 + h2 * (h6 + h7 * 2) + h6 ^ 2 + h6 * h7 + h7 ^ 2)
  set p2 := h4 ^ 2 * (h3 + h5 + h1 + h2 * 2 + h6 + h7) +
    h4 * (h3 * h5 * 2 + h5 ^ 2 + h5 * (h1 * 2 + h2 * 3 + h6 * 2 + h7 * 2)) +
    h3 * h5 ^ 2 + h5 ^ 2 * (h1 + h2 + h6 + h7)
  have hid : a1N2 h1 h2 h3 h4 h5 h6 h7 lam * a2N2 h1 h2 h3 h4 h5 h6 h7 lam -
      2 * a3N2 h1 h2 h3 h4 h5 h6 h7 lam = p0 + lam * p1 + lam ^ 2 * p2 := by
    unfold a1N2 a2N2 a3N2; dsimp only [p0, p1, p2]; ring
  rw [hid]; positivity

private lemma N2_P2_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    0 < a2N2 h1 h2 h3 h4 h5 h6 h7 lam * a3N2 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a1N2 h1 h2 h3 h4 h5 h6 h7 lam * a4N2 h1 h2 h3 h4 h5 h6 h7 lam := by
  set q0 := h4 ^ 2 * (h3 ^ 2 * (h6 + h7) + h3 * (h1 * (h6 + h7 * 2) + h6 ^ 2 + h6 * h7 * 3 + h7 ^ 2) +
    h1 ^ 2 * h7 + h1 * (h6 * h7 * 2 + h7 ^ 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2) +
    h4 * (h3 ^ 2 * (h2 * (h6 * 2 + h7) + h6 ^ 2 + h6 * h7 * 3 + h7 ^ 2) +
      h3 * (h1 * (h2 * (h6 * 2 + h7 * 2) + h6 * h7 * 3 + h7 ^ 2 * 2) + h2 * (h6 ^ 2 * 2 + h6 * h7 * 3) +
        h6 ^ 2 * h7 * 3 + h6 * h7 ^ 2 * 3) + h1 ^ 2 * (h2 * h7 + h7 ^ 2) +
      h1 * (h2 * h6 * h7 * 2 + h6 * h7 ^ 2 * 2) + h2 * h6 ^ 2 * h7 + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h2 ^ 2 * h6 + h2 * (h6 ^ 2 + h6 * h7 * 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2) +
    h3 * (h1 * (h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) + h2 ^ 2 * h6 ^ 2 +
      h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2)
  set q1 := h4 ^ 2 * (h3 ^ 2 * (h5 + h2 * 2 + h6 * 2 + h7 * 2) +
    h3 * (h5 * (h1 * 2 + h6 + h7) + h1 * (h2 * 4 + h6 * 2 + h7 * 6) + h2 * (h6 * 2 + h7 * 4) +
      h6 ^ 2 * 2 + h6 * h7 * 4 + h7 ^ 2 * 2) +
    h5 * (h1 ^ 2 + h1 * (h6 * 2 + h7) + h6 ^ 2 + h6 * h7 + h7 ^ 2) +
    h1 ^ 2 * (h2 * 2 + h7 * 2) + h1 * (h2 * (h6 * 4 + h7 * 4) + h6 * h7 * 4 + h7 ^ 2 * 2) +
    h2 * (h6 ^ 2 * 2 + h6 * h7 * 4) + h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2 * 2) +
    h4 * (h3 ^ 2 * (h5 * (h2 * 2 + h6 + h7) + h1 * h7 * 2 + h2 ^ 2 * 2 + h2 * h7 * 3 + h6 ^ 2 + h6 * h7 + h7 ^ 2) +
      h3 * (h5 * (h1 * (h2 * 4 + h6 + h7 * 2) + h2 * (h6 * 2 + h7) + h6 ^ 2 + h6 * h7 * 2 + h7 ^ 2) +
        h1 ^ 2 * h7 * 2 + h1 * (h2 ^ 2 * 4 + h2 * h7 * 8 + h6 * h7 * 3 + h7 ^ 2 * 4) +
        h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 3 + h6 ^ 2 * h7 + h6 * h7 ^ 2) +
      h5 * (h1 ^ 2 * (h2 * 2 + h7) + h1 * (h2 * (h6 * 4 + h7) + h6 * h7 * 2 + h7 ^ 2) +
        h2 * (h6 ^ 2 * 2 + h6 * h7) + h6 ^ 2 * h7 + h6 * h7 ^ 2) +
      h1 ^ 2 * (h2 ^ 2 * 2 + h2 * h7 * 3 + h7 ^ 2) + h1 * (h2 ^ 2 * h6 * 4 + h2 * h6 * h7 * 6 + h6 * h7 ^ 2 * 2) +
      h2 ^ 2 * h6 ^ 2 * 2 + h2 * h6 ^ 2 * h7 * 3 + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 * (h2 ^ 2 + h2 * (h6 + h7 * 2) + h6 ^ 2 + h6 * h7 + h7 ^ 2)) +
    h3 * (h5 * (h1 * (h2 ^ 2 * 2 + h2 * (h6 + h7 * 4) + h6 * h7 + h7 ^ 2 * 2) +
      h2 ^ 2 * h6 + h2 * (h6 ^ 2 + h6 * h7 * 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2)) +
    h5 * (h1 ^ 2 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h1 * (h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2 * 2) +
      h2 ^ 2 * h6 ^ 2 + h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2)
  set q2 := h4 ^ 2 * (h3 ^ 2 * (h5 + h2 * 2 + h6 + h7) +
    h3 * (h5 ^ 2 + h5 * (h1 * 2 + h2 * 4 + h6 + h7) + h1 * (h2 * 4 + h6 + h7 * 4) +
      h2 ^ 2 * 4 + h2 * (h6 * 2 + h7 * 4) + h6 ^ 2 + h6 * h7 + h7 ^ 2) +
    h5 ^ 2 * (h1 + h6 + h7) + h5 * (h1 ^ 2 + h1 * (h2 * 4 + h6 * 2 + h7) + h2 * (h6 * 4 + h7 * 2) +
      h6 ^ 2 + h6 * h7 + h7 ^ 2) + h1 ^ 2 * (h2 * 2 + h7) +
    h1 * (h2 ^ 2 * 4 + h2 * (h6 * 4 + h7 * 4) + h6 * h7 * 2 + h7 ^ 2) +
    h2 ^ 2 * h6 * 4 + h2 * (h6 ^ 2 * 2 + h6 * h7 * 4) + h6 ^ 2 * h7 + h6 * h7 ^ 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h2 * 3 + h6 * 2 + h7 * 2)) +
      h3 * (h5 ^ 2 * (h1 * 2 + h2 * 2 + h6 + h7) + h5 * (h1 * (h2 * 6 + h6 * 2 + h7 * 6) +
        h2 ^ 2 * 4 + h2 * (h6 * 3 + h7 * 6) + h6 ^ 2 * 2 + h6 * h7 * 2 + h7 ^ 2 * 2)) +
      h5 ^ 2 * (h1 ^ 2 + h1 * (h2 * 2 + h6 * 2 + h7) + h2 * (h6 * 2 + h7) + h6 ^ 2 + h6 * h7 + h7 ^ 2) +
      h5 * (h1 ^ 2 * (h2 * 3 + h7 * 2) + h1 * (h2 ^ 2 * 4 + h2 * (h6 * 6 + h7 * 6) + h6 * h7 * 4 + h7 ^ 2 * 2) +
        h2 ^ 2 * h6 * 4 + h2 * (h6 ^ 2 * 3 + h6 * h7 * 6) + h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2 * 2)) +
    h3 ^ 2 * (h5 ^ 2 * (h2 + h6 + h7)) +
    h3 * (h5 ^ 2 * (h1 * (h2 * 2 + h6 + h7 * 2) + h2 ^ 2 + h2 * (h6 + h7 * 2) + h6 ^ 2 + h6 * h7 + h7 ^ 2)) +
    h5 ^ 2 * (h1 ^ 2 * (h2 + h7) + h1 * (h2 ^ 2 + h2 * (h6 * 2 + h7 * 2) + h6 * h7 * 2 + h7 ^ 2) +
      h2 ^ 2 * h6 + h2 * (h6 ^ 2 + h6 * h7 * 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2)
  have hid : a2N2 h1 h2 h3 h4 h5 h6 h7 lam * a3N2 h1 h2 h3 h4 h5 h6 h7 lam -
      2 * a1N2 h1 h2 h3 h4 h5 h6 h7 lam * a4N2 h1 h2 h3 h4 h5 h6 h7 lam =
      q0 + lam * q1 + lam ^ 2 * q2 := by
    unfold a1N2 a2N2 a3N2 a4N2; dsimp only [q0, q1, q2]; ring
  rw [hid]; positivity

private lemma N3_P1_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    0 < a1N3 h1 h2 h3 h4 h5 h6 h7 lam * (a2N3 h1 h2 h3 h4 h5 h6 h7 lam - h1 * h5 * lam) -
        2 * a3N3 h1 h2 h3 h4 h5 h6 h7 lam := by
  set p0 := h4 ^ 2 * (h3 + h1 + h6) + h4 * (h3 ^ 2 + h3 * (h1 * 2 + h6 * 3) + h1 ^ 2 + h1 * h6 * 2 + h6 ^ 2) +
    h3 ^ 2 * h6 + h3 * (h1 * h6 + h6 ^ 2)
  set p1 := h4 ^ 2 * (h3 * 2 + h5 + h1 * 3 + h6 * 2 + h7) +
    h4 * (h3 ^ 2 + h3 * (h5 + h1 * 5 + h6 + h7) + h5 * h6 + h1 ^ 2 * 3 + h1 * (h6 + h7) + h6 ^ 2 + h6 * h7) +
    h3 ^ 2 * (h5 + h1 + h7) + h3 * (h5 * (h1 + h6) + h1 ^ 2 + h1 * (h6 + h7 * 2) + h6 * h7) +
    h5 * (h1 * h6 + h6 ^ 2) + h1 ^ 2 * (h6 + h7) + h1 * (h6 ^ 2 + h6 * h7 * 2) + h6 ^ 2 * h7
  set p2 := h4 ^ 2 * (h3 + h5 * 2 + h1 * 2 + h6 + h7 * 2) +
    h4 * (h3 * (h5 + h1 * 2 + h7) + h5 ^ 2 + h5 * (h1 + h6 + h7) + h1 ^ 2 * 2 +
      h1 * (h6 * 2 + h7 * 3) + h6 * h7 + h7 ^ 2) +
    h3 * (h5 ^ 2 + h5 * (h1 + h7) + h1 ^ 2 + h1 * h7 * 2 + h7 ^ 2) + h5 ^ 2 * h6 +
    h5 * (h1 ^ 2 + h1 * h6 + h6 * h7) + h1 ^ 2 * (h6 + h7) + h1 * (h6 * h7 * 2 + h7 ^ 2) + h6 * h7 ^ 2
  set p3 := h4 ^ 2 * (h5 + h7) + h4 * (h5 ^ 2 + h5 * (h1 * 2 + h7 * 3) + h1 * h7 + h7 ^ 2) +
    h5 ^ 2 * (h1 + h7) + h5 * (h1 ^ 2 + h1 * h7 * 2 + h7 ^ 2)
  have hid : a1N3 h1 h2 h3 h4 h5 h6 h7 lam * (a2N3 h1 h2 h3 h4 h5 h6 h7 lam - h1 * h5 * lam) -
      2 * a3N3 h1 h2 h3 h4 h5 h6 h7 lam = p0 + lam * p1 + lam ^ 2 * p2 + lam ^ 3 * p3 := by
    unfold a1N3 a2N3 a3N3; dsimp only [p0, p1, p2, p3]; ring
  rw [hid]; positivity

private lemma N3_P2_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    0 < (a2N3 h1 h2 h3 h4 h5 h6 h7 lam + h1 * h5 * lam) * a3N3 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a1N3 h1 h2 h3 h4 h5 h6 h7 lam * a4N3 h1 h2 h3 h4 h5 h6 h7 lam := by
  set q1 := h4 ^ 2 * (h3 ^ 2 * (h5 + h6 + h7) +
    h3 * (h5 * (h1 * 2 + h6 * 2) + h1 * (h6 * 3 + h7 * 2) + h6 ^ 2 + h6 * h7 * 2) +
    h5 * (h1 ^ 2 + h1 * h6 * 2 + h6 ^ 2) + h1 ^ 2 * (h6 * 2 + h7) + h1 * (h6 ^ 2 * 2 + h6 * h7 * 2) + h6 ^ 2 * h7) +
    h4 * (h3 ^ 2 * (h5 * h6 * 2 + h1 * h6 + h6 ^ 2 + h6 * h7 * 2) +
      h3 * (h5 * (h1 * h6 * 2 + h6 ^ 2 * 2) + h1 ^ 2 * h6 + h1 * (h6 ^ 2 * 3 + h6 * h7 * 2) + h6 ^ 2 * h7 * 2)) +
    h3 ^ 2 * (h5 * h6 ^ 2 + h1 * h6 ^ 2 + h6 ^ 2 * h7)
  set q2 := h4 ^ 2 * (h3 ^ 2 * (h5 * 2 + h6 + h7 * 2) +
    h3 * (h5 ^ 2 + h5 * (h1 * 6 + h6 * 3 + h7) + h1 * (h6 * 4 + h7 * 7) + h6 ^ 2 + h6 * h7 * 3 + h7 ^ 2) +
    h5 ^ 2 * (h1 + h6) + h5 * (h1 ^ 2 * 4 + h1 * (h6 * 4 + h7) + h6 ^ 2 * 2 + h6 * h7) +
    h1 ^ 2 * (h6 * 4 + h7 * 3) + h1 * (h6 ^ 2 * 2 + h6 * h7 * 7 + h7 ^ 2) + h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h1 * 2 + h6 + h7) + h1 * (h6 * 2 + h7 * 3) + h6 * h7 + h7 ^ 2) +
      h3 * (h5 ^ 2 * (h1 * 3 + h6 * 3) + h5 * (h1 ^ 2 * 2 + h1 * (h6 * 5 + h7 * 3) + h6 ^ 2 + h6 * h7 * 3) +
        h1 ^ 2 * (h6 * 4 + h7 * 3) + h1 * (h6 ^ 2 * 2 + h6 * h7 * 9 + h7 ^ 2 * 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2 * 3) +
      h5 ^ 2 * (h1 ^ 2 * 2 + h1 * h6 * 3 + h6 ^ 2) + h5 * (h1 ^ 2 * (h6 * 2 + h7 * 2) + h1 * h6 * h7 * 3 + h6 ^ 2 * h7) +
      h1 ^ 2 * (h6 ^ 2 * 2 + h6 * h7 * 3 + h7 ^ 2) + h1 * (h6 ^ 2 * h7 * 3 + h6 * h7 ^ 2 * 2) + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 ^ 2 * h6 + h5 * (h1 * h6 + h6 * h7) + h1 ^ 2 * h6 + h1 * h6 * h7 * 2 + h6 * h7 ^ 2) +
    h3 * (h5 ^ 2 * (h1 * h6 * 2 + h6 ^ 2) + h5 * (h1 * (h6 ^ 2 + h6 * h7 * 2) + h6 ^ 2 * h7) +
      h1 ^ 2 * (h6 ^ 2 + h6 * h7) + h1 * (h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2) + h6 ^ 2 * h7 ^ 2)
  set q3 := h4 ^ 2 * (h3 ^ 2 * (h5 + h7) +
    h3 * (h5 ^ 2 * 2 + h5 * (h1 * 4 + h6 + h7 * 3) + h1 * h7 * 5 + h6 * h7 + h7 ^ 2 * 2) +
    h5 ^ 2 * (h1 * 3 + h6 * 2 + h7) + h5 * (h1 ^ 2 * 4 + h1 * (h6 * 2 + h7 * 5) + h6 ^ 2 + h6 * h7 * 3 + h7 ^ 2) +
    h1 ^ 2 * h7 * 2 + h1 * (h6 * h7 * 5 + h7 ^ 2 * 2) + h6 ^ 2 * h7 + h6 * h7 ^ 2 * 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h1 * 2 + h7 * 3) + h1 * h7 + h7 ^ 2) +
      h3 * (h5 ^ 2 * (h1 * 6 + h6 + h7) + h5 * (h1 ^ 2 * 4 + h1 * (h6 * 2 + h7 * 12) + h6 * h7 * 3 + h7 ^ 2) +
        h1 ^ 2 * h7 * 3 + h1 * (h6 * h7 + h7 ^ 2 * 4) + h6 * h7 ^ 2) +
      h5 ^ 2 * (h1 ^ 2 * 5 + h1 * (h6 * 2 + h7 * 2) + h6 ^ 2 + h6 * h7) +
      h5 * (h1 ^ 2 * (h6 * 2 + h7 * 5) + h1 * (h6 ^ 2 * 2 + h6 * h7 * 8 + h7 ^ 2) + h6 ^ 2 * h7 * 3 + h6 * h7 ^ 2) +
      h1 ^ 2 * (h6 * h7 + h7 ^ 2) + h1 * (h6 ^ 2 * h7 + h6 * h7 ^ 2 * 2) + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 ^ 2 * (h1 + h7) + h5 * (h1 ^ 2 + h1 * h7 * 2 + h7 ^ 2)) +
    h3 * (h5 ^ 2 * (h1 ^ 2 * 2 + h1 * (h6 + h7 * 3) + h6 * h7) +
      h5 * (h1 ^ 2 * (h6 + h7 * 2) + h1 * (h6 * h7 * 2 + h7 ^ 2 * 2) + h6 * h7 ^ 2)) +
    h5 ^ 2 * (h1 ^ 2 * (h6 * 2 + h7 * 2) + h1 * (h6 ^ 2 + h6 * h7 * 3) + h6 ^ 2 * h7) +
    h5 * (h1 ^ 2 * (h6 ^ 2 + h6 * h7 * 2 + h7 ^ 2) + h1 * (h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2 * 2) + h6 ^ 2 * h7 ^ 2)
  set q4 := h4 ^ 2 * (h3 * (h5 ^ 2 + h5 * h7 * 2 + h7 ^ 2) + h5 ^ 2 * (h1 * 2 + h6 + h7) +
    h5 * (h1 * h7 * 3 + h6 * h7 * 2 + h7 ^ 2) + h1 * h7 ^ 2 + h6 * h7 ^ 2) +
    h4 * (h3 * (h5 ^ 2 * (h1 * 2 + h7 * 2) + h5 * (h1 * h7 * 2 + h7 ^ 2 * 2)) +
      h5 ^ 2 * (h1 ^ 2 * 2 + h1 * (h6 * 2 + h7 * 4) + h6 * h7 * 2 + h7 ^ 2) +
      h5 * (h1 ^ 2 * h7 + h1 * (h6 * h7 * 2 + h7 ^ 2 * 2) + h6 * h7 ^ 2 * 2)) +
    h3 * (h5 ^ 2 * (h1 ^ 2 + h1 * h7 * 2 + h7 ^ 2)) +
    h5 ^ 2 * (h1 ^ 2 * (h6 + h7) + h1 * (h6 * h7 * 2 + h7 ^ 2) + h6 * h7 ^ 2)
  have hid : (a2N3 h1 h2 h3 h4 h5 h6 h7 lam + h1 * h5 * lam) * a3N3 h1 h2 h3 h4 h5 h6 h7 lam -
      2 * a1N3 h1 h2 h3 h4 h5 h6 h7 lam * a4N3 h1 h2 h3 h4 h5 h6 h7 lam =
      lam * q1 + lam ^ 2 * q2 + lam ^ 3 * q3 + lam ^ 4 * q4 := by
    unfold a1N3 a2N3 a3N3 a4N3; dsimp only [q1, q2, q3, q4]; ring
  rw [hid]; positivity

private lemma N4_P1_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    let d4 := lam * (h1 * h3 + h2 * h5 + h3 * h4 + h4 * h5) - h2 * h3 - h1 * h5 * lam ^ 2
    0 < a1N4 h1 h2 h3 h4 h5 h6 h7 lam * (a2N4 h1 h2 h3 h4 h5 h6 h7 lam - d4) -
        2 * a3N4 h1 h2 h3 h4 h5 h6 h7 lam := by
  dsimp only
  set p0 := h4 ^ 2 * (h3 + h7) + h4 * (h3 ^ 2 + h3 * (h2 * 3 + h7 * 3) + h2 * h7 + h7 ^ 2) +
    h3 ^ 2 * (h2 * 2 + h7) + h3 * (h2 ^ 2 * 2 + h2 * h7 * 3 + h7 ^ 2)
  set p1 := h4 ^ 2 * (h3 + h1 * 2 + h2 * 2 + h6 + h7 * 2) +
    h4 * (h3 * (h1 + h6) + h1 * h2 + h2 ^ 2 * 2 + h2 * (h6 * 2 + h7 * 3) + h6 * h7 + h7 ^ 2) +
    h3 ^ 2 * (h5 + h6) + h3 * (h5 * (h2 + h7) + h1 * h2 + h2 * h6 * 2 + h6 * h7) +
    h5 * (h2 * h7 + h7 ^ 2) + h1 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) +
    h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2
  set p2 := h4 ^ 2 * (h5 + h1 * 2 + h2 * 2 + h6 * 2 + h7) +
    h4 * (h5 * (h2 + h7) + h1 ^ 2 * 2 + h1 * (h2 + h6 * 3 + h7 * 2) + h6 ^ 2 + h6 * h7) +
    h3 * (h5 ^ 2 + h5 * (h1 + h6) + h1 * h6 + h6 ^ 2) + h5 ^ 2 * h7 +
    h5 * (h1 * (h2 + h7 * 2) + h6 * h7) + h1 ^ 2 * (h2 + h7) +
    h1 * (h2 * h6 * 2 + h6 * h7 * 2) + h2 * h6 ^ 2 + h6 ^ 2 * h7
  set p3 := h4 ^ 2 * (h5 + h6) + h4 * (h5 ^ 2 + h5 * (h1 * 3 + h6 * 3) + h1 * h6 + h6 ^ 2) +
    h5 ^ 2 * (h1 * 2 + h6) + h5 * (h1 ^ 2 * 2 + h1 * h6 * 3 + h6 ^ 2)
  have hid : a1N4 h1 h2 h3 h4 h5 h6 h7 lam *
      (a2N4 h1 h2 h3 h4 h5 h6 h7 lam - (lam * (h1 * h3 + h2 * h5 + h3 * h4 + h4 * h5) - h2 * h3 - h1 * h5 * lam ^ 2)) -
      2 * a3N4 h1 h2 h3 h4 h5 h6 h7 lam = p0 + lam * p1 + lam ^ 2 * p2 + lam ^ 3 * p3 := by
    unfold a1N4 a2N4 a3N4; dsimp only [p0, p1, p2, p3]; ring
  rw [hid]; positivity

private lemma N4_P2_pos (h1 h2 h3 h4 h5 h6 h7 lam : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hh5 : 0 < h5) (hh6 : 0 < h6) (hh7 : 0 < h7) (hlam : 0 < lam) :
    let d4 := lam * (h1 * h3 + h2 * h5 + h3 * h4 + h4 * h5) - h2 * h3 - h1 * h5 * lam ^ 2
    0 < (a2N4 h1 h2 h3 h4 h5 h6 h7 lam + d4) * a3N4 h1 h2 h3 h4 h5 h6 h7 lam -
        2 * a1N4 h1 h2 h3 h4 h5 h6 h7 lam * a4N4 h1 h2 h3 h4 h5 h6 h7 lam := by
  dsimp only
  set q1 := h4 ^ 2 * (h3 ^ 2 * (h5 + h1 + h2 * 2 + h6 + h7) +
    h3 * (h5 * h7 * 2 + h1 * (h2 + h7 * 3) + h2 * h7 * 2 + h6 * h7 * 2 + h7 ^ 2) +
    h5 * h7 ^ 2 + h1 * (h2 * h7 + h7 ^ 2 * 2) + h6 * h7 ^ 2) +
    h4 * (h3 ^ 2 * (h5 * (h2 + h7 * 2) + h1 * (h2 + h7 * 2) + h2 * (h6 + h7 * 2) + h6 * h7 * 2 + h7 ^ 2) +
      h3 * (h5 * (h2 * h7 + h7 ^ 2 * 2) + h1 * (h2 * h7 * 2 + h7 ^ 2 * 3) + h2 * h6 * h7 + h6 * h7 ^ 2 * 2)) +
    h3 ^ 2 * (h5 * (h2 * h7 + h7 ^ 2) + h1 * (h2 * h7 + h7 ^ 2) + h2 * h6 * h7 + h6 * h7 ^ 2)
  set q2 := h4 ^ 2 * (h3 ^ 2 * (h5 * 3 + h1 * 2 + h2 * 4 + h6 * 3 + h7 * 2) +
    h3 * (h5 ^ 2 * 2 + h5 * (h1 * 4 + h2 * 5 + h6 * 2 + h7 * 5) + h1 ^ 2 * 2 +
      h1 * (h2 * 7 + h6 * 3 + h7 * 7) + h2 ^ 2 * 4 + h2 * (h6 * 2 + h7 * 4) + h6 ^ 2 + h6 * h7 * 4 + h7 ^ 2) +
    h5 ^ 2 * h7 * 2 + h5 * (h1 * h7 * 4 + h2 * h7 * 3 + h6 * h7 * 2 + h7 ^ 2 * 2) +
    h1 ^ 2 * (h2 * 2 + h7 * 4) + h1 * (h2 ^ 2 * 2 + h2 * (h6 + h7 * 6) + h6 * h7 * 4 + h7 ^ 2 * 2) +
    h2 * h6 * h7 * 4 + h6 ^ 2 * h7 + h6 * h7 ^ 2 * 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h1 * 2 + h2 * 2 + h6 + h7 * 2) + h1 ^ 2 * 2 +
        h1 * (h2 * 4 + h6 * 3 + h7 * 4) + h6 ^ 2 + h6 * h7 * 2) +
      h3 * (h5 ^ 2 * (h2 * 4 + h7 * 4) + h5 * (h1 * (h2 * 3 + h7 * 6) + h2 ^ 2 * 4 +
          h2 * (h6 * 3 + h7 * 4) + h6 * h7 * 4 + h7 ^ 2) + h1 ^ 2 * (h2 * 5 + h7 * 7) +
        h1 * (h2 ^ 2 * 2 + h2 * (h6 * 6 + h7 * 5) + h6 * h7 * 9 + h7 ^ 2 * 2) +
        h2 * (h6 ^ 2 * 2 + h6 * h7 * 2) + h6 ^ 2 * h7 * 3 + h6 * h7 ^ 2) +
      h5 ^ 2 * (h2 * h7 * 2 + h7 ^ 2) + h5 * (h1 * h2 * h7 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) +
      h1 ^ 2 * (h2 ^ 2 + h2 * h7 * 3 + h7 ^ 2 * 2) + h1 * (h2 ^ 2 * h6 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2 * 3) +
      h2 * h6 ^ 2 * h7 + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 ^ 2 * (h2 + h7) + h5 * (h1 * (h2 + h7 * 2) + h6 * h7) + h1 ^ 2 * (h2 * 2 + h7 * 2) +
      h1 * (h2 * h6 * 3 + h6 * h7 * 3) + h2 * h6 ^ 2 + h6 ^ 2 * h7) +
    h3 * (h5 ^ 2 * (h2 ^ 2 * 2 + h2 * h7 * 3 + h7 ^ 2) +
      h5 * (h1 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h2 ^ 2 * h6 + h2 * h6 * h7 * 2 + h6 * h7 ^ 2) +
      h1 ^ 2 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h1 * (h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2 * 2) +
      h2 ^ 2 * h6 ^ 2 + h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2)
  set q3 := h4 ^ 2 * (h3 ^ 2 * (h5 * 2 + h6 * 2) +
    h3 * (h5 ^ 2 * 3 + h5 * (h1 * 5 + h2 * 4 + h6 * 5 + h7 * 2) + h1 * h6 * 3 + h2 * h6 * 4 +
      h6 ^ 2 * 2 + h6 * h7 * 2) +
    h5 ^ 2 * (h1 * 4 + h2 * 2 + h6 * 2 + h7 * 3) +
    h5 * (h1 ^ 2 * 4 + h1 * (h2 * 7 + h6 * 4 + h7 * 2) + h2 ^ 2 * 2 + h2 * (h6 * 7 + h7 * 3) +
      h6 ^ 2 + h6 * h7 * 4 + h7 ^ 2) + h1 ^ 2 * h2 * 2 +
    h1 * (h2 ^ 2 * 2 + h2 * (h6 * 6 + h7) + h6 * h7 * 4) +
    h2 ^ 2 * h6 * 4 + h2 * (h6 ^ 2 * 2 + h6 * h7 * 4) + h6 ^ 2 * h7 * 2 + h6 * h7 ^ 2) +
    h4 * (h3 ^ 2 * (h5 ^ 2 + h5 * (h1 * 4 + h6 * 4) + h1 * h6 * 2 + h6 ^ 2) +
      h3 * (h5 ^ 2 * (h1 * 2 + h2 * 2 + h6 * 2 + h7) +
        h5 * (h1 ^ 2 * 4 + h1 * (h2 * 3 + h6 * 4 + h7 * 3) + h2 * h6 * 6 + h6 ^ 2 + h6 * h7 * 4) +
        h1 * (h2 * h6 + h6 * h7 * 2) + h6 ^ 2 * h7) +
      h5 ^ 2 * (h1 * h2 * 4 + h2 ^ 2 * 2 + h2 * (h6 * 4 + h7 * 3) + h6 * h7 * 2 + h7 ^ 2) +
      h5 * (h1 ^ 2 * h2 * 2 + h1 * (h2 ^ 2 * 5 + h2 * (h6 * 5 + h7 * 6) + h6 * h7 * 2 + h7 ^ 2 * 2) +
        h2 ^ 2 * h6 * 7 + h2 * (h6 ^ 2 * 2 + h6 * h7 * 9) + h6 ^ 2 * h7 + h6 * h7 ^ 2 * 3) +
      h1 ^ 2 * (h2 ^ 2 + h2 * h7) + h1 * (h2 ^ 2 * h6 * 3 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2) +
      h2 ^ 2 * h6 ^ 2 * 2 + h2 * h6 ^ 2 * h7 * 3 + h6 ^ 2 * h7 ^ 2) +
    h3 ^ 2 * (h5 ^ 2 * (h1 + h6) + h5 * (h1 ^ 2 * 2 + h1 * h6 * 3 + h6 ^ 2)) +
    h3 * (h5 ^ 2 * (h1 * h2 + h2 * h6 * 2 + h6 * h7) +
      h5 * (h1 ^ 2 * (h2 + h7) + h1 * (h2 * h6 * 2 + h6 * h7 * 2) + h2 * h6 ^ 2 + h6 ^ 2 * h7)) +
    h5 ^ 2 * (h1 * (h2 ^ 2 * 2 + h2 * h7 * 3 + h7 ^ 2) + h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 3 + h6 * h7 ^ 2) +
    h5 * (h1 ^ 2 * (h2 ^ 2 + h2 * h7 * 2 + h7 ^ 2) + h1 * (h2 ^ 2 * h6 * 2 + h2 * h6 * h7 * 4 + h6 * h7 ^ 2 * 2) +
      h2 ^ 2 * h6 ^ 2 + h2 * h6 ^ 2 * h7 * 2 + h6 ^ 2 * h7 ^ 2)
  set q4 := h4 ^ 2 * (h3 * (h5 ^ 2 + h5 * h6 * 2 + h6 ^ 2) + h5 ^ 2 * (h1 * 2 + h2 + h6 + h7) +
    h5 * (h1 * (h2 + h6 * 2) + h2 * h6 * 3 + h6 ^ 2 + h6 * h7 * 2) + h1 * h2 * h6 + h2 * h6 ^ 2 * 2 + h6 ^ 2 * h7) +
    h4 * (h3 * (h5 ^ 2 * (h1 + h6 * 2) + h5 * (h1 * h6 + h6 ^ 2 * 2)) +
      h5 ^ 2 * (h1 * (h2 + h6 * 2 + h7) + h2 * h6 * 2 + h6 ^ 2 + h6 * h7 * 2) +
      h5 * (h1 * (h2 * h6 * 2 + h6 * h7) + h2 * h6 ^ 2 * 3 + h6 ^ 2 * h7 * 2)) +
    h3 * (h5 ^ 2 * (h1 * h6 + h6 ^ 2)) + h5 ^ 2 * (h1 * (h2 * h6 + h6 * h7) + h2 * h6 ^ 2 + h6 ^ 2 * h7)
  have hid : (a2N4 h1 h2 h3 h4 h5 h6 h7 lam +
      (lam * (h1 * h3 + h2 * h5 + h3 * h4 + h4 * h5) - h2 * h3 - h1 * h5 * lam ^ 2)) *
      a3N4 h1 h2 h3 h4 h5 h6 h7 lam -
      2 * a1N4 h1 h2 h3 h4 h5 h6 h7 lam * a4N4 h1 h2 h3 h4 h5 h6 h7 lam =
      lam * q1 + lam ^ 2 * q2 + lam ^ 3 * q3 + lam ^ 4 * q4 := by
    unfold a1N4 a2N4 a3N4 a4N4; dsimp only [q1, q2, q3, q4]; ring
  rw [hid]; positivity

/-! ### Theorem 4: Networks N_2, N_3, N_4 Unconditional Hurwitz Positivity & No Hopf -/

theorem solution_networks_N2_N3_N4_no_hopf :
    StatementNetworksN2N3N4NoHopf := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> (unfold a4N2; norm_num)
  · constructor <;> (unfold a4N3; norm_num)
  · intro h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
    refine ⟨?_, ?_, ?_⟩
    · -- N_2
      have hH1 : 0 < hurwitzDet1 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) := by
        unfold hurwitzDet1 a1N2; positivity
      have hP1 := N2_P1_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
      have hP2 := N2_P2_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
      have ha1 : 0 < a1N2 h1 h2 h3 h4 h5 h6 h7 lam := hH1
      have ha2 : 0 < a2N2 h1 h2 h3 h4 h5 h6 h7 lam := by unfold a2N2; positivity
      have ha3 : 0 < a3N2 h1 h2 h3 h4 h5 h6 h7 lam := by unfold a3N2; positivity
      have hH2 : 0 < hurwitzDet2 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) := by
        unfold hurwitzDet2; linarith [mul_pos ha1 ha2]
      have hH3 : 0 < hurwitzDet3 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) := by
        have h2 : 2 * hurwitzDet3 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
            (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) =
            a3N2 h1 h2 h3 h4 h5 h6 h7 lam * (a1N2 h1 h2 h3 h4 h5 h6 h7 lam * a2N2 h1 h2 h3 h4 h5 h6 h7 lam -
              2 * a3N2 h1 h2 h3 h4 h5 h6 h7 lam) +
            a1N2 h1 h2 h3 h4 h5 h6 h7 lam * (a2N2 h1 h2 h3 h4 h5 h6 h7 lam * a3N2 h1 h2 h3 h4 h5 h6 h7 lam -
              2 * a1N2 h1 h2 h3 h4 h5 h6 h7 lam * a4N2 h1 h2 h3 h4 h5 h6 h7 lam) := by
          unfold hurwitzDet3; ring
        linarith [mul_pos ha3 hP1, mul_pos ha1 hP2]
      refine ⟨hH1, hH2, hH3, ?_⟩
      intro ω hω hroot
      have hcrit := (solution_hurwitz_hopf_criterion_and_convex_param.2.2.1
        (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) hH1 hH2).1
      have ⟨hH3z, _⟩ := hcrit.mp ⟨ω, hω, hroot⟩
      linarith
    · -- N_3
      have hH1 : 0 < hurwitzDet1 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) := by
        unfold hurwitzDet1 a1N3; positivity
      have hP1 := N3_P1_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh3 hh4 hh5 hh6 hh7 hlam
      have hP2 := N3_P2_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh3 hh4 hh5 hh6 hh7 hlam
      have ha1 : 0 < a1N3 h1 h2 h3 h4 h5 h6 h7 lam := hH1
      have ha3 : 0 < a3N3 h1 h2 h3 h4 h5 h6 h7 lam := by unfold a3N3; positivity
      have ha2p : 0 < a2N3 h1 h2 h3 h4 h5 h6 h7 lam + h1 * h5 * lam := by unfold a2N3; positivity
      have hH2 : 0 < hurwitzDet2 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) := by
        unfold hurwitzDet2
        have : 2 * (a1N3 h1 h2 h3 h4 h5 h6 h7 lam * a2N3 h1 h2 h3 h4 h5 h6 h7 lam -
            a3N3 h1 h2 h3 h4 h5 h6 h7 lam) =
            (a1N3 h1 h2 h3 h4 h5 h6 h7 lam * (a2N3 h1 h2 h3 h4 h5 h6 h7 lam - h1 * h5 * lam) -
              2 * a3N3 h1 h2 h3 h4 h5 h6 h7 lam) +
            a1N3 h1 h2 h3 h4 h5 h6 h7 lam * (a2N3 h1 h2 h3 h4 h5 h6 h7 lam + h1 * h5 * lam) := by ring
        linarith [mul_pos ha1 ha2p]
      have hH3 : 0 < hurwitzDet3 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) := by
        have h2 : 2 * hurwitzDet3 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
            (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) =
            a3N3 h1 h2 h3 h4 h5 h6 h7 lam * (a1N3 h1 h2 h3 h4 h5 h6 h7 lam *
              (a2N3 h1 h2 h3 h4 h5 h6 h7 lam - h1 * h5 * lam) - 2 * a3N3 h1 h2 h3 h4 h5 h6 h7 lam) +
            a1N3 h1 h2 h3 h4 h5 h6 h7 lam * ((a2N3 h1 h2 h3 h4 h5 h6 h7 lam + h1 * h5 * lam) *
              a3N3 h1 h2 h3 h4 h5 h6 h7 lam - 2 * a1N3 h1 h2 h3 h4 h5 h6 h7 lam * a4N3 h1 h2 h3 h4 h5 h6 h7 lam) := by
          unfold hurwitzDet3; ring
        linarith [mul_pos ha3 hP1, mul_pos ha1 hP2]
      refine ⟨hH1, hH2, hH3, ?_⟩
      intro ω hω hroot
      have hcrit := (solution_hurwitz_hopf_criterion_and_convex_param.2.2.1
        (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) hH1 hH2).1
      have ⟨hH3z, _⟩ := hcrit.mp ⟨ω, hω, hroot⟩
      linarith
    · -- N_4
      set d4 := lam * (h1 * h3 + h2 * h5 + h3 * h4 + h4 * h5) - h2 * h3 - h1 * h5 * lam ^ 2
      have hH1 : 0 < hurwitzDet1 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) := by
        unfold hurwitzDet1 a1N4; positivity
      have hP1 : 0 < a1N4 h1 h2 h3 h4 h5 h6 h7 lam * (a2N4 h1 h2 h3 h4 h5 h6 h7 lam - d4) -
          2 * a3N4 h1 h2 h3 h4 h5 h6 h7 lam :=
        N4_P1_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
      have hP2 : 0 < (a2N4 h1 h2 h3 h4 h5 h6 h7 lam + d4) * a3N4 h1 h2 h3 h4 h5 h6 h7 lam -
          2 * a1N4 h1 h2 h3 h4 h5 h6 h7 lam * a4N4 h1 h2 h3 h4 h5 h6 h7 lam :=
        N4_P2_pos h1 h2 h3 h4 h5 h6 h7 lam hh1 hh2 hh3 hh4 hh5 hh6 hh7 hlam
      have ha1 : 0 < a1N4 h1 h2 h3 h4 h5 h6 h7 lam := hH1
      have ha3 : 0 < a3N4 h1 h2 h3 h4 h5 h6 h7 lam := by unfold a3N4; positivity
      have ha4 : 0 < a4N4 h1 h2 h3 h4 h5 h6 h7 lam := by unfold a4N4; positivity
      have ha2p : 0 < a2N4 h1 h2 h3 h4 h5 h6 h7 lam + d4 := by
        have : a2N4 h1 h2 h3 h4 h5 h6 h7 lam + d4 =
            (h3 * h4 + h3 * h7 + h4 * h7) +
            lam * (h1 * h2 + 2 * h1 * h3 + 2 * h1 * h4 + h1 * h7 + 2 * h2 * h4 + 2 * h2 * h5 +
                   h2 * h6 + 2 * h3 * h4 + h3 * h5 + h3 * h6 + 2 * h4 * h5 + h4 * h6 + h4 * h7 +
                   h5 * h7 + h6 * h7) +
            lam ^ 2 * (h4 * h5 + h4 * h6 + h5 * h6) := by
          unfold a2N4; dsimp only [d4]; ring
        rw [this]; positivity
      have hH2 : 0 < hurwitzDet2 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) := by
        unfold hurwitzDet2
        have : 2 * (a1N4 h1 h2 h3 h4 h5 h6 h7 lam * a2N4 h1 h2 h3 h4 h5 h6 h7 lam -
            a3N4 h1 h2 h3 h4 h5 h6 h7 lam) =
            (a1N4 h1 h2 h3 h4 h5 h6 h7 lam * (a2N4 h1 h2 h3 h4 h5 h6 h7 lam - d4) -
              2 * a3N4 h1 h2 h3 h4 h5 h6 h7 lam) +
            a1N4 h1 h2 h3 h4 h5 h6 h7 lam * (a2N4 h1 h2 h3 h4 h5 h6 h7 lam + d4) := by ring
        linarith [mul_pos ha1 ha2p]
      have hH3 : 0 < hurwitzDet3 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
          (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) := by
        have h2 : 2 * hurwitzDet3 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
            (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) =
            a3N4 h1 h2 h3 h4 h5 h6 h7 lam * (a1N4 h1 h2 h3 h4 h5 h6 h7 lam *
              (a2N4 h1 h2 h3 h4 h5 h6 h7 lam - d4) - 2 * a3N4 h1 h2 h3 h4 h5 h6 h7 lam) +
            a1N4 h1 h2 h3 h4 h5 h6 h7 lam * ((a2N4 h1 h2 h3 h4 h5 h6 h7 lam + d4) *
              a3N4 h1 h2 h3 h4 h5 h6 h7 lam - 2 * a1N4 h1 h2 h3 h4 h5 h6 h7 lam * a4N4 h1 h2 h3 h4 h5 h6 h7 lam) := by
          unfold hurwitzDet3; ring
        linarith [mul_pos ha3 hP1, mul_pos ha1 hP2]
      refine ⟨hH1, hH2, hH3, ha4, ?_⟩
      intro ω hω hroot
      have hcrit := (solution_hurwitz_hopf_criterion_and_convex_param.2.2.1
        (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) hH1 hH2).1
      have ⟨hH3z, _⟩ := hcrit.mp ⟨ω, hω, hroot⟩
      linarith

/-! ### Private Helpers for Section 6 Full Irreversible Network N_f -/

private lemma det_fin_five_row4_sparse (B : Matrix (Fin 5) (Fin 5) ℝ)
    (h0 : B 4 0 = 0) (h1 : B 4 1 = 0) :
    B.det = B 4 2 * (B.submatrix Fin.castSucc (Fin.succAbove 2)).det -
            B 4 3 * (B.submatrix Fin.castSucc (Fin.succAbove 3)).det +
            B 4 4 * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row B (Fin.last 4), Fin.sum_univ_five]
  simp only [Fin.succAbove_last]
  have hL : Fin.last 4 = (4 : Fin 5) := rfl
  have hS4 : Fin.succAbove (4 : Fin 5) = Fin.castSucc := Fin.succAbove_last
  rw [hL, hS4, h0, h1]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, zero_add]
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  rw [h4, h3]
  ring

private lemma det_fin_five_row4_two (B : Matrix (Fin 5) (Fin 5) ℝ)
    (h0 : B 4 0 = 0) (h1 : B 4 1 = 0) (h2 : B 4 2 = 0) :
    B.det = -B 4 3 * (B.submatrix Fin.castSucc (Fin.succAbove 3)).det +
            B 4 4 * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_fin_five_row4_sparse B h0 h1, h2]
  ring

private lemma det_JfRed_eq_a6Nf (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    (JfRed h lam1 lam2).det = a6Nf h lam1 lam2 := by
  rw [Matrix.det_succ_row (JfRed h lam1 lam2) (Fin.last 5), Fin.sum_univ_six]
  have h50 : JfRed h lam1 lam2 (Fin.last 5) 0 = 0 := rfl
  have h52 : JfRed h lam1 lam2 (Fin.last 5) 2 = 0 := rfl
  have h53 : JfRed h lam1 lam2 (Fin.last 5) 3 = 0 := rfl
  rw [h50, h52, h53]
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  set M1 : Matrix (Fin 5) (Fin 5) ℝ :=
    (JfRed h lam1 lam2).submatrix (Fin.succAbove (Fin.last 5)) (Fin.succAbove 1)
  set M4 : Matrix (Fin 5) (Fin 5) ℝ :=
    (JfRed h lam1 lam2).submatrix (Fin.succAbove (Fin.last 5)) (Fin.succAbove 4)
  set M5 : Matrix (Fin 5) (Fin 5) ℝ :=
    (JfRed h lam1 lam2).submatrix (Fin.succAbove (Fin.last 5)) (Fin.succAbove 5)
  have hM1 : M1.det =
      h 5 * lam2 * (M1.submatrix Fin.castSucc (Fin.succAbove 2)).det -
      (-h 6 * lam2 - h 7 * lam2) * (M1.submatrix Fin.castSucc (Fin.succAbove 3)).det +
      (-h 6 * lam2) * (M1.submatrix Fin.castSucc Fin.castSucc).det :=
    det_fin_five_row4_sparse M1 rfl rfl
  have hM4 : M4.det =
      -(h 5 * lam2) * (M4.submatrix Fin.castSucc (Fin.succAbove 3)).det +
      (-h 6 * lam2) * (M4.submatrix Fin.castSucc Fin.castSucc).det :=
    det_fin_five_row4_two M4 rfl rfl rfl
  have hM5 : M5.det =
      -(h 5 * lam2) * (M5.submatrix Fin.castSucc (Fin.succAbove 3)).det +
      (-h 6 * lam2 - h 7 * lam2) * (M5.submatrix Fin.castSucc Fin.castSucc).det :=
    det_fin_five_row4_two M5 rfl rfl rfl
  have h12_eq : M1.submatrix Fin.castSucc (Fin.succAbove 2) =
      !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1, -h 0 * lam1;
         h 1 * lam2 + h 2 * lam1, h 1 * lam2, h 6 * lam1 + h 7 * lam2, h 6 * lam1;
         -h 1 * lam2, -h 1 * lam2 - h 4 * lam2, 0, 0;
         0, h 4 * lam2, h 6 * lam2, h 6 * lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h13_eq : M1.submatrix Fin.castSucc (Fin.succAbove 3) =
      !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1, -h 0 * lam1;
         h 1 * lam2 + h 2 * lam1, h 1 * lam2, 0, h 6 * lam1;
         -h 1 * lam2, -h 1 * lam2 - h 4 * lam2, 0, 0;
         0, h 4 * lam2, -h 5 * lam2, h 6 * lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h14_eq : M1.submatrix Fin.castSucc Fin.castSucc =
      !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1, -h 0 * lam1;
         h 1 * lam2 + h 2 * lam1, h 1 * lam2, 0, h 6 * lam1 + h 7 * lam2;
         -h 1 * lam2, -h 1 * lam2 - h 4 * lam2, 0, 0;
         0, h 4 * lam2, -h 5 * lam2, h 6 * lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h43_eq : M4.submatrix Fin.castSucc (Fin.succAbove 3) =
      !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1;
         h 1 * lam2 + h 2 * lam1, -h 3 * lam1 - h 3 * lam2, h 1 * lam2, h 6 * lam1;
         -h 1 * lam2, h 3 * lam2, -h 1 * lam2 - h 4 * lam2, 0;
         0, 0, h 4 * lam2, h 6 * lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h44_eq : M4.submatrix Fin.castSucc Fin.castSucc =
      !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1;
         h 1 * lam2 + h 2 * lam1, -h 3 * lam1 - h 3 * lam2, h 1 * lam2, 0;
         -h 1 * lam2, h 3 * lam2, -h 1 * lam2 - h 4 * lam2, 0;
         0, 0, h 4 * lam2, -h 5 * lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h53_eq : M5.submatrix Fin.castSucc (Fin.succAbove 3) =
      !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1;
         h 1 * lam2 + h 2 * lam1, -h 3 * lam1 - h 3 * lam2, h 1 * lam2, h 6 * lam1 + h 7 * lam2;
         -h 1 * lam2, h 3 * lam2, -h 1 * lam2 - h 4 * lam2, 0;
         0, 0, h 4 * lam2, h 6 * lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h54_eq : M5.submatrix Fin.castSucc Fin.castSucc = M4.submatrix Fin.castSucc Fin.castSucc := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd12 : (M1.submatrix Fin.castSucc (Fin.succAbove 2)).det =
      -h 0 * h 1 * h 4 * h 7 * lam1 * lam2 ^ 3 - h 0 * h 4 * h 6 * h 7 * lam1 * lam2 ^ 3 -
      h 1 * h 2 * h 6 * h 7 * lam1 * lam2 ^ 3 - h 1 * h 4 * h 6 * h 7 * lam1 * lam2 ^ 3 -
      h 2 * h 4 * h 6 * h 7 * lam1 * lam2 ^ 3 := by
    rw [h12_eq, det_fin_four_of]; ring
  have hd13 : (M1.submatrix Fin.castSucc (Fin.succAbove 3)).det =
      h 0 * h 1 * h 2 * h 5 * lam1 ^ 2 * lam2 ^ 2 + h 0 * h 1 * h 2 * h 6 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 1 * h 4 * h 5 * lam1 * lam2 ^ 3 + h 0 * h 1 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 1 * h 4 * h 6 * lam1 * lam2 ^ 3 + h 0 * h 2 * h 4 * h 5 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 2 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 4 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      h 1 * h 2 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 1 * h 4 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      h 2 * h 4 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 := by
    rw [h13_eq, det_fin_four_of]; ring
  have hd14 : (M1.submatrix Fin.castSucc Fin.castSucc).det =
      h 0 * h 1 * h 2 * h 5 * lam1 ^ 2 * lam2 ^ 2 + h 0 * h 1 * h 2 * h 6 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 1 * h 4 * h 5 * lam1 * lam2 ^ 3 + h 0 * h 1 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 1 * h 4 * h 6 * lam1 * lam2 ^ 3 + h 0 * h 1 * h 4 * h 7 * lam1 * lam2 ^ 3 +
      h 0 * h 2 * h 4 * h 5 * lam1 ^ 2 * lam2 ^ 2 + h 0 * h 2 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      h 0 * h 4 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 4 * h 5 * h 7 * lam1 * lam2 ^ 3 -
      h 1 * h 2 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 1 * h 2 * h 5 * h 7 * lam1 * lam2 ^ 3 -
      h 1 * h 4 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 1 * h 4 * h 5 * h 7 * lam1 * lam2 ^ 3 -
      h 2 * h 4 * h 5 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 2 * h 4 * h 5 * h 7 * lam1 * lam2 ^ 3 := by
    rw [h14_eq, det_fin_four_of]; ring
  have hd43 : (M4.submatrix Fin.castSucc (Fin.succAbove 3)).det =
      -h 0 * h 1 * h 2 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 1 * h 3 * h 4 * lam1 ^ 2 * lam2 ^ 2 -
      h 0 * h 1 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 1 * h 4 * h 6 * lam1 * lam2 ^ 3 +
      h 0 * h 2 * h 3 * h 4 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 2 * h 3 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      h 0 * h 2 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - 2 * h 0 * h 3 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      h 0 * h 3 * h 4 * h 6 * lam1 * lam2 ^ 3 - 2 * h 1 * h 2 * h 3 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      2 * h 1 * h 3 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 1 * h 3 * h 4 * h 6 * lam1 * lam2 ^ 3 -
      2 * h 2 * h 3 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 2 * h 3 * h 4 * h 6 * lam1 * lam2 ^ 3 := by
    rw [h43_eq, det_fin_four_of]; ring
  have hd44 : (M4.submatrix Fin.castSucc Fin.castSucc).det =
      h 0 * h 1 * h 2 * h 5 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 1 * h 3 * h 4 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 1 * h 4 * h 5 * lam1 * lam2 ^ 3 + h 0 * h 2 * h 3 * h 4 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 2 * h 3 * h 5 * lam1 ^ 2 * lam2 ^ 2 + h 0 * h 2 * h 4 * h 5 * lam1 ^ 2 * lam2 ^ 2 +
      h 0 * h 3 * h 4 * h 5 * lam1 ^ 2 * lam2 ^ 2 + h 0 * h 3 * h 4 * h 5 * lam1 * lam2 ^ 3 +
      2 * h 1 * h 2 * h 3 * h 5 * lam1 ^ 2 * lam2 ^ 2 + h 1 * h 3 * h 4 * h 5 * lam1 ^ 2 * lam2 ^ 2 +
      h 1 * h 3 * h 4 * h 5 * lam1 * lam2 ^ 3 + h 2 * h 3 * h 4 * h 5 * lam1 ^ 2 * lam2 ^ 2 +
      h 2 * h 3 * h 4 * h 5 * lam1 * lam2 ^ 3 := by
    rw [h44_eq, det_fin_four_of]; ring
  have hd53 : (M5.submatrix Fin.castSucc (Fin.succAbove 3)).det =
      -h 0 * h 1 * h 2 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 1 * h 3 * h 4 * lam1 ^ 2 * lam2 ^ 2 -
      h 0 * h 1 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 1 * h 4 * h 6 * lam1 * lam2 ^ 3 -
      h 0 * h 1 * h 4 * h 7 * lam1 * lam2 ^ 3 + h 0 * h 2 * h 3 * h 4 * lam1 ^ 2 * lam2 ^ 2 -
      h 0 * h 2 * h 3 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 2 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      2 * h 0 * h 3 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 0 * h 3 * h 4 * h 6 * lam1 * lam2 ^ 3 -
      h 0 * h 3 * h 4 * h 7 * lam1 * lam2 ^ 3 - 2 * h 1 * h 2 * h 3 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      2 * h 1 * h 3 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 - h 1 * h 3 * h 4 * h 6 * lam1 * lam2 ^ 3 -
      h 1 * h 3 * h 4 * h 7 * lam1 * lam2 ^ 3 - 2 * h 2 * h 3 * h 4 * h 6 * lam1 ^ 2 * lam2 ^ 2 -
      h 2 * h 3 * h 4 * h 6 * lam1 * lam2 ^ 3 - h 2 * h 3 * h 4 * h 7 * lam1 * lam2 ^ 3 := by
    rw [h53_eq, det_fin_four_of]; ring
  rw [hM1, hM4, hM5, h54_eq, hd12, hd13, hd14, hd43, hd44, hd53]
  change (-1 : ℝ) ^ (5 + 1) * (h 3 * lam1) * _ +
         (-1 : ℝ) ^ (5 + 4) * (-h 6 * lam1) * _ +
         (-1 : ℝ) ^ (5 + 5) * (-h 6 * lam1 - h 8 * lam1) * _ = a6Nf h lam1 lam2
  unfold a6Nf
  ring

private lemma exists_pos_real_eigenvalue_of_det_neg {A : Matrix (Fin 6) (Fin 6) ℝ}
    (hdet : A.det < 0) :
    ∃ r : ℝ, 0 < r ∧ (r • (1 : Matrix (Fin 6) (Fin 6) ℝ) - A).det = 0 := by
  have heval : ∀ r : ℝ, A.charpoly.eval r = (r • (1 : Matrix (Fin 6) (Fin 6) ℝ) - A).det := by
    intro r
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hmap := RingHom.map_det (Polynomial.evalRingHom r)
      (Matrix.scalar (Fin 6) Polynomial.X - A.map Polynomial.C)
    change (Polynomial.evalRingHom r)
      (Matrix.scalar (Fin 6) Polynomial.X - A.map Polynomial.C).det = _
    rw [hmap]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have h0 : A.charpoly.eval 0 < 0 := by
    rw [heval 0, zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin]
    have h1 : (-1 : ℝ) ^ 6 = 1 := by norm_num
    rw [h1, one_mul]
    exact hdet
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : 0 < A.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim A]
    norm_num
  have htend : Filter.Tendsto (fun r => A.charpoly.eval r) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg A.charpoly
      (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero]; exact_mod_cast hdeg)
      (by rw [hmon.leadingCoeff]; norm_num)
  have hev : ∀ᶠ r in Filter.atTop, (1 : ℝ) ≤ A.charpoly.eval r ∧ 0 < r :=
    (htend.eventually (Filter.eventually_ge_atTop (1 : ℝ))).and (Filter.eventually_gt_atTop (0 : ℝ))
  rcases hev.exists with ⟨R, hR1, hRpos⟩
  have hcont : ContinuousOn (fun r => A.charpoly.eval r) (Set.Icc 0 R) :=
    A.charpoly.continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (A.charpoly.eval 0) (A.charpoly.eval R) :=
    ⟨le_of_lt h0, by linarith⟩
  rcases intermediate_value_Icc (le_of_lt hRpos) hcont hmem with ⟨r, ⟨hr0, _⟩, hroot⟩
  have hrpos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨r, hrpos, by rw [← heval r]; exact hroot⟩

/-! ### Theorem 5: Full Irreversible Network N_f Erratum Refutation & Candidate Refutation -/

private lemma NFull_EfCorrect_eq_zero : NFull * EfCorrect = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [NFull, EfCorrect, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma Wf_NFull_eq_zero : Wf * NFull = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Wf, NFull, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma Qf_Pf_eq_one : Qf * Pf = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Qf, Pf, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma Pf_Qf_eq_one : Pf * Qf = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Qf, Pf, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma EfCorrect_mulVec (lam1 lam2 : ℝ) :
    EfCorrect.mulVec ![lam1, lam2] =
      ![lam1, 0, lam1, lam2, 0, lam2, lam2, 0, lam2, lam1, 0, lam1] := by
  ext k; fin_cases k <;> simp [EfCorrect, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma convexJacobian_Nf_rows012 (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i : Fin 3, ∀ j : Fin 9,
      convexJacobian NFull YFull EfCorrect h ![lam1, lam2] (Fin.castAdd 6 i) j =
        JfPrinted h lam1 lam2 (Fin.castAdd 6 i) j := by
  intro i j; rw [convexJacobian_apply, EfCorrect_mulVec]
  fin_cases i <;> fin_cases j <;>
    simp [NFull, YFull, JfPrinted, Fin.sum_univ_succ, Fin.castAdd] <;> ring

private lemma convexJacobian_Nf_rows345 (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i : Fin 3, ∀ j : Fin 9,
      convexJacobian NFull YFull EfCorrect h ![lam1, lam2] (Fin.castAdd 3 (Fin.natAdd 3 i)) j =
        JfPrinted h lam1 lam2 (Fin.castAdd 3 (Fin.natAdd 3 i)) j := by
  intro i j; rw [convexJacobian_apply, EfCorrect_mulVec]
  fin_cases i <;> fin_cases j <;>
    simp [NFull, YFull, JfPrinted, Fin.sum_univ_succ, Fin.castAdd, Fin.natAdd] <;> ring

private lemma convexJacobian_Nf_rows678 (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i : Fin 3, ∀ j : Fin 9,
      convexJacobian NFull YFull EfCorrect h ![lam1, lam2] (Fin.natAdd 6 i) j =
        JfPrinted h lam1 lam2 (Fin.natAdd 6 i) j := by
  intro i j; rw [convexJacobian_apply, EfCorrect_mulVec]
  fin_cases i <;> fin_cases j <;>
    simp [NFull, YFull, JfPrinted, Fin.sum_univ_succ, Fin.natAdd] <;> ring

private lemma convexJacobian_Nf_eq (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    convexJacobian NFull YFull EfCorrect h ![lam1, lam2] = JfPrinted h lam1 lam2 := by
  ext i j
  fin_cases i
  · exact convexJacobian_Nf_rows012 h lam1 lam2 0 j
  · exact convexJacobian_Nf_rows012 h lam1 lam2 1 j
  · exact convexJacobian_Nf_rows012 h lam1 lam2 2 j
  · exact convexJacobian_Nf_rows345 h lam1 lam2 0 j
  · exact convexJacobian_Nf_rows345 h lam1 lam2 1 j
  · exact convexJacobian_Nf_rows345 h lam1 lam2 2 j
  · exact convexJacobian_Nf_rows678 h lam1 lam2 0 j
  · exact convexJacobian_Nf_rows678 h lam1 lam2 1 j
  · exact convexJacobian_Nf_rows678 h lam1 lam2 2 j

private lemma Qf_Jf_Pf_top_zero (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i : Fin 3, ∀ j : Fin 9, (Qf * JfPrinted h lam1 lam2 * Pf) (Fin.castAdd 6 i) j = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [Qf, Pf, JfPrinted, Matrix.mul_apply, Fin.sum_univ_succ, Fin.castAdd] <;> ring

private lemma Qf_Jf_Pf_bot_012 (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i : Fin 3, ∀ j : Fin 6,
      (Qf * JfPrinted h lam1 lam2 * Pf) (Fin.natAdd 3 (Fin.castAdd 3 i)) (Fin.natAdd 3 j) =
        JfRed h lam1 lam2 (Fin.castAdd 3 i) j := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [Qf, Pf, JfPrinted, JfRed, Matrix.mul_apply, Fin.sum_univ_succ, Fin.natAdd, Fin.castAdd] <;> ring

private lemma Qf_Jf_Pf_bot_345 (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i : Fin 3, ∀ j : Fin 6,
      (Qf * JfPrinted h lam1 lam2 * Pf) (Fin.natAdd 3 (Fin.natAdd 3 i)) (Fin.natAdd 3 j) =
        JfRed h lam1 lam2 (Fin.natAdd 3 i) j := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [Qf, Pf, JfPrinted, JfRed, Matrix.mul_apply, Fin.sum_univ_succ, Fin.natAdd] <;> ring

private lemma Qf_Jf_Pf_bot_eq (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) :
    ∀ i j : Fin 6, (Qf * JfPrinted h lam1 lam2 * Pf) (Fin.natAdd 3 i) (Fin.natAdd 3 j) =
      JfRed h lam1 lam2 i j := by
  intro i j
  fin_cases i
  · exact Qf_Jf_Pf_bot_012 h lam1 lam2 0 j
  · exact Qf_Jf_Pf_bot_012 h lam1 lam2 1 j
  · exact Qf_Jf_Pf_bot_012 h lam1 lam2 2 j
  · exact Qf_Jf_Pf_bot_345 h lam1 lam2 0 j
  · exact Qf_Jf_Pf_bot_345 h lam1 lam2 1 j
  · exact Qf_Jf_Pf_bot_345 h lam1 lam2 2 j

theorem solution_full_irreversible_erratum_and_candidate_refutation :
    StatementFullIrreversibleErratumAndCandidateRefutation := by
  have h41 : (NFull * EfPrinted) 4 1 = -1 := by
    simp [NFull, EfPrinted, Matrix.mul_apply, Fin.sum_univ_succ]
  have h71 : (NFull * EfPrinted) 7 1 = -1 := by
    simp [NFull, EfPrinted, Matrix.mul_apply, Fin.sum_univ_succ]
  have hNE_ne : NFull * EfPrinted ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 4) 1
    rw [h41] at this
    norm_num at this
  refine ⟨⟨h41, h71, hNE_ne⟩, ?_,
    ⟨NFull_EfCorrect_eq_zero, Wf_NFull_eq_zero, Qf_Pf_eq_one, Pf_Qf_eq_one⟩, ?_, ?_⟩
  · -- (a2) Entry mismatches of printed E_f^T vs J_f
    intro h lam1 lam2
    constructor <;>
      (rw [convexJacobian_apply]
       simp [NFull, YFull, EfPrinted, JfPrinted, Matrix.mulVec, dotProduct,
         Fin.sum_univ_succ]; ring)
  · -- (b2) Corrected E_f^T yields JfPrinted identically, 9x9 -> 6x6 block reduction, and det(JfRed) = a6Nf
    intro h lam1 lam2
    exact ⟨convexJacobian_Nf_eq h lam1 lam2,
           Qf_Jf_Pf_top_zero h lam1 lam2,
           Qf_Jf_Pf_bot_eq h lam1 lam2,
           det_JfRed_eq_a6Nf h lam1 lam2⟩
  · -- (c) Candidate point refutation: a6Nf hStarNf 1 1 < 0 and positive real eigenvalue
    have ha6_neg : a6Nf hStarNf 1 1 < 0 := by
      unfold a6Nf hStarNf
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    refine ⟨ha6_neg, ?_⟩
    apply exists_pos_real_eigenvalue_of_det_neg
    rw [det_JfRed_eq_a6Nf]
    exact ha6_neg

end BioProblems.DoublePhosphorylationHopf
