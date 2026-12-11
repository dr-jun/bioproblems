import BioProblems.Statements.HairFollicleStemCellStability

/-!
# Verified Proofs for Hair Follicle Stem Cell Regeneration Stability

Machine-checked Lean 4 proofs of:
1. Exact 4×4 Jacobian characteristic factorization (`solution_char_poly`).
2. Universal Routh-Hurwitz stability under `h_ORS ≥ ν_ORS` (`solution_universal_stability`).
3. Slow-recruitment destabilization counterexample sharpening Lemma 2 of Duran et al. (2022)
   (`solution_slow_recruitment_instability`).
-/

namespace BioProblems.Proofs.HairFollicleStemCellStability

open BioProblems.Statements.HairFollicleStemCellStability

private lemma hillDenom_pos (p : HFParams) : 0 < hillDenom p := by
  unfold hillDenom
  have hpow : 0 < p.EMx ^ p.n1 := Real.rpow_pos_of_pos p.h_EMx p.n1
  have hmul : 0 < p.a1 * p.EMx ^ p.n1 := mul_pos p.h_a1 hpow
  linarith

private lemma eRate_pos (p : HFParams) : 0 < eRate p := by
  unfold eRate
  exact div_pos (mul_pos p.h_CORS p.h_vORS) p.h_Eq

private lemma mRate_pos (p : HFParams) : 0 < mRate p := by
  unfold mRate
  exact div_pos (mul_pos p.h_CORS p.h_vORS) p.h_EMx

private lemma bEntry_pos (p : HFParams) : 0 < bEntry p := by
  unfold bEntry
  exact div_pos (mul_pos p.h_n1 (mRate_pos p)) (hillDenom_pos p)

theorem solution_char_poly : TargetCharPoly := by
  intro p lam
  set M : Matrix (Fin 4) (Fin 4) ℝ := lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jacobian p
  rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
  have h30 : M 3 0 = 0 := by simp [M, jacobian]
  have h31 : M 3 1 = 0 := by simp [M, jacobian]
  have h32 : M 3 2 = 0 := by simp [M, jacobian]
  have h33 : M 3 3 = lam + p.d := by simp [M, jacobian]
  have hsub :
      M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) =
        !![lam, -p.hORS, 0;
           eRate p, lam + p.hORS, -bEntry p;
           -eRate p, -p.vORS, lam + (bEntry p + mRate p)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, jacobian, Fin.succAbove]
    ring
  rw [h30, h31, h32, h33, hsub]
  simp only [mul_zero, zero_mul, zero_add]
  rw [Matrix.det_fin_three]
  simp [coeffC2, coeffC1, coeffC0]
  ring

theorem solution_universal_stability : TargetUniversalStability := by
  intro p hge
  have hh : 0 < p.hORS := p.h_hORS
  have he : 0 < eRate p := eRate_pos p
  have hm : 0 < mRate p := mRate_pos p
  have hb : 0 < bEntry p := bEntry_pos p
  have hdiff : 0 ≤ p.hORS - p.vORS := sub_nonneg.mpr hge
  refine ⟨p.h_d, ?_, ?_, ?_, ?_⟩
  · unfold coeffC2
    linarith
  · unfold coeffC1
    have h1 : 0 < p.hORS * eRate p := mul_pos hh he
    have h2 : 0 < p.hORS * mRate p := mul_pos hh hm
    have h3 : 0 ≤ bEntry p * (p.hORS - p.vORS) := mul_nonneg (le_of_lt hb) hdiff
    linarith
  · unfold coeffC0
    exact mul_pos (mul_pos hh he) hm
  · unfold routhDelta2 coeffC2 coeffC1 coeffC0
    have hident :
        (p.hORS + mRate p + bEntry p) *
            (p.hORS * eRate p + p.hORS * mRate p + bEntry p * (p.hORS - p.vORS)) -
          p.hORS * eRate p * mRate p =
        p.hORS ^ 2 * eRate p + p.hORS ^ 2 * mRate p + p.hORS * mRate p ^ 2 +
          bEntry p * p.hORS * eRate p + bEntry p * p.hORS * mRate p +
          (p.hORS + mRate p + bEntry p) * bEntry p * (p.hORS - p.vORS) := by
      ring
    rw [hident]
    have t1 : 0 < p.hORS ^ 2 * eRate p := mul_pos (sq_pos_of_pos hh) he
    have t2 : 0 < p.hORS ^ 2 * mRate p := mul_pos (sq_pos_of_pos hh) hm
    have t3 : 0 < p.hORS * mRate p ^ 2 := mul_pos hh (sq_pos_of_pos hm)
    have t4 : 0 < bEntry p * p.hORS * eRate p := mul_pos (mul_pos hb hh) he
    have t5 : 0 < bEntry p * p.hORS * mRate p := mul_pos (mul_pos hb hh) hm
    have t6 : 0 ≤ (p.hORS + mRate p + bEntry p) * bEntry p * (p.hORS - p.vORS) :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt hb)) hdiff
    linarith

theorem solution_slow_recruitment_instability : TargetSlowRecruitmentInstability := by
  refine ⟨?_, ?_, ?_⟩
  · intro r1 r2 r3 h1 h2 h3
    nlinarith
  · intro a b w ha hb
    nlinarith [sq_nonneg b, sq_nonneg w]
  · refine ⟨{
      hORS := 1, CORS := 1, vORS := 10, vMx := 20, Eq := 10, EMx := 1, a1 := 1, n1 := 2, d := 1
      h_hORS := by norm_num
      h_CORS := by norm_num
      h_vORS := by norm_num
      h_vMx := by norm_num
      h_Eq := by norm_num
      h_EMx := by norm_num
      h_a1 := by norm_num
      h_n1 := by norm_num
      h_d := by norm_num
      h_p1_feasible := by norm_num
      h_r_feasible := by norm_num
    }, rfl, by norm_num, ?_, ?_⟩
    · simp only [coeffC1, eRate, mRate, bEntry, hillDenom]
      norm_num
    · simp only [routhDelta2, coeffC2, coeffC1, coeffC0, eRate, mRate, bEntry, hillDenom]
      norm_num

end BioProblems.Proofs.HairFollicleStemCellStability
