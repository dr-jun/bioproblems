import BioProblems.Statements.BalancedNetworksSTDP

/-!
# Proofs for Balanced Networks Under Spike-Time Dependent Plasticity

Complete machine-checked Lean 4 proofs for Alan Eric Akil, Robert Rosenbaum,
and Krešimir Josić (2021), *PLoS Computational Biology* 17(5): e1008958
(DOI:10.1371/journal.pcbi.1008958, PMC8143429, PMID:33979336).
-/

namespace BioProblems.BalancedNetworksSTDP

/-! ## Theorem 1: Balanced rates, covariances, Neumann perturbation, and Eq. `(19)` audit -/

private lemma sum_fin_two_mul (m : ℕ) (f : ℕ → ℝ) :
    (∑ k : Fin (2 * m), f k.val) = ∑ i : Fin m, (f (2 * i.val) + f (2 * i.val + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hstep : (∑ k : Fin (2 * (m + 1)), f k.val) =
        (∑ k : Fin (2 * m), f k.val) + (f (2 * m) + f (2 * m + 1)) := by
      have h1 : (∑ k : Fin (2 * (m + 1)), f k.val) =
          ∑ k : Fin ((2 * m + 1) + 1), f k.val :=
        Finset.sum_equiv (finCongr hmul) (fun _ => by simp) (fun _ _ => rfl)
      rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
    rw [hstep, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

theorem solution_balanced_rates_covariances_and_neumann_perturbation :
    StatementBalancedRatesCovariancesAndNeumannPerturbation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w_ee w_ei w_ie w_ii w_ex w_ix r_x hwee hwei hwie hwii hwex hwix hrx
    have hneg_ei : 0 < -w_ei := by linarith
    have hneg_ii : 0 < -w_ii := by linarith
    have hdiv_neg : w_ei / w_ii = (-w_ei) / (-w_ii) := by field_simp [ne_of_lt hwii]
    refine ⟨?_, ?_⟩
    · intro hdet
      ext i
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · simp only [mat2, balRateVec, vec2, balRateE, balRateI, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hdet]
        unfold balDet; ring
      · simp only [mat2, balRateVec, vec2, balRateE, balRateI, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hdet]
        unfold balDet; ring
    · constructor
      · rintro ⟨h1, h2⟩
        rw [hdiv_neg, gt_iff_lt, div_lt_div_iff₀ hneg_ii hwix] at h1
        rw [hdiv_neg, gt_iff_lt, div_lt_div_iff₀ hwie hneg_ii] at h2
        have hdet : 0 < balDet w_ee w_ei w_ie w_ii := by
          unfold balDet; nlinarith
        have hnum_e : 0 < w_ei * w_ix - w_ii * w_ex := by nlinarith
        have hnum_i : 0 < w_ie * w_ex - w_ee * w_ix := by
          have h12 : w_ee / w_ie < w_ex / w_ix := by
            have h1' : (-w_ei) / (-w_ii) < w_ex / w_ix :=
              (div_lt_div_iff₀ hneg_ii hwix).mpr h1
            have h2' : w_ee / w_ie < (-w_ei) / (-w_ii) :=
              (div_lt_div_iff₀ hwie hneg_ii).mpr h2
            linarith
          have hmul := (div_lt_div_iff₀ hwie hwix).mp h12
          linarith
        refine ⟨hdet, ?_, ?_⟩
        · unfold balRateE; exact div_pos (mul_pos hrx hnum_e) hdet
        · unfold balRateI; exact div_pos (mul_pos hrx hnum_i) hdet
      · rintro ⟨hdet, hre, _⟩
        have hnum_e : 0 < w_ei * w_ix - w_ii * w_ex := by
          unfold balRateE at hre
          have hmul : 0 < r_x * (w_ei * w_ix - w_ii * w_ex) :=
            (div_pos_iff_of_pos_right hdet).mp hre
          exact pos_of_mul_pos_right hmul (le_of_lt hrx)
        unfold balDet at hdet
        constructor
        · rw [hdiv_neg, gt_iff_lt, div_lt_div_iff₀ hneg_ii hwix]; linarith
        · rw [hdiv_neg, gt_iff_lt, div_lt_div_iff₀ hwie hneg_ii]; linarith
  · intro w_ee1 w_ee2 w_ei w_ie w_ii w_ex w_ix r_x hwee1 hlt hwei hwie hwii hwex hwix hrx hdet2 hbal1
    have hneg_ii : 0 < -w_ii := by linarith
    have hdet_lt : balDet w_ee2 w_ei w_ie w_ii < balDet w_ee1 w_ei w_ie w_ii := by
      unfold balDet; nlinarith
    have hdet1 : 0 < balDet w_ee1 w_ei w_ie w_ii := by linarith
    have hdiv_neg : w_ei / w_ii = (-w_ei) / (-w_ii) := by field_simp [ne_of_lt hwii]
    have hnum_e : 0 < w_ei * w_ix - w_ii * w_ex := by
      rw [hdiv_neg, gt_iff_lt, div_lt_div_iff₀ hneg_ii hwix] at hbal1
      linarith
    have hre1 : 0 < balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x := by
      unfold balRateE; exact div_pos (mul_pos hrx hnum_e) hdet1
    have hdiff_e :
        balRateE w_ee2 w_ei w_ie w_ii w_ex w_ix r_x - balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x =
          (w_ee2 - w_ee1) * (-w_ii) * balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x /
            balDet w_ee2 w_ei w_ie w_ii := by
      unfold balRateE
      have hd1 : balDet w_ee1 w_ei w_ie w_ii ≠ 0 := ne_of_gt hdet1
      have hd2 : balDet w_ee2 w_ei w_ie w_ii ≠ 0 := ne_of_gt hdet2
      field_simp [hd1, hd2]
      unfold balDet; ring
    have hdiff_i :
        balRateI w_ee2 w_ei w_ie w_ii w_ex w_ix r_x - balRateI w_ee1 w_ei w_ie w_ii w_ex w_ix r_x =
          (w_ee2 - w_ee1) * w_ie * balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x /
            balDet w_ee2 w_ei w_ie w_ii := by
      unfold balRateI balRateE
      have hd1 : balDet w_ee1 w_ei w_ie w_ii ≠ 0 := ne_of_gt hdet1
      have hd2 : balDet w_ee2 w_ei w_ie w_ii ≠ 0 := ne_of_gt hdet2
      field_simp [hd1, hd2]
      unfold balDet; ring
    have hpos_de : 0 < (w_ee2 - w_ee1) * (-w_ii) * balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x /
        balDet w_ee2 w_ei w_ie w_ii := by
      have hsub : 0 < w_ee2 - w_ee1 := by linarith
      positivity
    have hpos_di : 0 < (w_ee2 - w_ee1) * w_ie * balRateE w_ee1 w_ei w_ie w_ii w_ex w_ix r_x /
        balDet w_ee2 w_ei w_ie w_ii := by
      have hsub : 0 < w_ee2 - w_ee1 := by linarith
      positivity
    exact ⟨hdet1, hdet_lt, hdiff_e, hdiff_i, by linarith, by linarith⟩
  · intro N T_win w_ee w_ei w_ie w_ii w_ex w_ix r_x c_x q_x F_e F_i q_e q_i
      hN hTwin hrx hcx hqx hdet
    dsimp only
    have hNne : N ≠ 0 := ne_of_gt hN
    have hrxne : r_x ≠ 0 := ne_of_gt hrx
    have hqxne : q_x ≠ 0 := ne_of_gt hqx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      revert i j
      rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
        (simp only [spikeCountCov, gammaCorr, balInv, balRateVec, balRateE, balRateI, vec2, mat2,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
         field_simp [hNne, hrxne, hdet]; ring)
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    · simp only [Matrix.det_fin_two, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    · intro x
      have hquad : dotProduct x
          (((c_x * T_win / r_x) • Matrix.vecMulVec
            (balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x)
            (balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x)).mulVec x) =
          (c_x * T_win / r_x) *
            (balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 0 * x 0 +
             balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 1 * x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Fin.sum_univ_two]
        ring
      rw [hquad]
      positivity
    · ext i j
      revert i j
      rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
        (simp only [spikeCountCov, gammaAsync, balInv, balRateVec, balRateE, balRateI, vec2, mat2,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
         field_simp [hNne, hrxne, hqxne, hdet]; ring)
  · intro n W0 W0inv dW WpInv _ hW0L hWpR _
    dsimp only
    set H := W0inv * dW
    have hW0inv_eq : W0inv = (1 + H) * WpInv := by
      have hfac : 1 + H = W0inv * (W0 + dW) := by
        dsimp only [H]
        rw [Matrix.mul_add, hW0L]
      rw [hfac, Matrix.mul_assoc, hWpR, Matrix.mul_one]
    have hprod : (1 - H) * W0inv = WpInv - H * H * WpInv := by
      rw [hW0inv_eq, ← Matrix.mul_assoc]
      have hdiffsq : (1 - H) * (1 + H) = 1 - H * H := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul]
        abel
      rw [hdiffsq, Matrix.sub_mul, Matrix.one_mul]
    rw [hprod]
    abel
  · intro w_ee w_ei w_ie w_ii w_ex w_ix r_x delta
      hwee hwei hwie hwii hwex hwix hrx hdelta hdetp hbal1
    dsimp only
    have hneg_ii : 0 < -w_ii := by linarith
    have hdet0 : 0 < balDet w_ee w_ei w_ie w_ii := by
      unfold balDet at hdetp ⊢; nlinarith
    have hd0ne : balDet w_ee w_ei w_ie w_ii ≠ 0 := ne_of_gt hdet0
    have hdp_eq : balDet (w_ee + delta) w_ei w_ie w_ii =
        balDet w_ee w_ei w_ie w_ii * (1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii) := by
      field_simp [hd0ne]
      unfold balDet; ring
    have heps_neg : delta * w_ii / balDet w_ee w_ei w_ie w_ii < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdelta hwii) hdet0
    have h1peps_pos : 0 < 1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii := by
      have : 0 < balDet w_ee w_ei w_ie w_ii * (1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii) := by
        rwa [← hdp_eq]
      exact pos_of_mul_pos_right this (le_of_lt hdet0)
    have heps_gt : -1 < delta * w_ii / balDet w_ee w_ei w_ie w_ii := by linarith
    have h1peps_ne : 1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii ≠ 0 := ne_of_gt h1peps_pos
    have hdiv_neg : w_ei / w_ii = (-w_ei) / (-w_ii) := by field_simp [ne_of_lt hwii]
    have hnum_e : 0 < w_ei * w_ix - w_ii * w_ex := by
      rw [hdiv_neg, gt_iff_lt, div_lt_div_iff₀ hneg_ii hwix] at hbal1; linarith
    have hr0_pos : 0 < balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 0 := by
      simp only [balRateVec, vec2, Matrix.cons_val_zero]
      unfold balRateE
      exact div_pos (mul_pos hrx hnum_e) hdet0
    have hre_ex :
        balRateVec (w_ee + delta) w_ei w_ie w_ii w_ex w_ix r_x 0 =
          balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 0 /
            (1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii) := by
      simp only [balRateVec, vec2, balRateE, Matrix.cons_val_zero]
      rw [hdp_eq]
      field_simp [hd0ne, h1peps_ne]
    have hre_ne :
        ((1 - balInv w_ee w_ei w_ie w_ii * mat2 delta 0 0 0) * balInv w_ee w_ei w_ie w_ii).mulVec
            (-(r_x • vec2 w_ex w_ix)) 0 =
          (1 - delta * w_ii / balDet w_ee w_ei w_ie w_ii) *
            balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 0 := by
      simp only [balInv, mat2, balRateVec, vec2, balRateE, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      norm_num
      field_simp [hd0ne]
      ring
    have hsum_ne : balDet w_ee w_ei w_ie w_ii + delta * w_ii ≠ 0 := by
      have hrew : balDet w_ee w_ei w_ie w_ii + delta * w_ii = balDet (w_ee + delta) w_ei w_ie w_ii := by
        unfold balDet; ring
      rw [hrew]; exact ne_of_gt hdetp
    have hgap_e :
        balRateVec (w_ee + delta) w_ei w_ie w_ii w_ex w_ix r_x 0 -
            ((1 - balInv w_ee w_ei w_ie w_ii * mat2 delta 0 0 0) *
              balInv w_ee w_ei w_ie w_ii).mulVec (-(r_x • vec2 w_ex w_ix)) 0 =
          (delta * w_ii / balDet w_ee w_ei w_ie w_ii) ^ 2 /
            (1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii) *
            balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 0 := by
      rw [hre_ex, hre_ne]
      field_simp [hd0ne, h1peps_ne, hsum_ne]
      ring
    have hgap_e_pos :
        0 < balRateVec (w_ee + delta) w_ei w_ie w_ii w_ex w_ix r_x 0 -
          ((1 - balInv w_ee w_ei w_ie w_ii * mat2 delta 0 0 0) *
            balInv w_ee w_ei w_ie w_ii).mulVec (-(r_x • vec2 w_ex w_ix)) 0 := by
      rw [hgap_e]
      have hsq : 0 < (delta * w_ii / balDet w_ee w_ei w_ie w_ii) ^ 2 :=
        sq_pos_of_neg heps_neg
      positivity
    have hgap_i :
        balRateVec (w_ee + delta) w_ei w_ie w_ii w_ex w_ix r_x 1 -
            ((1 - balInv w_ee w_ei w_ie w_ii * mat2 delta 0 0 0) *
              balInv w_ee w_ei w_ie w_ii).mulVec (-(r_x • vec2 w_ex w_ix)) 1 =
          delta * w_ie * -(delta * w_ii / balDet w_ee w_ei w_ie w_ii) /
            (balDet w_ee w_ei w_ie w_ii * (1 + delta * w_ii / balDet w_ee w_ei w_ie w_ii)) *
            balRateVec w_ee w_ei w_ie w_ii w_ex w_ix r_x 0 := by
      simp only [balInv, mat2, balRateVec, vec2, balRateE, balRateI, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      norm_num
      rw [hdp_eq]
      field_simp [hd0ne, h1peps_ne, hsum_ne]
      unfold balDet; ring
    have hgap_i_pos :
        0 < balRateVec (w_ee + delta) w_ei w_ie w_ii w_ex w_ix r_x 1 -
          ((1 - balInv w_ee w_ei w_ie w_ii * mat2 delta 0 0 0) *
            balInv w_ee w_ei w_ie w_ii).mulVec (-(r_x • vec2 w_ex w_ix)) 1 := by
      rw [hgap_i]
      have hneps : 0 < -(delta * w_ii / balDet w_ee w_ei w_ie w_ii) := by linarith
      positivity
    exact ⟨heps_gt, heps_neg, hre_ex, hre_ne, hgap_e, hgap_e_pos, hgap_i, hgap_i_pos⟩
  · refine ⟨?_, by norm_num, by norm_num⟩
    intro m hm
    dsimp only
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hKm1_ne : ((2 * m : ℕ) : ℝ) - 1 ≠ 0 := by
      push_cast
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hmean : sampleMean (fun k : Fin (2 * m) => if k.val % 2 = 0 then (1 : ℝ) else 0) = 1 / 2 := by
      unfold sampleMean
      rw [sum_fin_two_mul m (fun n => if n % 2 = 0 then (1 : ℝ) else 0)]
      have hsimp : ∀ i : Fin m,
          ((if (2 * i.val) % 2 = 0 then (1 : ℝ) else 0) +
           (if (2 * i.val + 1) % 2 = 0 then (1 : ℝ) else 0)) = 1 := fun i => by
        have h1 : (2 * i.val) % 2 = 0 := by omega
        simp [h1]
      simp_rw [hsimp]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      field_simp [hm_ne]
    have hcov_pr : sampleCovPrintedEq19
        (fun k : Fin (2 * m) => if k.val % 2 = 0 then (1 : ℝ) else 0)
        (fun k : Fin (2 * m) => if k.val % 2 = 0 then (1 : ℝ) else 0) = (m : ℝ) / 2 := by
      unfold sampleCovPrintedEq19
      rw [hmean]
      rw [sum_fin_two_mul m (fun n =>
        ((if n % 2 = 0 then (1 : ℝ) else 0) - 1 / 2) *
        ((if n % 2 = 0 then (1 : ℝ) else 0) - 1 / 2))]
      have hsimp : ∀ i : Fin m,
          (((if (2 * i.val) % 2 = 0 then (1 : ℝ) else 0) - 1 / 2) *
            ((if (2 * i.val) % 2 = 0 then (1 : ℝ) else 0) - 1 / 2) +
           ((if (2 * i.val + 1) % 2 = 0 then (1 : ℝ) else 0) - 1 / 2) *
            ((if (2 * i.val + 1) % 2 = 0 then (1 : ℝ) else 0) - 1 / 2)) = 1 / 2 := fun i => by
        have h1 : (2 * i.val) % 2 = 0 := by omega
        simp [h1]; ring
      simp_rw [hsimp]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcov_mle : sampleCovMLE
        (fun k : Fin (2 * m) => if k.val % 2 = 0 then (1 : ℝ) else 0)
        (fun k : Fin (2 * m) => if k.val % 2 = 0 then (1 : ℝ) else 0) = 1 / 4 := by
      unfold sampleCovMLE
      rw [hcov_pr]
      push_cast
      field_simp [hm_ne]
      norm_num
    refine ⟨hmean, hcov_pr, hcov_mle, ?_, ?_⟩
    · unfold sampleCovUnbiased
      field_simp [hKm1_ne]
    · intro hm2
      rw [hcov_mle, hcov_pr]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith

/-! ## Theorem 2: Eligibility-trace kernel, Hermitian CSD, Table 1, and Eq. `(12)`/`(15)` errata -/

theorem solution_stdp_kernel_averaging_table1_and_eq12_eq15_errata :
    StatementSTDPKernelAveragingTable1AndEq12Eq15Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau htau
    have htaune : tau ≠ 0 := ne_of_gt htau
    have hderiv : ∀ t : ℝ, HasDerivAt (stdpKernel tau) (-(1 / tau) * stdpKernel tau t) t := by
      intro t
      unfold stdpKernel
      have hlin : HasDerivAt (fun x : ℝ => -x / tau) (-(1 : ℝ) / tau) t :=
        (hasDerivAt_id t).neg.div_const tau
      have hexp := hlin.exp
      convert hexp using 1
      ring
    have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, stdpKernel tau t = tau * (1 - Real.exp (-T / tau)) := by
      intro T
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun x : ℝ => -tau * Real.exp (-x / tau)) (stdpKernel tau t) t := by
        intro t _
        have hd : HasDerivAt (fun x : ℝ => -tau * stdpKernel tau x)
            (-tau * (-(1 / tau) * stdpKernel tau t)) t := (hderiv t).const_mul (-tau)
        have hval : -tau * (-(1 / tau) * stdpKernel tau t) = stdpKernel tau t := by
          field_simp [htaune]
        rw [hval] at hd
        exact hd
      have hcont : Continuous (stdpKernel tau) := by
        unfold stdpKernel
        exact Real.continuous_exp.comp (continuous_neg.div_const tau)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 T)]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      ring
    have htend : Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, stdpKernel tau t)
        Filter.atTop (nhds tau) := by
      simp_rw [hint]
      have hneg_inv : -(1 / tau) < 0 := by
        have hinv : 0 < 1 / tau := by positivity
        linarith
      have hlin : Filter.Tendsto (fun T : ℝ => -T / tau) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun T : ℝ => T * (-(1 / tau))) Filter.atTop Filter.atBot :=
          Filter.Tendsto.atTop_mul_const_of_neg hneg_inv Filter.tendsto_id
        refine h1.congr (fun T => by ring)
      have hexp : Filter.Tendsto (fun T : ℝ => Real.exp (-T / tau)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hsub : Filter.Tendsto (fun T : ℝ => tau * (1 - Real.exp (-T / tau)))
          Filter.atTop (nhds (tau * (1 - 0))) :=
        (hexp.const_sub 1).const_mul tau
      simpa using hsub
    refine ⟨by simp [stdpKernel], hderiv, hint, htend, ?_⟩
    intro f
    have hns_any : ∀ g : ℝ,
        Complex.normSq (1 + Complex.I * (2 * (Real.pi : ℂ) * (g : ℂ) * (tau : ℂ))) =
          1 + (2 * Real.pi * g * tau) ^ 2 := fun g => by
      rw [Complex.normSq_apply]
      have hre_g : (1 + Complex.I * (2 * (Real.pi : ℂ) * (g : ℂ) * (tau : ℂ))).re = 1 := by
        simp
      have him_g : (1 + Complex.I * (2 * (Real.pi : ℂ) * (g : ℂ) * (tau : ℂ))).im =
          2 * Real.pi * g * tau := by
        simp
      rw [hre_g, him_g]; ring
    have hre_any : ∀ g : ℝ,
        (stdpKernelFT tau g).re = tau / (1 + (2 * Real.pi * g * tau) ^ 2) := fun g => by
      unfold stdpKernelFT
      rw [Complex.div_re, hns_any g]
      simp
    have him_any : ∀ g : ℝ,
        (stdpKernelFT tau g).im = -(2 * Real.pi * g * tau ^ 2) / (1 + (2 * Real.pi * g * tau) ^ 2) :=
      fun g => by
        unfold stdpKernelFT
        rw [Complex.div_im, hns_any g]
        simp
        ring
    have hre := hre_any f
    have him := him_any f
    have hre_neg : (stdpKernelFT tau (-f)).re = (stdpKernelFT tau f).re := by
      rw [hre_any (-f), hre_any f]; ring_nf
    have him_neg : (stdpKernelFT tau (-f)).im = -(stdpKernelFT tau f).im := by
      rw [him_any (-f), him_any f]; ring_nf
    have hns_ft : Complex.normSq (stdpKernelFT tau f) =
        tau ^ 2 / (1 + (2 * Real.pi * f * tau) ^ 2) := by
      unfold stdpKernelFT
      rw [Complex.normSq_div, Complex.normSq_ofReal, hns_any f]
      ring
    refine ⟨hre, him, by rw [hre]; positivity, hre_neg, him_neg, ?_, ?_, hns_ft⟩
    · unfold stdpKernelFT; simp
    · unfold stdpKernelFT; simp
  · intro zK zG
    constructor
    · apply Complex.ext <;> (simp; ring)
    · apply Complex.ext
      · simp; ring
      · simp
  · intro eta A0 tau A_post A_pre B_pp B_pk B_kp B_kk r_a r_b I_pp I_pk I_kp I_kk
    dsimp only
    unfold stdpMeanFieldRole
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro eta tau A_post B_pk r_e I_ee heta hApost hre
    dsimp only
    unfold stdpMeanFieldRole stdpMeanFieldHomoCollapsed
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and]
    have hdiff :
        eta * (0 + ((0 * r_e / 2 + 0 * (tau * r_e * r_e + I_ee)) +
            (0 * r_e / 2 + 0 * (tau * r_e * r_e + I_ee)) +
          ((A_post * r_e / 2 + B_pk * (tau * r_e * r_e + I_ee)) +
            (A_post * r_e / 2 + 0 * (tau * r_e * r_e + I_ee))))) -
          eta * (0 + (A_post * r_e / 2 + B_pk * (tau * r_e * r_e + I_ee))) =
        eta * (A_post * r_e / 2) := by ring
    refine ⟨hdiff, ?_⟩
    intro heq
    have h0 : eta * (A_post * r_e / 2) = 0 := by rw [← hdiff, heq, sub_self]
    have hne : eta * (A_post * r_e / 2) ≠ 0 := by
      apply mul_ne_zero heta
      apply div_ne_zero (mul_ne_zero hApost hre) (by norm_num)
    exact hne h0
  · intro eta_ee J_max J_ee tau r_e I_ee
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold stdpMeanFieldRole
      simp only [Fintype.sum_bool]
      ring
    · unfold stdpMeanFieldRole
      simp only [Fintype.sum_bool]
      ring
    · unfold stdpMeanFieldRole weightDepHebbianMF
      simp only [Fintype.sum_bool]
      ring
    · intro heta hpos
      unfold weightDepHebbianMF
      refine ⟨?_, ?_, ?_, ?_⟩
      · constructor
        · intro h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with h1a | h1b
            · exact absurd h1a (ne_of_gt heta)
            · linarith
          · exact absurd h2 (ne_of_gt hpos)
        · intro heq; rw [heq]; ring
      · intro hlt
        have hsub : 0 < J_max - J_ee := by linarith
        positivity
      · intro hgt
        have hsub : 0 < J_ee - J_max := by linarith
        have h1 : 0 < eta_ee * (J_ee - J_max) * (tau * r_e ^ 2 + I_ee) := by positivity
        linarith
      · intro hne
        exact mul_ne_zero (mul_ne_zero (ne_of_gt heta) (sub_ne_zero.mpr hne.symm)) (ne_of_gt hpos)
  · intro eta_ei J_ei J_norm alpha_e tau r_e r_i I_re eta_ee beta J_ee I_ee
    dsimp only
    constructor
    · unfold stdpMeanFieldRole
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ne_eq, not_true_eq_false,
        not_false_eq_true, Bool.true_eq_false]
      ring
    · unfold stdpMeanFieldRole
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and]
      ring

/-! ## Theorem 3: Kohonen's rule saddle-node bifurcation, correlation shift & Eq. `(20)` audit -/

private lemma kohonen_quad_factor {A_e D_0 b kappa w : ℝ}
    (hb : 0 < b) (hdisc : 0 ≤ D_0 ^ 2 - 4 * b * kappa * A_e) :
    b * w ^ 2 - D_0 * w + kappa * A_e =
      b * (w - kohonenEqMinus A_e D_0 b kappa) * (w - kohonenEqPlus A_e D_0 b kappa) := by
  unfold kohonenEqMinus kohonenEqPlus
  set s := Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e)
  have hsq : s ^ 2 = D_0 ^ 2 - 4 * b * kappa * A_e := Real.sq_sqrt hdisc
  have hbne : b ≠ 0 := ne_of_gt hb
  have hexp : b * (w - (D_0 - s) / (2 * b)) * (w - (D_0 + s) / (2 * b)) =
      b * w ^ 2 - D_0 * w + (D_0 ^ 2 - s ^ 2) / (4 * b) := by
    field_simp [hbne]; ring
  rw [hexp, hsq]
  field_simp [hbne]; ring

theorem solution_kohonen_saddle_node_bifurcation_and_eq20_audit :
    StatementKohonenSaddleNodeBifurcationAndEq20Audit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A_e D_0 b kappa w _ _ hb _ hw
    have hdenom : 0 < D_0 - b * w := by
      have hbw : b * w < D_0 := (lt_div_iff₀' hb).mp hw
      linarith
    have hdne : D_0 - b * w ≠ 0 := ne_of_gt hdenom
    constructor
    · unfold kohonenDrift kohonenBracket balRateEOfWee
      field_simp [hdne]
      ring
    · unfold kohonenBracket balRateEOfWee
      have hden : HasDerivAt (fun x : ℝ => D_0 - b * x) (-b) w := by
        have h1 : HasDerivAt (fun x : ℝ => b * x) b w := by
          simpa using (hasDerivAt_id w).const_mul b
        simpa using h1.const_sub D_0
      have hfrac : HasDerivAt (fun x : ℝ => A_e / (D_0 - b * x))
          (A_e * b / (D_0 - b * w) ^ 2) w :=
        ((hasDerivAt_const w A_e).div hden hdne).congr_deriv (by ring)
      exact ((hfrac.const_mul kappa).sub (hasDerivAt_id w)).congr_deriv (by ring)
  · intro A_e D_0 b kappa hAe hD0 hb hkap hlt
    dsimp only
    have hdisc_pos : 0 < D_0 ^ 2 - 4 * b * kappa * A_e := by
      unfold kohonenKappaCrit at hlt
      have h4bA : 0 < 4 * b * A_e := by positivity
      have hmul := (lt_div_iff₀ h4bA).mp hlt
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e) :=
      Real.sqrt_pos.mpr hdisc_pos
    have hsqrt_lt : Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e) < D_0 := by
      have h4bkA : 0 < 4 * b * kappa * A_e := by positivity
      have hsq_lt : D_0 ^ 2 - 4 * b * kappa * A_e < D_0 ^ 2 := by linarith
      calc Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e)
          < Real.sqrt (D_0 ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hsq_lt
        _ = D_0 := Real.sqrt_sq (le_of_lt hD0)
    set wm := kohonenEqMinus A_e D_0 b kappa
    set wp := kohonenEqPlus A_e D_0 b kappa
    have hwm_pos : 0 < wm := by
      dsimp only [wm, kohonenEqMinus]
      exact div_pos (by linarith) (by positivity)
    have hwm_lt : wm < D_0 / (2 * b) := by
      dsimp only [wm, kohonenEqMinus]
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    have hwp_gt : D_0 / (2 * b) < wp := by
      dsimp only [wp, kohonenEqPlus]
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    have hwp_lt : wp < D_0 / b := by
      dsimp only [wp, kohonenEqPlus]
      have h1 : D_0 + Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e) < 2 * D_0 := by linarith
      have h2 : (D_0 + Real.sqrt (D_0 ^ 2 - 4 * b * kappa * A_e)) / (2 * b) < (2 * D_0) / (2 * b) :=
        div_lt_div_of_pos_right h1 (by positivity)
      have h3 : (2 * D_0) / (2 * b) = D_0 / b := by field_simp [ne_of_gt hb]
      linarith
    have hdrift_fac : ∀ w : ℝ, w < D_0 / b →
        kohonenDrift A_e D_0 b kappa w =
          A_e * (b * (w - wm) * (w - wp)) / (D_0 - b * w) ^ 2 := by
      intro w hw
      have hden : 0 < D_0 - b * w := by
        have := (lt_div_iff₀' hb).mp hw; linarith
      have hdne : D_0 - b * w ≠ 0 := ne_of_gt hden
      rw [← kohonen_quad_factor hb (le_of_lt hdisc_pos)]
      unfold kohonenDrift kohonenBracket balRateEOfWee
      field_simp [hdne]; ring
    have hwm_lt_pole : wm < D_0 / b := by linarith
    have hden_wm : 0 < D_0 - b * wm := by
      have := (lt_div_iff₀' hb).mp hwm_lt_pole; linarith
    have hden_wp : 0 < D_0 - b * wp := by
      have := (lt_div_iff₀' hb).mp hwp_lt; linarith
    have hquad_wm : b * wm ^ 2 - D_0 * wm + kappa * A_e = 0 := by
      rw [kohonen_quad_factor hb (le_of_lt hdisc_pos)]; ring
    have hquad_wp : b * wp ^ 2 - D_0 * wp + kappa * A_e = 0 := by
      rw [kohonen_quad_factor hb (le_of_lt hdisc_pos)]; ring
    refine ⟨hwm_pos, hwm_lt, hwp_gt, hwp_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdrift_fac wm hwm_lt_pole]; ring
    · rw [hdrift_fac wp hwp_lt]; ring
    · intro w _ hltm
      rw [hdrift_fac w (by linarith)]
      have h1 : 0 < wm - w := by linarith
      have h2 : 0 < wp - w := by linarith
      have hrew : b * (w - wm) * (w - wp) = b * (wm - w) * (wp - w) := by ring
      rw [hrew]
      have hden : 0 < (D_0 - b * w) ^ 2 := sq_pos_of_pos (by
        have := (lt_div_iff₀' hb).mp (show w < D_0 / b by linarith); linarith)
      positivity
    · intro w hgtm hltp
      rw [hdrift_fac w (by linarith)]
      have h1 : 0 < w - wm := by linarith
      have h2 : 0 < wp - w := by linarith
      have hden : 0 < (D_0 - b * w) ^ 2 := sq_pos_of_pos (by
        have := (lt_div_iff₀' hb).mp (show w < D_0 / b by linarith); linarith)
      have hpos : 0 < A_e * (b * (w - wm) * (wp - w)) / (D_0 - b * w) ^ 2 := by positivity
      have hneg : A_e * (b * (w - wm) * (w - wp)) / (D_0 - b * w) ^ 2 =
          -(A_e * (b * (w - wm) * (wp - w)) / (D_0 - b * w) ^ 2) := by ring
      linarith
    · intro w hgtp hltpole
      rw [hdrift_fac w hltpole]
      have h1 : 0 < w - wm := by linarith
      have h2 : 0 < w - wp := by linarith
      have hden : 0 < (D_0 - b * w) ^ 2 := sq_pos_of_pos (by
        have := (lt_div_iff₀' hb).mp hltpole; linarith)
      positivity
    · have hrew : kappa * b * A_e / (D_0 - b * wm) ^ 2 - 1 =
          (2 * b * wm - D_0) / (D_0 - b * wm) := by
        have hka : kappa * A_e = wm * (D_0 - b * wm) := by linarith
        have hmul : kappa * b * A_e = b * wm * (D_0 - b * wm) := by linear_combination b * hka
        rw [hmul]
        field_simp [ne_of_gt hden_wm]
        ring
      rw [hrew]
      have hnum_neg : 2 * b * wm - D_0 < 0 := by
        have h2b : 0 < 2 * b := by positivity
        have := (lt_div_iff₀' h2b).mp hwm_lt
        linarith
      exact div_neg_of_neg_of_pos hnum_neg hden_wm
    · have hrew : kappa * b * A_e / (D_0 - b * wp) ^ 2 - 1 =
          (2 * b * wp - D_0) / (D_0 - b * wp) := by
        have hka : kappa * A_e = wp * (D_0 - b * wp) := by linarith
        have hmul : kappa * b * A_e = b * wp * (D_0 - b * wp) := by linear_combination b * hka
        rw [hmul]
        field_simp [ne_of_gt hden_wp]
        ring
      rw [hrew]
      have hnum_pos : 0 < 2 * b * wp - D_0 := by
        have h2b : 0 < 2 * b := by positivity
        have := (div_lt_iff₀' h2b).mp hwp_gt
        linarith
      exact div_pos hnum_pos hden_wp
  · intro A_e D_0 b hAe hD0 hb
    dsimp only
    have hbne : b ≠ 0 := ne_of_gt hb
    have hAene : A_e ≠ 0 := ne_of_gt hAe
    have hD0ne : D_0 ≠ 0 := ne_of_gt hD0
    have hdisc0 : D_0 ^ 2 - 4 * b * kohonenKappaCrit A_e D_0 b * A_e = 0 := by
      unfold kohonenKappaCrit; field_simp [hbne, hAene]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold kohonenEqMinus; rw [hdisc0, Real.sqrt_zero, sub_zero]
    · unfold kohonenEqPlus; rw [hdisc0, Real.sqrt_zero, add_zero]
    · unfold kohonenDrift kohonenBracket balRateEOfWee kohonenKappaCrit
      have hden : D_0 - b * (D_0 / (2 * b)) = D_0 / 2 := by field_simp [hbne]; ring
      rw [hden]
      field_simp [hbne, hAene, hD0ne]; ring
    · unfold kohonenKappaCrit
      have hden : D_0 - b * (D_0 / (2 * b)) = D_0 / 2 := by field_simp [hbne]; ring
      rw [hden]
      field_simp [hbne, hAene, hD0ne]; ring
    · intro w hw
      have hden : 0 < D_0 - b * w := by
        have := (lt_div_iff₀' hb).mp hw; linarith
      have hdne : D_0 - b * w ≠ 0 := ne_of_gt hden
      have hrew : kohonenDrift A_e D_0 b (kohonenKappaCrit A_e D_0 b) w =
          A_e * (2 * b * w - D_0) ^ 2 / (4 * b * (D_0 - b * w) ^ 2) := by
        unfold kohonenDrift kohonenBracket balRateEOfWee kohonenKappaCrit
        field_simp [hbne, hAene, hdne]; ring
      rw [hrew]; positivity
  · intro A_e D_0 b kappa hAe hD0 hb hgt w hw
    have hden : 0 < D_0 - b * w := by
      have := (lt_div_iff₀' hb).mp hw; linarith
    have hdne : D_0 - b * w ≠ 0 := ne_of_gt hden
    have hrew : kohonenDrift A_e D_0 b kappa w =
        A_e * ((2 * b * w - D_0) ^ 2 + (4 * b * kappa * A_e - D_0 ^ 2)) /
          (4 * b * (D_0 - b * w) ^ 2) := by
      unfold kohonenDrift kohonenBracket balRateEOfWee
      field_simp [ne_of_gt hb, hdne]; ring
    rw [hrew]
    have hpos_gap : 0 < 4 * b * kappa * A_e - D_0 ^ 2 := by
      unfold kohonenKappaCrit at hgt
      have h4bA : 0 < 4 * b * A_e := by positivity
      have := (div_lt_iff₀ h4bA).mp hgt
      nlinarith
    have hsq : 0 ≤ (2 * b * w - D_0) ^ 2 := sq_nonneg _
    have hnum : 0 < A_e * ((2 * b * w - D_0) ^ 2 + (4 * b * kappa * A_e - D_0 ^ 2)) := by
      nlinarith
    exact div_pos hnum (by positivity)
  · intro A_e D_0 b kappa1 kappa2 hAe hD0 hb _ hlt12 hlt2
    have hdisc2 : 0 < D_0 ^ 2 - 4 * b * kappa2 * A_e := by
      unfold kohonenKappaCrit at hlt2
      have h4bA : 0 < 4 * b * A_e := by positivity
      have := (lt_div_iff₀ h4bA).mp hlt2
      nlinarith
    have hdisc_lt : D_0 ^ 2 - 4 * b * kappa2 * A_e < D_0 ^ 2 - 4 * b * kappa1 * A_e := by
      have hdk : 0 < kappa2 - kappa1 := by linarith
      have hpos : 0 < 4 * b * (kappa2 - kappa1) * A_e := by positivity
      linarith
    have hsqrt_lt : Real.sqrt (D_0 ^ 2 - 4 * b * kappa2 * A_e) <
        Real.sqrt (D_0 ^ 2 - 4 * b * kappa1 * A_e) :=
      Real.sqrt_lt_sqrt (le_of_lt hdisc2) hdisc_lt
    have hwm_lt : kohonenEqMinus A_e D_0 b kappa1 < kohonenEqMinus A_e D_0 b kappa2 := by
      unfold kohonenEqMinus
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hwp_lt : kohonenEqPlus A_e D_0 b kappa2 < kohonenEqPlus A_e D_0 b kappa1 := by
      unfold kohonenEqPlus
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hwm2_lt_pole : kohonenEqMinus A_e D_0 b kappa2 < D_0 / b := by
      unfold kohonenEqMinus
      have hsqrt_pos : 0 < Real.sqrt (D_0 ^ 2 - 4 * b * kappa2 * A_e) := Real.sqrt_pos.mpr hdisc2
      have h1 : (D_0 - Real.sqrt (D_0 ^ 2 - 4 * b * kappa2 * A_e)) / (2 * b) < (2 * D_0) / (2 * b) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have h2 : (2 * D_0) / (2 * b) = D_0 / b := by field_simp [ne_of_gt hb]
      linarith
    have hden2 : 0 < D_0 - b * kohonenEqMinus A_e D_0 b kappa2 := by
      have := (lt_div_iff₀' hb).mp hwm2_lt_pole; linarith
    have hden_lt : D_0 - b * kohonenEqMinus A_e D_0 b kappa2 <
        D_0 - b * kohonenEqMinus A_e D_0 b kappa1 := by nlinarith
    have hrate_lt : balRateEOfWee A_e D_0 b (kohonenEqMinus A_e D_0 b kappa1) <
        balRateEOfWee A_e D_0 b (kohonenEqMinus A_e D_0 b kappa2) := by
      unfold balRateEOfWee
      exact div_lt_div_of_pos_left hAe hden2 hden_lt
    exact ⟨hwm_lt, hwp_lt, hrate_lt⟩
  · intro tau r_x r_e alpha_K c_x htau hrx hre _ _
    have hrat : (alpha_K * (c_x / r_x) * r_e ^ 2) / (tau * r_e ^ 2) =
        alpha_K * c_x / (tau * r_x) := by
      field_simp [ne_of_gt htau, ne_of_gt hrx, ne_of_gt hre]
    refine ⟨hrat, ?_⟩
    intro hlt
    rw [hrat, div_lt_div_iff₀ (mul_pos htau hrx) (by norm_num)]
    linarith
  · intro eta_ee beta x_post J S_post
    refine ⟨by unfold kohonenMicroPreGated; ring,
      by unfold kohonenMicroPrintedEq20; ring, ?_⟩
    intro heta hJ hS
    unfold kohonenMicroPrintedEq20
    have hpos : 0 < eta_ee * J * S_post := by positivity
    have hneg : eta_ee * (beta * x_post * 0 - J * S_post) < 0 := by linarith
    exact ⟨hneg, ne_of_lt hneg⟩

/-! ## Theorem 4: Inhibitory STDP manifold, Eq. `(23)` scaling, and coupled EI+II Hopf stability -/

theorem solution_inhibitory_stdp_manifold_eq23_and_coupled_hopf_stability :
    StatementInhibitorySTDPManifoldEq23AndCoupledHopfStability := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eta_ei J_ei J_norm tau alpha_e r_e r_i heta hJei hJn htau _ hri
    have hfrac_pos : 0 < J_ei / J_norm := div_pos_of_neg_of_neg hJei hJn
    have hcoef_pos : 0 < eta_ei * (J_ei / J_norm) * r_i := by positivity
    refine ⟨hfrac_pos, by unfold istdpEIDrift; ring, ?_, ?_, ?_⟩
    · unfold istdpEIDrift targetRate
      constructor
      · intro h0
        have hfac : (2 * tau * r_e - alpha_e) * (eta_ei * (J_ei / J_norm) * r_i) = 0 := by
          linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · field_simp [ne_of_gt htau]; linarith
        · exact absurd h2 (ne_of_gt hcoef_pos)
      · intro heq; rw [heq]; field_simp [ne_of_gt htau]; ring
    · intro hgt
      unfold targetRate at hgt
      unfold istdpEIDrift
      have hpos : 0 < 2 * tau * r_e - alpha_e := by
        have := (div_lt_iff₀ (show 0 < 2 * tau by positivity)).mp hgt; linarith
      have hprod : 0 < (eta_ei * (J_ei / J_norm)) * ((2 * tau * r_e - alpha_e) * r_i) := by
        positivity
      linarith
    · intro hlt
      unfold targetRate at hlt
      unfold istdpEIDrift
      have hpos : 0 < alpha_e - 2 * tau * r_e := by
        have := (lt_div_iff₀ (show 0 < 2 * tau by positivity)).mp hlt; linarith
      have hprod : 0 < (eta_ei * (J_ei / J_norm)) * ((alpha_e - 2 * tau * r_e) * r_i) := by
        positivity
      linarith
  · intro N_i N q_i j_tilde r_vec hNi hN hNi_eq
    dsimp only
    have hNi_pos : (0 : ℝ) < (N_i : ℝ) := by exact_mod_cast (show 0 < N_i by omega)
    have hNi_ne : (N_i : ℝ) ≠ 0 := ne_of_gt hNi_pos
    have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have hsqN_ne : Real.sqrt N ≠ 0 := ne_of_gt hsqN_pos
    have hsqN_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (le_of_lt hN)
    have hsum_J : (∑ k : Fin N_i, j_tilde k / Real.sqrt N) =
        (∑ k : Fin N_i, j_tilde k) / Real.sqrt N := by rw [Finset.sum_div]
    have hsum_Jr : (∑ k : Fin N_i, j_tilde k / Real.sqrt N * r_vec k) =
        (∑ k : Fin N_i, j_tilde k * r_vec k) / Real.sqrt N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmean_J : sampleMean (fun k : Fin N_i => j_tilde k / Real.sqrt N) =
        sampleMean j_tilde / Real.sqrt N := by
      unfold sampleMean; rw [hsum_J]; ring
    have hcov_scale : q_i * Real.sqrt N *
        empCov (fun k : Fin N_i => j_tilde k / Real.sqrt N) r_vec =
        q_i * empCov j_tilde r_vec := by
      unfold empCov
      rw [hsum_Jr, hmean_J]
      field_simp [hsqN_ne]
    refine ⟨?_, hcov_scale⟩
    rw [hcov_scale]
    unfold empCov sampleMean
    rw [hsum_Jr]
    have h1 : (1 / Real.sqrt N) * ((∑ k : Fin N_i, j_tilde k * r_vec k) / Real.sqrt N) =
        (∑ k : Fin N_i, j_tilde k * r_vec k) / N := by
      calc (1 / Real.sqrt N) * ((∑ k : Fin N_i, j_tilde k * r_vec k) / Real.sqrt N)
          = (∑ k : Fin N_i, j_tilde k * r_vec k) / (Real.sqrt N * Real.sqrt N) := by ring
        _ = (∑ k : Fin N_i, j_tilde k * r_vec k) / N := by rw [hsqN_sq]
    rw [h1]
    have hqi_eq : q_i = (N_i : ℝ) / N := by
      rw [hNi_eq]; field_simp [ne_of_gt hN]
    rw [hqi_eq]
    field_simp [ne_of_gt hN, hNi_ne]
    ring
  · intro c_ei q_i _ hqi
    constructor
    · have hsq : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨max 0 b ^ 2, fun x hx =>
            le_trans (le_max_right 0 b)
              (by rw [← Real.sqrt_sq (le_max_left 0 b)]; exact Real.sqrt_le_sqrt hx)⟩
      have hmul : Filter.Tendsto (fun N : ℝ => q_i * Real.sqrt N) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hqi hsq
      exact tendsto_const_nhds.div_atTop hmul
    · have h100 : Real.sqrt 10000 = 100 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h100]; norm_num
  · intro w_ee w_ie w_ii w_ex w_ix r_x rho_e c_ei hwee hwie hwii hwex hwix hrx hrhoe
    dsimp only
    have hnum_i : 0 < w_ie * rho_e + w_ix * r_x := by positivity
    have hri_pos : 0 < -(w_ie * rho_e + w_ix * r_x) / w_ii :=
      div_pos_of_neg_of_neg (by linarith) hwii
    have hrine : -(w_ie * rho_e + w_ix * r_x) / w_ii ≠ 0 := ne_of_gt hri_pos
    have hnum_e : 0 < w_ee * rho_e + w_ex * r_x := by positivity
    have hwei_neg : -(w_ee * rho_e + w_ex * r_x) / (-(w_ie * rho_e + w_ix * r_x) / w_ii) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hri_pos
    refine ⟨hri_pos, hwei_neg, ?_, ?_⟩
    · ext i
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · simp only [mat2, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hrine, ne_of_lt hwii]
        ring
      · simp only [mat2, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [ne_of_lt hwii]
        ring
    · intro hcei
      have hpos : 0 < (-c_ei) / (-(w_ie * rho_e + w_ix * r_x) / w_ii) :=
        div_pos (by linarith) hri_pos
      have hrew : -(w_ee * rho_e + w_ex * r_x) / (-(w_ie * rho_e + w_ix * r_x) / w_ii) -
          c_ei / (-(w_ie * rho_e + w_ix * r_x) / w_ii) =
          -(w_ee * rho_e + w_ex * r_x) / (-(w_ie * rho_e + w_ix * r_x) / w_ii) +
          (-c_ei) / (-(w_ie * rho_e + w_ix * r_x) / w_ii) := by ring
      linarith
  · intro c0 eta_ei eta_ii w_ee w_ie w_ex w_ix r_x rho_e rho_i
      hc0 hetaei hetaii hwee hwie hwex hwix hrx hrhoe hrhoi hbal
    dsimp only
    have hrhoi_ne : rho_i ≠ 0 := ne_of_gt hrhoi
    have hwei_neg : coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i < 0 := by
      unfold coupledISTDPEqWei
      exact div_neg_of_neg_of_pos (by nlinarith) hrhoi
    have hwii_neg : coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i < 0 := by
      unfold coupledISTDPEqWii
      exact div_neg_of_neg_of_pos (by nlinarith) hrhoi
    have hdet_eq : balDet w_ee (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)
        w_ie (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) =
        (r_x / rho_i) * (w_ie * w_ex - w_ee * w_ix) := by
      unfold balDet coupledISTDPEqWei coupledISTDPEqWii
      field_simp [hrhoi_ne]; ring
    have hdet_pos : 0 < balDet w_ee (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)
        w_ie (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) := by
      rw [hdet_eq]
      rw [gt_iff_lt, div_lt_div_iff₀ hwie hwix] at hbal
      have hsub : 0 < w_ie * w_ex - w_ee * w_ix := by linarith
      positivity
    have hDne : balDet w_ee (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)
        w_ie (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) ≠ 0 := ne_of_gt hdet_pos
    have hneg_wei : 0 < -coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i := by linarith
    have hneg_wii : 0 < -coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i := by linarith
    have hJdet : (coupledISTDPJacobian c0 eta_ei eta_ii w_ee
        (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i) w_ie
        (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) rho_i).det =
        c0 ^ 2 * rho_i ^ 2 * eta_ei * eta_ii *
          (-coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i) *
          (-coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) /
          balDet w_ee (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)
            w_ie (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) := by
      unfold coupledISTDPJacobian
      dsimp only
      simp only [mat2, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hDne]
      unfold balDet; ring
    have hJdet_pos : 0 < (coupledISTDPJacobian c0 eta_ei eta_ii w_ee
        (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i) w_ie
        (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) rho_i).det := by
      rw [hJdet]; positivity
    have hJtr : (coupledISTDPJacobian c0 eta_ei eta_ii w_ee
        (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i) w_ie
        (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) rho_i).trace =
        (c0 * rho_i * (-coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) /
          balDet w_ee (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)
            w_ie (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i)) *
          (eta_ii * w_ee - eta_ei * (-coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)) := by
      unfold coupledISTDPJacobian
      dsimp only
      simp only [mat2, Matrix.trace_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hDne]; ring
    refine ⟨hwei_neg, hwii_neg, ?_, hdet_eq, hdet_pos, hJdet, hJdet_pos, hJtr, ?_, ?_⟩
    · ext i
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · simp only [mat2, vec2, coupledISTDPEqWei, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hrhoi_ne]; ring
      · simp only [mat2, vec2, coupledISTDPEqWii, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hrhoi_ne]; ring
    · rw [hJtr]
      have hpref : 0 < c0 * rho_i * (-coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) /
          balDet w_ee (coupledISTDPEqWei w_ee w_ex r_x rho_e rho_i)
            w_ie (coupledISTDPEqWii w_ie w_ix r_x rho_e rho_i) := by positivity
      rw [mul_neg_iff, gt_iff_lt, div_lt_div_iff₀ hneg_wei hetaii]
      constructor
      · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
        · linarith
        · linarith
      · intro hlt
        exact Or.inl ⟨hpref, by linarith⟩
    · unfold coupledISTDPJacobian
      simp only [mat2, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
      positivity
  · dsimp only
    have h1 : coupledISTDPEqWei 2 1 1 1 4 = -(3 / 4 : ℝ) := by unfold coupledISTDPEqWei; norm_num
    have h2 : coupledISTDPEqWii 4 1 1 1 4 = -(5 / 4 : ℝ) := by unfold coupledISTDPEqWii; norm_num
    have h3 : balDet 2 (-(3 / 4 : ℝ)) 4 (-(5 / 4 : ℝ)) = 1 / 2 := by unfold balDet; norm_num
    refine ⟨h1, h2, by rw [h1, h2]; exact h3, by rw [h1, h2]; norm_num, by rw [h1, h2]; norm_num,
      ?_, ?_, ?_⟩
    · rw [h1, h2]; unfold coupledISTDPJacobian; dsimp only
      rw [h3]; simp only [mat2, Matrix.trace_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [h1, h2]; unfold coupledISTDPJacobian; dsimp only
      rw [h3]; simp only [mat2, Matrix.trace_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [h1, h2]; unfold coupledISTDPJacobian; dsimp only
      rw [h3]; simp only [mat2, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · dsimp only
    have h1 : coupledISTDPEqWei 1 3 1 1 1 = -4 := by unfold coupledISTDPEqWei; norm_num
    have h2 : coupledISTDPEqWii 2 1 1 1 1 = -3 := by unfold coupledISTDPEqWii; norm_num
    have h3 : balDet 1 (-4) 2 (-3) = 5 := by unfold balDet; norm_num
    refine ⟨h1, h2, by rw [h1, h2]; exact h3, by norm_num, ?_, ?_, ?_⟩
    · rw [h1, h2]; unfold coupledISTDPJacobian; dsimp only
      rw [h3]; simp only [mat2, Matrix.trace_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [h1, h2]; unfold coupledISTDPJacobian; dsimp only
      rw [h3]; simp only [mat2, Matrix.trace_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [h1, h2]; unfold coupledISTDPJacobian; dsimp only
      rw [h3]; simp only [mat2, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-! ## Theorem 5: Three-population optogenetic singularity & detailed-balance restoration -/

theorem solution_optogenetic_three_pop_singularity_and_detailed_balance :
    StatementOptogeneticThreePopSingularityAndDetailedBalance := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro a1 a2 q1 q2 w_e1i w_e2i w_ii
    have hdet : (optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii).det = 0 := by
      simp only [optoWbar3, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine ⟨hdet, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        (simp [optoWbar3, optoNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
    · intro M hM
      have h1 : (optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii * M).det =
          (1 : Matrix (Fin 3) (Fin 3) ℝ).det :=
        congrArg Matrix.det hM
      rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
      norm_num at h1
  · intro a1 a2 q1 q2 w_ei w_ii w_ex1 w_e1x2 w_ix1 r_x1 r_x2 hstim ⟨r, hr⟩
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three] at h0 h1
    apply hstim
    linarith
  · intro a1 a2 q1 q2 w_e1i w_e2i w_ii w_ex1 w_e1x2 w_ix1 r_x1 r_x2 hqsum
    dsimp only
    have hqne : q1 + q2 ≠ 0 := ne_of_gt hqsum
    refine ⟨?_, ?_⟩
    · intro r
      constructor
      · intro hr
        have h0 := congrFun hr 0
        have h1 := congrFun hr 1
        have h2 := congrFun hr 2
        simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three] at h0 h1 h2
        unfold optoAvgExcRate
        refine ⟨?_, ?_, ?_⟩
        · field_simp [hqne]; linarith
        · field_simp [hqne]; linarith
        · linarith
      · rintro ⟨he2, hi, hcomp⟩
        unfold optoAvgExcRate at he2 hi
        have he2' : a1 * (q1 * r 0 + q2 * r 1) + w_e2i * r 2 + w_ex1 * r_x1 = 0 := by
          have : a1 * (q1 + q2) * ((q1 * r 0 + q2 * r 1) / (q1 + q2)) =
              a1 * (q1 * r 0 + q2 * r 1) := by field_simp [hqne]
          linarith
        have hi' : a2 * (q1 * r 0 + q2 * r 1) + w_ii * r 2 + w_ix1 * r_x1 = 0 := by
          have : a2 * (q1 + q2) * ((q1 * r 0 + q2 * r 1) / (q1 + q2)) =
              a2 * (q1 * r 0 + q2 * r 1) := by field_simp [hqne]
          linarith
        ext i
        fin_cases i <;> (simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three]; linarith)
    · intro r t hr
      have hnull : (optoWbar3 a1 a2 q1 q2 w_e1i w_e2i w_ii).mulVec (optoNullVec q1 q2) = 0 := by
        ext i
        fin_cases i <;>
          (simp [optoWbar3, optoNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hnull, smul_zero, add_zero, hr]
      · unfold optoAvgExcRate optoNullVec
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp [hqne]; ring
      · simp [optoNullVec]
  · intro a1 a2 q1 q2 w_e1i w_e2i w_ii w_ex1 w_e1x2 w_ix1 r_x1 r_x2 alpha_e tau
      hq1 hq2 ha1 ha2 hwii hwex1 hwix1 hrx1 hae htau
    dsimp only
    have hrho_pos : 0 < targetRate alpha_e tau := by
      unfold targetRate; positivity
    have hqsum : 0 < q1 + q2 := by linarith
    have hnum_i_pos : 0 < a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1 := by positivity
    have hri_pos : 0 < -(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii :=
      div_pos_of_neg_of_neg (by linarith) hwii
    have hri_ne : -(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii ≠ 0 :=
      ne_of_gt hri_pos
    have hnum_e_pos : 0 < a1 * (q1 + q2) * targetRate alpha_e tau + w_ex1 * r_x1 := by positivity
    have hwe2i_neg :
        -(a1 * (q1 + q2) * targetRate alpha_e tau + w_ex1 * r_x1) /
          (-(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hri_pos
    refine ⟨hri_pos, hwe2i_neg, ?_, ?_, ?_⟩
    · intro r hr0 hr1
      constructor
      · intro hbal
        have h0 := congrFun hbal 0
        have h1 := congrFun hbal 1
        have h2 := congrFun hbal 2
        simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three] at h0 h1 h2
        rw [hr0, hr1] at h0 h1 h2
        have hr2 : r 2 = -(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii := by
          field_simp [ne_of_lt hwii]; linarith
        have hr2_ne : r 2 ≠ 0 := by rw [hr2]; exact hri_ne
        have hw2 : w_e2i = -(a1 * (q1 + q2) * targetRate alpha_e tau + w_ex1 * r_x1) /
            (-(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii) := by
          rw [← hr2]; field_simp [hr2_ne]; linarith
        have hw1 : w_e1i =
            -(a1 * (q1 + q2) * targetRate alpha_e tau + w_ex1 * r_x1) /
              (-(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii) -
            w_e1x2 * r_x2 /
              (-(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii) := by
          rw [← hr2]
          field_simp [hr2_ne]; linarith
        exact ⟨hr2, hw2, hw1⟩
      · rintro ⟨hr2, hw2, hw1⟩
        ext i
        fin_cases i
        · simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three]
          rw [hr0, hr1, hr2, hw1]
          field_simp [hri_ne, ne_of_lt hwii]; ring
        · simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three]
          rw [hr0, hr1, hr2, hw2]
          field_simp [hri_ne, ne_of_lt hwii]; ring
        · simp [optoWbar3, optoWx3, dotProduct, Fin.sum_univ_three]
          rw [hr0, hr1, hr2]
          field_simp [ne_of_lt hwii]; ring
    · intro hstim
      have hpos : 0 < w_e1x2 * r_x2 /
          (-(a2 * (q1 + q2) * targetRate alpha_e tau + w_ix1 * r_x1) / w_ii) :=
        div_pos hstim hri_pos
      linarith
    · intro hzero
      rw [hzero, mul_zero, zero_div, sub_zero]

end BioProblems.BalancedNetworksSTDP
