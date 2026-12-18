import BioProblems.Statements.EnsembleNNScoringAffinity

/-!
# Verified Proofs: BgN-Score and BsN-Score Ensemble Neural Network Scoring Functions

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.EnsembleNNScoringAffinity` for Ashtawy & Mahapatra (2015),
*BMC Bioinformatics* 16(Suppl 4):S8 (DOI: `10.1186/1471-2105-16-S4-S8`).
-/

namespace BioProblems.Proofs.EnsembleNNScoringAffinity

open BioProblems.Statements.EnsembleNNScoringAffinity

private lemma sigmoid_deriv_formula (u : ℝ) :
    sigmoid u * (1 - sigmoid u) = Real.exp u / (1 + Real.exp u) ^ 2 := by
  unfold sigmoid
  have hden : 1 + Real.exp u ≠ 0 := by linarith [Real.exp_pos u]
  field_simp [hden]
  ring

private lemma sigmoid_deriv_recip (u : ℝ) :
    sigmoid u * (1 - sigmoid u) = 1 / (2 + Real.exp u + Real.exp (-u)) := by
  rw [sigmoid_deriv_formula, Real.exp_neg]
  have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
  have hden1 : 1 + Real.exp u ≠ 0 := by linarith [Real.exp_pos u]
  have hden2 : 2 + Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by
    have : 0 < (Real.exp u)⁻¹ := inv_pos.mpr (Real.exp_pos u)
    linarith [Real.exp_pos u]
  field_simp [he, hden1, hden2]
  ring

private lemma sigmoid_deriv_anti_abs {z M : ℝ} (habs : |z| ≤ M) :
    sigmoid M * (1 - sigmoid M) ≤ sigmoid z * (1 - sigmoid z) := by
  rw [sigmoid_deriv_recip M, sigmoid_deriv_recip z]
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg z) habs
  have hsym : 2 + Real.exp z + Real.exp (-z) = 2 + Real.exp |z| + Real.exp (-|z|) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, neg_neg]
      ring
  rw [hsym]
  have hden_z : 0 < 2 + Real.exp |z| + Real.exp (-|z|) := by
    linarith [Real.exp_pos |z|, Real.exp_pos (-|z|)]
  have hden_M : 0 < 2 + Real.exp M + Real.exp (-M) := by
    linarith [Real.exp_pos M, Real.exp_pos (-M)]
  rw [one_div_le_one_div hden_M hden_z]
  have hdiff : (2 + Real.exp M + Real.exp (-M)) - (2 + Real.exp |z| + Real.exp (-|z|)) =
      (Real.exp M - Real.exp |z|) * (1 - Real.exp (-(|z| + M))) := by
    have h1 : Real.exp M * Real.exp (-(|z| + M)) = Real.exp (-|z|) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp |z| * Real.exp (-(|z| + M)) = Real.exp (-M) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp M - Real.exp |z|) * (1 - Real.exp (-(|z| + M))) =
      Real.exp M - Real.exp |z| - Real.exp M * Real.exp (-(|z| + M)) +
        Real.exp |z| * Real.exp (-(|z| + M)) by ring]
  have hf1 : 0 ≤ Real.exp M - Real.exp |z| := by
    linarith [Real.exp_le_exp.mpr habs]
  have hf2 : 0 ≤ 1 - Real.exp (-(|z| + M)) := by
    have hsum_nn : 0 ≤ |z| + M := add_nonneg (abs_nonneg z) hM_nn
    have hle1 : Real.exp (-(|z| + M)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at hle1
    linarith
  have hprod : 0 ≤ (Real.exp M - Real.exp |z|) * (1 - Real.exp (-(|z| + M))) :=
    mul_nonneg hf1 hf2
  linarith

private lemma mlpPredict_update {H P : ℕ} (wOut : Fin (H + 1) → ℝ)
    (wIn : Fin H → Fin (P + 1) → ℝ) (x : Fin (P + 1) → ℝ) (h0 : Fin (H + 1)) (t : ℝ) :
    mlpPredict (Function.update wOut h0 t) wIn x =
      mlpPredict wOut wIn x + (t - wOut h0) * hiddenAct wIn x h0 := by
  unfold mlpPredict
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0),
    ← Finset.add_sum_erase Finset.univ (fun h => wOut h * hiddenAct wIn x h) (Finset.mem_univ h0)]
  have hsum : ∑ h ∈ Finset.univ.erase h0, Function.update wOut h0 t h * hiddenAct wIn x h =
      ∑ h ∈ Finset.univ.erase h0, wOut h * hiddenAct wIn x h := by
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]
  rw [hsum, Function.update_self]
  ring

private lemma sum_sq_update {H : ℕ} (wOut : Fin (H + 1) → ℝ) (h0 : Fin (H + 1)) (t : ℝ) :
    ∑ h : Fin (H + 1), (Function.update wOut h0 t h) ^ 2 =
      (∑ h : Fin (H + 1), (wOut h) ^ 2) + (t ^ 2 - (wOut h0) ^ 2) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0),
    ← Finset.add_sum_erase Finset.univ (fun h => (wOut h) ^ 2) (Finset.mem_univ h0)]
  have hsum : ∑ h ∈ Finset.univ.erase h0, (Function.update wOut h0 t h) ^ 2 =
      ∑ h ∈ Finset.univ.erase h0, (wOut h) ^ 2 := by
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]
  rw [hsum, Function.update_self]
  ring

private lemma mlpPredict_add {H P : ℕ} (wOut delta : Fin (H + 1) → ℝ)
    (wIn : Fin H → Fin (P + 1) → ℝ) (x : Fin (P + 1) → ℝ) :
    mlpPredict (wOut + delta) wIn x = mlpPredict wOut wIn x + mlpPredict delta wIn x := by
  unfold mlpPredict
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Pi.add_apply]
  ring

theorem solution_sigmoid_and_weight_decay_anti_saturation :
    TargetSigmoidAndWeightDecayAntiSaturation := by
  have hsig : ∀ u : ℝ,
      0 < sigmoid u ∧ sigmoid u < 1 ∧
      sigmoid (-u) = 1 - sigmoid u ∧
      HasDerivAt sigmoid (sigmoid u * (1 - sigmoid u)) u ∧
      0 < sigmoid u * (1 - sigmoid u) ∧
      sigmoid u * (1 - sigmoid u) ≤ 1 / 4 ∧
      sigmoid u * (1 - sigmoid u) ≤ Real.exp (-|u|) := by
    intro u
    have he : 0 < Real.exp u := Real.exp_pos u
    have hden : 0 < 1 + Real.exp u := by linarith
    have hpos : 0 < sigmoid u := div_pos he hden
    have hlt1 : sigmoid u < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨hpos, hlt1, ?_, ?_, mul_pos hpos (by linarith), ?_, ?_⟩
    · unfold sigmoid
      rw [Real.exp_neg]
      have hden_neg : 1 + (Real.exp u)⁻¹ ≠ 0 := by
        have : 0 < (Real.exp u)⁻¹ := inv_pos.mpr he
        linarith
      field_simp [ne_of_gt he, ne_of_gt hden, hden_neg]
      ring
    · unfold sigmoid
      have hder := (Real.hasDerivAt_exp u).fun_div
        ((hasDerivAt_const u (1 : ℝ)).fun_add (Real.hasDerivAt_exp u)) (ne_of_gt hden)
      refine hder.congr_deriv ?_
      field_simp [ne_of_gt hden]
      ring
    · nlinarith [sq_nonneg (sigmoid u - 1 / 2)]
    · rw [sigmoid_deriv_formula]
      have hden2 : 0 < (1 + Real.exp u) ^ 2 := sq_pos_of_pos hden
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, Real.exp_neg, div_le_iff₀ hden2]
        have hmul : (Real.exp u)⁻¹ * (1 + Real.exp u) ^ 2 =
            (Real.exp u)⁻¹ + 2 + Real.exp u := by
          field_simp [ne_of_gt he]; ring
        have hinv : 0 < (Real.exp u)⁻¹ := inv_pos.mpr he
        linarith
      · rw [abs_of_nonpos hu, neg_neg, div_le_iff₀ hden2]
        have hge1 : 1 ≤ (1 + Real.exp u) ^ 2 := by nlinarith
        nlinarith
  refine ⟨hsig, ?_, ?_, ?_⟩
  · unfold sigmoid
    rw [Real.exp_zero]
    norm_num
  · -- (b) A priori weight-decay norm bound & anti-saturation guarantee
    intro N H P lam y X wOut wIn hlam hX hle
    dsimp only
    have hloss0 : regLoss lam y X (0 : Fin (H + 1) → ℝ) (0 : Fin H → Fin (P + 1) → ℝ) =
        ∑ n : Fin N, (y n) ^ 2 := by
      unfold regLoss mlpPredict
      simp
    rw [hloss0] at hle
    have hdata_nn : 0 ≤ ∑ n : Fin N, (y n - mlpPredict wOut wIn (X n)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ∑ h : Fin (H + 1), (wOut h) ^ 2 +
        ∑ h : Fin H, ∑ i : Fin (P + 1), (wIn h i) ^ 2 ≤ (∑ m : Fin N, (y m) ^ 2) / lam := by
      rw [le_div_iff₀ hlam]
      unfold regLoss at hle
      linarith
    set normBound := (∑ m : Fin N, (y m) ^ 2) / lam
    set M := Real.sqrt (((P + 1 : ℕ) : ℝ) * normBound)
    have hnorm_nn : 0 ≤ normBound :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hlam)
    have hprod_nn : 0 ≤ ((P + 1 : ℕ) : ℝ) * normBound :=
      mul_nonneg (Nat.cast_nonneg _) hnorm_nn
    refine ⟨hnorm, (hsig M).2.2.2.2.1, ?_⟩
    intro n h
    set z := ∑ i : Fin (P + 1), wIn h i * X n i
    have hcs : z ^ 2 ≤ (∑ i : Fin (P + 1), (wIn h i) ^ 2) * (∑ i : Fin (P + 1), (X n i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => wIn h i) (fun i => X n i)
    have hX_sum : ∑ i : Fin (P + 1), (X n i) ^ 2 ≤ ((P + 1 : ℕ) : ℝ) := by
      have hterm : ∀ i : Fin (P + 1), (X n i) ^ 2 ≤ (1 : ℝ) := by
        intro i
        rcases hX n i with ⟨h0, h1⟩
        nlinarith
      calc ∑ i : Fin (P + 1), (X n i) ^ 2
          ≤ ∑ _i : Fin (P + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = ((P + 1 : ℕ) : ℝ) := by simp
    have hw_row : ∑ i : Fin (P + 1), (wIn h i) ^ 2 ≤ normBound := by
      have hle_all : ∑ i : Fin (P + 1), (wIn h i) ^ 2 ≤
          ∑ h' : Fin H, ∑ i : Fin (P + 1), (wIn h' i) ^ 2 :=
        Finset.single_le_sum (fun h' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ h)
      have hwOut_nn : 0 ≤ ∑ h' : Fin (H + 1), (wOut h') ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hw_nn : 0 ≤ ∑ i : Fin (P + 1), (wIn h i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hX_nn : 0 ≤ ∑ i : Fin (P + 1), (X n i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz_sq : z ^ 2 ≤ M ^ 2 := by
      rw [Real.sq_sqrt hprod_nn]
      calc z ^ 2
          ≤ (∑ i : Fin (P + 1), (wIn h i) ^ 2) * (∑ i : Fin (P + 1), (X n i) ^ 2) := hcs
        _ ≤ normBound * ((P + 1 : ℕ) : ℝ) := mul_le_mul hw_row hX_sum hX_nn hnorm_nn
        _ = ((P + 1 : ℕ) : ℝ) * normBound := mul_comm _ _
    have habs : |z| ≤ M := by
      have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
      have habs_sq : |z| ^ 2 ≤ M ^ 2 := by simpa [sq_abs] using hz_sq
      nlinarith [abs_nonneg z]
    exact ⟨habs, sigmoid_deriv_anti_abs habs⟩
  · -- (c) Output-layer exact partial derivative & 2λ-strong convexity identity
    intro N H P lam y X wOut delta wIn h0
    constructor
    · -- HasDerivAt w.r.t. wOut h0
      have hfun : (fun t : ℝ => regLoss lam y X (Function.update wOut h0 t) wIn) =
          (fun t : ℝ =>
            (∑ n : Fin N, (y n - (mlpPredict wOut wIn (X n) +
              (t - wOut h0) * hiddenAct wIn (X n) h0)) ^ 2) +
            lam * (((∑ h : Fin (H + 1), (wOut h) ^ 2) + (t ^ 2 - (wOut h0) ^ 2)) +
              ∑ h : Fin H, ∑ i : Fin (P + 1), (wIn h i) ^ 2)) := by
        ext t
        unfold regLoss
        simp only [mlpPredict_update, sum_sq_update]
      rw [hfun]
      have hterm : ∀ n : Fin N,
          HasDerivAt
            (fun t : ℝ => (y n - (mlpPredict wOut wIn (X n) +
              (t - wOut h0) * hiddenAct wIn (X n) h0)) ^ 2)
            (-2 * ((y n - mlpPredict wOut wIn (X n)) * hiddenAct wIn (X n) h0))
            (wOut h0) := by
        intro n
        have hlin :=
          (hasDerivAt_const (wOut h0) (y n)).fun_sub
            ((hasDerivAt_const (wOut h0) (mlpPredict wOut wIn (X n))).fun_add
              (((hasDerivAt_id (wOut h0)).sub_const (wOut h0)).mul_const
                (hiddenAct wIn (X n) h0)))
        have hsq := hlin.pow 2
        refine hsq.congr_deriv ?_
        simp only [id_eq, Nat.reduceSub, pow_one, sub_self, zero_mul, add_zero]
        ring
      have hsum_data : HasDerivAt
          (fun t : ℝ => ∑ n : Fin N, (y n - (mlpPredict wOut wIn (X n) +
            (t - wOut h0) * hiddenAct wIn (X n) h0)) ^ 2)
          (∑ n : Fin N, (-2 * ((y n - mlpPredict wOut wIn (X n)) * hiddenAct wIn (X n) h0)))
          (wOut h0) :=
        HasDerivAt.fun_sum fun n _ => hterm n
      have hreg :=
        (((hasDerivAt_const (wOut h0) (∑ h : Fin (H + 1), (wOut h) ^ 2)).fun_add
          ((hasDerivAt_pow 2 (wOut h0)).sub_const ((wOut h0) ^ 2))).add_const
          (∑ h : Fin H, ∑ i : Fin (P + 1), (wIn h i) ^ 2)).const_mul lam
      have htot := hsum_data.fun_add hreg
      refine htot.congr_deriv ?_
      rw [← Finset.mul_sum]
      simp only [Nat.reduceSub, pow_one]
      push_cast
      ring
    · -- Exact 2λ-strong convexity quadratic expansion in wOut
      unfold regLoss
      have hdata :
          (∑ n : Fin N, (y n - mlpPredict (wOut + delta) wIn (X n)) ^ 2) -
            (∑ n : Fin N, (y n - mlpPredict wOut wIn (X n)) ^ 2) =
          -2 * (∑ n : Fin N, (y n - mlpPredict wOut wIn (X n)) * mlpPredict delta wIn (X n)) +
            ∑ n : Fin N, (mlpPredict delta wIn (X n)) ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mlpPredict_add]
        ring
      have hpen :
          (∑ h : Fin (H + 1), ((wOut + delta) h) ^ 2) - (∑ h : Fin (H + 1), (wOut h) ^ 2) =
          2 * (∑ h : Fin (H + 1), wOut h * delta h) + ∑ h : Fin (H + 1), (delta h) ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Pi.add_apply]
        ring
      have hpen' : lam * (∑ h : Fin (H + 1), ((wOut + delta) h) ^ 2) -
          lam * (∑ h : Fin (H + 1), (wOut h) ^ 2) =
          2 * lam * (∑ h : Fin (H + 1), wOut h * delta h) +
            lam * ∑ h : Fin (H + 1), (delta h) ^ 2 := by
        rw [← mul_sub, hpen]
        ring
      linarith

private lemma oobProb_strictMono_step (N : ℕ) (hN : 1 ≤ N) :
    oobProb N < oobProb (N + 1) := by
  unfold oobProb
  by_cases h1 : N = 1
  · subst h1; norm_num
  · have hN2 : 2 ≤ N := by omega
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have hbase_pos : 0 < 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
      linarith
    have hpow_pos : 0 < (1 - 1 / (N : ℝ)) ^ N := pow_pos hbase_pos N
    have hratio_base : (1 - 1 / ((N + 1 : ℕ) : ℝ)) / (1 - 1 / (N : ℝ)) =
        1 + 1 / ((N : ℝ) ^ 2 - 1) := by
      push_cast
      field_simp [ne_of_gt hN_pos, ne_of_gt hN1_pos, ne_of_gt hNsq_pos, ne_of_gt hNm1_pos]
      ring
    have hbern : 1 + (N : ℝ) * (1 / ((N : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((N : ℝ) ^ 2 - 1)) ^ N := by
      have hnonneg : 0 ≤ 1 / ((N : ℝ) ^ 2 - 1) := div_nonneg zero_le_one (le_of_lt hNsq_pos)
      exact one_add_mul_le_pow (by linarith) N
    have hquot_gt : 1 < (1 - 1 / ((N + 1 : ℕ) : ℝ)) * (1 + (N : ℝ) * (1 / ((N : ℝ) ^ 2 - 1))) := by
      push_cast
      have hfactor : (1 - 1 / ((N : ℝ) + 1)) * (1 + (N : ℝ) * (1 / ((N : ℝ) ^ 2 - 1))) - 1 =
          1 / (((N : ℝ) + 1) * ((N : ℝ) ^ 2 - 1)) := by
        field_simp [ne_of_gt hN1_pos, ne_of_gt hNsq_pos]
        ring
      have hpos_diff : 0 < 1 / (((N : ℝ) + 1) * ((N : ℝ) ^ 2 - 1)) :=
        div_pos one_pos (mul_pos hN1_pos hNsq_pos)
      linarith
    have hnext_base_pos : 0 < 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      have : 1 / ((N : ℝ) + 1) < 1 := (div_lt_one hN1_pos).mpr (by linarith)
      linarith
    have hpow_gt : 1 < (1 - 1 / ((N + 1 : ℕ) : ℝ)) * ((1 + 1 / ((N : ℝ) ^ 2 - 1)) ^ N) := by
      have hmul := mul_le_mul_of_nonneg_left hbern (le_of_lt hnext_base_pos)
      linarith
    have hpow_eq : (1 - 1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) =
        ((1 - 1 / ((N + 1 : ℕ) : ℝ)) * ((1 + 1 / ((N : ℝ) ^ 2 - 1)) ^ N)) *
          (1 - 1 / (N : ℝ)) ^ N := by
      rw [← hratio_base, div_pow, pow_succ]
      field_simp [ne_of_gt hpow_pos]
    rw [hpow_eq]
    nlinarith

private lemma oobProb_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    oobProb m ≤ oobProb n := by
  induction hmn with
  | refl => exact le_refl _
  | step hle ih =>
      have hk : 1 ≤ _ := le_trans hm hle
      exact le_trans ih (le_of_lt (oobProb_strictMono_step _ hk))

theorem solution_bagging_ambiguity_and_oob_fraction_audit :
    TargetBaggingAmbiguityAndOOBFractionAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Krogh–Vedelsby ambiguity decomposition & strict diversity gain
    intro L hL preds y
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    have hmean_sum : ∑ l : Fin L, (preds l - bagPredict preds) = 0 := by
      unfold bagPredict
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hL_ne]
      ring
    have hdecomp : (bagPredict preds - y) ^ 2 =
        (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - y) ^ 2) -
          (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - bagPredict preds) ^ 2) := by
      have hexp : ∑ l : Fin L, (preds l - y) ^ 2 =
          (∑ l : Fin L, (preds l - bagPredict preds) ^ 2) +
            2 * (bagPredict preds - y) * (∑ l : Fin L, (preds l - bagPredict preds)) +
            (L : ℝ) * (bagPredict preds - y) ^ 2 := by
        have hconst : (L : ℝ) * (bagPredict preds - y) ^ 2 =
            ∑ _l : Fin L, (bagPredict preds - y) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hconst, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hmean_sum, mul_zero, add_zero] at hexp
      field_simp [hL_ne]
      linarith
    have hvar_nn : 0 ≤ ∑ l : Fin L, (preds l - bagPredict preds) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvar_scaled_nn : 0 ≤ (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - bagPredict preds) ^ 2) :=
      mul_nonneg (div_nonneg zero_le_one (le_of_lt hL_pos)) hvar_nn
    refine ⟨hdecomp, by linarith, ?_⟩
    constructor
    · intro hlt
      have hpos : 0 < ∑ l : Fin L, (preds l - bagPredict preds) ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : ∑ l : Fin L, (preds l - bagPredict preds) ^ 2 = 0 := le_antisymm hle hvar_nn
        rw [h0, mul_zero, sub_zero] at hdecomp
        linarith
      by_contra hconst
      push Not at hconst
      have h0 : ∑ l : Fin L, (preds l - bagPredict preds) ^ 2 = 0 := by
        obtain ⟨l0⟩ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
        have hbag : bagPredict preds = preds l0 := by
          unfold bagPredict
          have hsum : ∑ l : Fin L, preds l = (L : ℝ) * preds l0 := by
            calc ∑ l : Fin L, preds l
                = ∑ _l : Fin L, preds l0 := Finset.sum_congr rfl fun l _ => hconst l l0
              _ = (L : ℝ) * preds l0 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum]
          field_simp [hL_ne]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [hbag, hconst l l0, sub_self, zero_pow (by norm_num)]
      linarith
    · rintro ⟨l1, l2, hne⟩
      have hne_mean : ∃ l : Fin L, preds l ≠ bagPredict preds := by
        by_cases h1 : preds l1 = bagPredict preds
        · exact ⟨l2, fun h2 => hne (h1.trans h2.symm)⟩
        · exact ⟨l1, h1⟩
      rcases hne_mean with ⟨l, hl⟩
      have hpos : 0 < ∑ j : Fin L, (preds j - bagPredict preds) ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hl))
          (Finset.single_le_sum (f := fun j : Fin L => (preds j - bagPredict preds) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
      have hscaled : 0 < (1 / (L : ℝ)) * (∑ j : Fin L, (preds j - bagPredict preds) ^ 2) :=
        mul_pos (div_pos one_pos hL_pos) hpos
      linarith
  · -- (b) Equicorrelated ensemble variance monotonicity
    intro sigma rho L hsig hrho hL
    unfold ensVar
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hsig2 : 0 < sigma ^ 2 := sq_pos_of_pos hsig
    have h1m : 0 < 1 - rho := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hdiv : (1 - rho) / ((L + 1 : ℕ) : ℝ) < (1 - rho) / (L : ℝ) := by
        rw [div_lt_div_iff₀ hL1_pos hL_pos]
        push_cast
        nlinarith
      nlinarith
    · have hdiv : 0 < (1 - rho) / (L : ℝ) := div_pos h1m hL_pos
      nlinarith
    · have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hdiv : (1 - rho) / (L : ℝ) ≤ 1 - rho := (div_le_iff₀ hL_pos).mpr (by nlinarith)
      nlinarith
  · -- (c1) Strict monotonicity & upper bound < e⁻¹
    intro N hN
    refine ⟨oobProb_strictMono_step N hN, ?_⟩
    unfold oobProb
    by_cases h1 : N = 1
    · subst h1
      simpa using Real.exp_pos (-1 : ℝ)
    · have hN2 : 2 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbase_nn : 0 ≤ 1 - 1 / (N : ℝ) := by
        have : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hN)
        linarith
      have hne0 : -(1 / (N : ℝ)) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (div_pos one_pos hN_pos))
      have hexp_lt : 1 - 1 / (N : ℝ) < Real.exp (-(1 / (N : ℝ))) := by
        have h := Real.add_one_lt_exp hne0
        linarith
      have hpow_lt : (1 - 1 / (N : ℝ)) ^ N < (Real.exp (-(1 / (N : ℝ)))) ^ N :=
        pow_lt_pow_left₀ hexp_lt hbase_nn (by omega)
      rw [← Real.exp_nat_mul] at hpow_lt
      have harg : (N : ℝ) * -(1 / (N : ℝ)) = -1 := by
        field_simp [ne_of_gt hN_pos]
      rwa [harg] at hpow_lt
  · -- (c2) Lower sandwich (1 - 1/N) e⁻¹ < oobProb N for N ≥ 2
    intro N hN2
    unfold oobProb
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hbase_pos : 0 < 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
      linarith
    have harg_ne : 1 / ((N : ℝ) - 1) ≠ 0 := ne_of_gt (div_pos one_pos hNm1_pos)
    have hexp_lt : 1 + 1 / ((N : ℝ) - 1) < Real.exp (1 / ((N : ℝ) - 1)) := by
      have h := Real.add_one_lt_exp harg_ne
      linarith
    have hinv_eq : 1 + 1 / ((N : ℝ) - 1) = (1 - 1 / (N : ℝ))⁻¹ := by
      field_simp [ne_of_gt hN_pos, ne_of_gt hNm1_pos]
      ring
    rw [hinv_eq] at hexp_lt
    have hpow_lt : ((1 - 1 / (N : ℝ))⁻¹) ^ (N - 1) < (Real.exp (1 / ((N : ℝ) - 1))) ^ (N - 1) :=
      pow_lt_pow_left₀ hexp_lt (inv_nonneg.mpr (le_of_lt hbase_pos)) (by omega)
    rw [← Real.exp_nat_mul] at hpow_lt
    have hmul_eq : ((N - 1 : ℕ) : ℝ) * (1 / ((N : ℝ) - 1)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      field_simp [ne_of_gt hNm1_pos]
    rw [hmul_eq, inv_pow] at hpow_lt
    have hpos_lhs : 0 < ((1 - 1 / (N : ℝ)) ^ (N - 1))⁻¹ :=
      inv_pos.mpr (pow_pos hbase_pos (N - 1))
    have hrec : (Real.exp 1)⁻¹ < (1 - 1 / (N : ℝ)) ^ (N - 1) := by
      have h := inv_lt_inv₀ (Real.exp_pos 1) hpos_lhs |>.mpr hpow_lt
      simpa using h
    rw [← Real.exp_neg] at hrec
    have hmul := mul_lt_mul_of_pos_left hrec hbase_pos
    have hpow_N : (1 - 1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) ^ (N - 1) = (1 - 1 / (N : ℝ)) ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rwa [hpow_N] at hmul
  · -- (c3) For all N ≥ 8, 34/100 < oobProb N
    intro N hN8
    have h8 : (34 / 100 : ℝ) < oobProb 8 := by
      unfold oobProb
      norm_num
    exact lt_of_lt_of_le h8 (oobProb_mono (by norm_num) hN8)
  · -- (c4) At Ashtawy–Mahapatra's N = 1105: 367/1000 < oobProb 1105 < 368/1000
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hinv_gt : (3678 / 10000 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ he_pos]
      nlinarith
    have hinv_lt : Real.exp (-1) < (368 / 1000 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ he_pos]
      nlinarith
    -- Apply c1 and c2 at N = 1105
    have hlow : (1 - 1 / (1105 : ℝ)) * Real.exp (-1) < oobProb 1105 := by
      unfold oobProb
      have harg_ne : 1 / ((1105 : ℝ) - 1) ≠ 0 := by norm_num
      have hexp_lt : 1 + 1 / ((1105 : ℝ) - 1) < Real.exp (1 / ((1105 : ℝ) - 1)) := by
        have h := Real.add_one_lt_exp harg_ne; linarith
      have hinv_eq : 1 + 1 / ((1105 : ℝ) - 1) = (1 - 1 / (1105 : ℝ))⁻¹ := by norm_num
      rw [hinv_eq] at hexp_lt
      have hpow_lt := pow_lt_pow_left₀ hexp_lt (by norm_num : (0 : ℝ) ≤ (1 - 1 / (1105 : ℝ))⁻¹)
        (by norm_num : 1104 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow_lt
      have harg1 : ((1104 : ℕ) : ℝ) * (1 / ((1105 : ℝ) - 1)) = 1 := by norm_num
      rw [harg1, inv_pow] at hpow_lt
      have hpos_lhs : 0 < ((1 - 1 / (1105 : ℝ)) ^ 1104)⁻¹ := by positivity
      have hrec : Real.exp (-1) < (1 - 1 / (1105 : ℝ)) ^ 1104 := by
        rw [Real.exp_neg]
        simpa using (inv_lt_inv₀ he_pos hpos_lhs).mpr hpow_lt
      have hmul := mul_lt_mul_of_pos_left hrec (by norm_num : (0 : ℝ) < 1 - 1 / (1105 : ℝ))
      have hpow_1105 : (1 - 1 / (1105 : ℝ)) * (1 - 1 / (1105 : ℝ)) ^ 1104 =
          (1 - 1 / ((1105 : ℕ) : ℝ)) ^ 1105 := by
        rw [← pow_succ']
        norm_num
      rwa [hpow_1105] at hmul
    have hhigh : oobProb 1105 < Real.exp (-1) := by
      unfold oobProb
      have hexp_lt : 1 - 1 / (1105 : ℝ) < Real.exp (-(1 / (1105 : ℝ))) := by
        have h := Real.add_one_lt_exp (by norm_num : -(1 / (1105 : ℝ)) ≠ 0); linarith
      have hpow_lt := pow_lt_pow_left₀ hexp_lt (by norm_num : (0 : ℝ) ≤ 1 - 1 / (1105 : ℝ))
        (by norm_num : 1105 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow_lt
      have harg : ((1105 : ℕ) : ℝ) * -(1 / (1105 : ℝ)) = -1 := by norm_num
      rw [harg] at hpow_lt
      simpa using hpow_lt
    exact ⟨by nlinarith, lt_trans hhigh hinv_lt⟩

theorem solution_boosting_telescoping_and_algorithm2_erratum_audit :
    TargetBoostingTelescopingAndAlgorithm2ErratumAudit := by
  have hsse : ∀ {N : ℕ} (k : ℕ) (nu : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ),
      ∑ i : Fin N, (boostRes nu y yhat (k + 1) i) ^ 2 =
        ∑ i : Fin N, (boostRes nu y yhat k i) ^ 2 -
          2 * nu * (∑ i : Fin N, boostRes nu y yhat k i * yhat k i) +
          nu ^ 2 * (∑ i : Fin N, (yhat k i) ^ 2) := by
    intro N k nu y yhat
    simp only [boostRes]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, hsse, ?_, ?_, ?_, ?_⟩
  · -- (a) Exact telescoping identity
    intro N L nu y yhat i
    induction L with
    | zero =>
        simp [boostRes, boostPredict]
    | succ k ih =>
        unfold boostRes boostPredict
        rw [Finset.sum_range_succ]
        unfold boostPredict at ih
        linarith
  · -- (b) Strict training SSE descent when 0 < nu ≤ 1 and stage k beats zero
    intro N k nu y yhat hnu0 hnu1 hbeat
    have hstep := hsse k nu y yhat
    have h1 := hsse k 1 y yhat
    have hbeat' : ∑ i : Fin N, (boostRes nu y yhat k i - yhat k i) ^ 2 =
        ∑ i : Fin N, (boostRes nu y yhat k i) ^ 2 -
          2 * (∑ i : Fin N, boostRes nu y yhat k i * yhat k i) +
          ∑ i : Fin N, (yhat k i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hinner : ∑ i : Fin N, (yhat k i) ^ 2 <
        2 * (∑ i : Fin N, boostRes nu y yhat k i * yhat k i) := by linarith
    have hsq_nn : 0 ≤ ∑ i : Fin N, (yhat k i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnu_sq : nu ^ 2 ≤ nu := by nlinarith
    have hmul1 : nu ^ 2 * (∑ i : Fin N, (yhat k i) ^ 2) ≤ nu * (∑ i : Fin N, (yhat k i) ^ 2) :=
      mul_le_mul_of_nonneg_right hnu_sq hsq_nn
    have hmul2 : nu * (∑ i : Fin N, (yhat k i) ^ 2) <
        2 * nu * (∑ i : Fin N, boostRes nu y yhat k i * yhat k i) := by nlinarith
    linarith
  · -- (c1) Geometric contraction
    intro N L nu alpha y yhat hprop i
    induction L with
    | zero => simp [boostRes]
    | succ k ih =>
        unfold boostRes
        rw [hprop k i, ih, pow_succ]
        ring
  · -- (c2) Ashtawy–Mahapatra (ν = 0.001, L = 3000): (1 - 1/1000)^3000 < e^-3 < 1/20
    constructor
    · have hlt : 1 - 1 / (1000 : ℝ) < Real.exp (-(1 / (1000 : ℝ))) := by
        have h := Real.add_one_lt_exp (by norm_num : -(1 / (1000 : ℝ)) ≠ 0)
        linarith
      have hpow := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 1 - 1 / (1000 : ℝ))
        (by norm_num : 3000 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow
      have harg : ((3000 : ℕ) : ℝ) * -(1 / (1000 : ℝ)) = -3 := by norm_num
      rwa [harg] at hpow
    · have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow3
      have h20 : (20 : ℝ) < Real.exp 3 := by
        have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
        have h3 : ((3 : ℕ) : ℝ) * (1 : ℝ) = 3 := by norm_num
        rw [h3] at hpow3
        linarith
      rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 3)]
      linarith
  · -- (d) Published Algorithm 2 Step 11 subscript erratum witness
    dsimp only
    have h1 : boostRes (1 / 10) (fun (_ : Fin 1) => (10 : ℝ))
        (fun l _ => if l = 0 then 2 else if l = 1 then 3 else 4) 3 0 = 91 / 10 := by
      simp only [boostRes]
      norm_num
    have h2 : boostResPrintedTable (1 / 10) (fun (_ : Fin 1) => (10 : ℝ))
        (fun l _ => if l = 0 then 2 else if l = 1 then 3 else 4) 3 3 0 = 0 := by
      simp only [boostResPrintedTable]
      norm_num
    have h3 : boostResPrintedTable (1 / 10) (fun (_ : Fin 1) => (10 : ℝ))
        (fun l _ => if l = 0 then 2 else if l = 1 then 3 else 4) 3 1 0 = -(4 / 10) := by
      simp only [boostResPrintedTable]
      norm_num
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [h1, h2]; norm_num
    · rw [h1, h3]; norm_num

private lemma sum_centered_zero {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i - sampleMean v) = 0 := by
  unfold sampleMean
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  ring

private lemma ols_residual_sum_sq {N : ℕ} (yhat y : Fin N → ℝ) (hss : 0 < ssCentered yhat) :
    ∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2 =
      ssCentered y - (covCentered yhat y) ^ 2 / ssCentered yhat := by
  have hss_ne : ssCentered yhat ≠ 0 := ne_of_gt hss
  have hterm : ∀ i : Fin N,
      y i - (olsIntercept yhat y + olsSlope yhat y * yhat i) =
        (y i - sampleMean y) - olsSlope yhat y * (yhat i - sampleMean yhat) := by
    intro i
    unfold olsIntercept
    ring
  simp_rw [hterm]
  have hexp : ∑ i : Fin N, ((y i - sampleMean y) - olsSlope yhat y * (yhat i - sampleMean yhat)) ^ 2 =
      ssCentered y - 2 * olsSlope yhat y * covCentered yhat y +
        (olsSlope yhat y) ^ 2 * ssCentered yhat := by
    unfold ssCentered covCentered
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp]
  unfold olsSlope
  field_simp [hss_ne]
  ring

theorem solution_scoring_metrics_ols_coupling_and_table3_audit :
    TargetScoringMetricsOLSCouplingAndTable3Audit := by
  have hdecomp : ∀ {N : ℕ}, 3 ≤ N → ∀ (yhat y : Fin N → ℝ),
      0 < ssCentered yhat →
      (N : ℝ) * (rmseMetric yhat y) ^ 2 - ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 =
        (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 +
          (1 - olsSlope yhat y) ^ 2 * ssCentered yhat ∧
      ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 ≤ (N : ℝ) * (rmseMetric yhat y) ^ 2 ∧
      sdMetric yhat y ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 2)) * rmseMetric yhat y := by
    intro N hN yhat y hss
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hss_ne : ssCentered yhat ≠ 0 := ne_of_gt hss
    have hsse_nn : 0 ≤ ∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrmse_nn : 0 ≤ ∑ i : Fin N, (y i - yhat i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsd_sq : ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 =
        ∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2 := by
      unfold sdMetric
      rw [Real.sq_sqrt (div_nonneg hsse_nn (le_of_lt hNm2_pos))]
      field_simp [ne_of_gt hNm2_pos]
    have hrmse_sq : (N : ℝ) * (rmseMetric yhat y) ^ 2 =
        ∑ i : Fin N, (y i - yhat i) ^ 2 := by
      unfold rmseMetric
      rw [Real.sq_sqrt (div_nonneg hrmse_nn (le_of_lt hN_pos))]
      field_simp [ne_of_gt hN_pos]
    have hdiff_sum : (∑ i : Fin N, (y i - yhat i) ^ 2) -
        (∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2) =
        (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 +
          (1 - olsSlope yhat y) ^ 2 * ssCentered yhat := by
      -- Expand ∑ (y_i - ŷ_i)^2 around means
      have h1 : ∑ i : Fin N, (y i - yhat i) ^ 2 =
          ssCentered y - 2 * covCentered yhat y + ssCentered yhat +
            (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 := by
        have hy0 := sum_centered_zero (by omega : 0 < N) y
        have hŷ0 := sum_centered_zero (by omega : 0 < N) yhat
        have hconst : (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 =
            ∑ _i : Fin N, (sampleMean y - sampleMean yhat) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_cross :
            ∑ i : Fin N, 2 * (sampleMean y - sampleMean yhat) *
              ((y i - sampleMean y) - (yhat i - sampleMean yhat)) = 0 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy0, hŷ0, sub_self, mul_zero]
        have htot : ∑ i : Fin N, (y i - yhat i) ^ 2 =
            (∑ i : Fin N, (y i - sampleMean y) ^ 2) -
              2 * (∑ i : Fin N, (yhat i - sampleMean yhat) * (y i - sampleMean y)) +
              (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) +
              (∑ _i : Fin N, (sampleMean y - sampleMean yhat) ^ 2) +
              ∑ i : Fin N, 2 * (sampleMean y - sampleMean yhat) *
                ((y i - sampleMean y) - (yhat i - sampleMean yhat)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        unfold ssCentered covCentered
        linarith
      rw [h1, ols_residual_sum_sq yhat y hss]
      unfold olsSlope
      field_simp [hss_ne]
      ring
    have hgap : (N : ℝ) * (rmseMetric yhat y) ^ 2 - ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 =
        (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 +
          (1 - olsSlope yhat y) ^ 2 * ssCentered yhat := by
      rw [hrmse_sq, hsd_sq, hdiff_sum]
    have hgap_nn : 0 ≤ (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 +
        (1 - olsSlope yhat y) ^ 2 * ssCentered yhat :=
      add_nonneg (mul_nonneg (le_of_lt hN_pos) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (le_of_lt hss))
    have hineq : ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 ≤ (N : ℝ) * (rmseMetric yhat y) ^ 2 := by
      linarith
    refine ⟨hgap, hineq, ?_⟩
    have hsd_nn : 0 ≤ sdMetric yhat y := Real.sqrt_nonneg _
    have hrmse_nn' : 0 ≤ rmseMetric yhat y := Real.sqrt_nonneg _
    have hratio_nn : 0 ≤ (N : ℝ) / ((N : ℝ) - 2) := div_nonneg (le_of_lt hN_pos) (le_of_lt hNm2_pos)
    have hsq_le : (sdMetric yhat y) ^ 2 ≤
        (Real.sqrt ((N : ℝ) / ((N : ℝ) - 2)) * rmseMetric yhat y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hratio_nn, div_mul_eq_mul_div, le_div_iff₀ hNm2_pos]
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 2)) * rmseMetric yhat y :=
      mul_nonneg (Real.sqrt_nonneg _) hrmse_nn'
    nlinarith
  refine ⟨?_, ?_, hdecomp, ?_⟩
  · -- (a) Pearson's R_p Cauchy–Schwarz bound: -1 ≤ R_p ≤ 1
    intro N yhat y hss1 hss2
    unfold pearsonR
    have hprod_pos : 0 < ssCentered yhat * ssCentered y := mul_pos hss1 hss2
    have hden_pos : 0 < Real.sqrt (ssCentered yhat * ssCentered y) := Real.sqrt_pos.mpr hprod_pos
    have hcs : (covCentered yhat y) ^ 2 ≤ ssCentered yhat * ssCentered y :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => yhat i - sampleMean yhat) (fun i => y i - sampleMean y)
    have hcs_sq : (covCentered yhat y) ^ 2 ≤ (Real.sqrt (ssCentered yhat * ssCentered y)) ^ 2 := by
      rwa [Real.sq_sqrt (le_of_lt hprod_pos)]
    have habs_le : -Real.sqrt (ssCentered yhat * ssCentered y) ≤ covCentered yhat y ∧
        covCentered yhat y ≤ Real.sqrt (ssCentered yhat * ssCentered y) := by
      constructor <;> nlinarith
    constructor
    · rw [le_div_iff₀ hden_pos]; linarith
    · rw [div_le_iff₀ hden_pos]; linarith
  · -- (b) Exact OLS–Pearson identity: (N - 2) * SD^2 = (1 - R_p^2) * SS_y
    intro N hN yhat y hss1 hss2
    have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsse_nn : 0 ≤ ∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsd_sq : ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 =
        ∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2 := by
      unfold sdMetric
      rw [Real.sq_sqrt (div_nonneg hsse_nn (le_of_lt hNm2_pos))]
      field_simp [ne_of_gt hNm2_pos]
    rw [hsd_sq, ols_residual_sum_sq yhat y hss1]
    unfold pearsonR
    rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hss1 hss2))]
    field_simp [ne_of_gt hss1, ne_of_gt hss2]
  · -- (d) Formal refutation of Table 3 HIV protease (N = 112) X-Score::HPScore row
    intro yhat y hss ⟨hsd_ge, hrmse_le⟩
    have hineq := (hdecomp (by norm_num : 3 ≤ 112) yhat y hss).2.1
    have hrmse_nn : 0 ≤ rmseMetric yhat y := Real.sqrt_nonneg _
    have hsd_nn : 0 ≤ sdMetric yhat y := Real.sqrt_nonneg _
    have h1 : (110 : ℝ) * (1535 / 1000 : ℝ) ^ 2 ≤ (110 : ℝ) * (sdMetric yhat y) ^ 2 := by
      nlinarith
    have h2 : (112 : ℝ) * (rmseMetric yhat y) ^ 2 ≤ (112 : ℝ) * (15095 / 10000 : ℝ) ^ 2 := by
      nlinarith
    norm_num at hineq h1 h2
    linarith

end BioProblems.Proofs.EnsembleNNScoringAffinity
