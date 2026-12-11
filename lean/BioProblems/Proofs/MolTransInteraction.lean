import BioProblems.Statements.MolTransInteraction

/-!
# Verified Proofs for MolTrans Molecular Interaction Transformer (DTI Prediction)

Machine-checked Lean 4 proofs for Huang, Xiao, Glass & Sun (2021),
*Bioinformatics* 37(6):830–836 (`PMC8098026`):
1. One-hot sub-structure embedding lookup & orthogonal-invariant interaction map
   (`solution_embedding_and_interaction_map`).
2. Logistic readout, exact BCE gradient/convexity & strict proper scoring rule
   (`solution_logistic_bce_proper_scoring`).
3. Heatmap threshold masking & Frobenius energy contraction
   (`solution_heatmap_threshold_contraction`).
-/

namespace BioProblems.Proofs.MolTransInteraction

open BioProblems.Statements.MolTransInteraction

theorem solution_embedding_and_interaction_map : TargetEmbeddingAndInteractionMap := by
  refine ⟨?_, ?_, ?_⟩
  · intro d V L Wcont Wpos tok pos r
    unfold subStructureEmbedding
    simp [Matrix.mulVec_single]
  · intro d e f
    unfold pairwiseDot
    exact ⟨real_inner_comm f e, abs_real_inner_le_norm e f⟩
  · intro d Q e f
    unfold pairwiseDot
    exact Q.inner_map_map e f

private lemma sigmoid_pos (a : ℝ) : 0 < sigmoid a := by
  unfold sigmoid
  have h : 0 < 1 + Real.exp (-a) := by linarith [Real.exp_pos (-a)]
  exact div_pos one_pos h

private lemma sigmoid_lt_one (a : ℝ) : sigmoid a < 1 := by
  unfold sigmoid
  have he : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hden : 0 < 1 + Real.exp (-a) := by linarith
  exact (div_lt_one hden).mpr (by linarith)

private lemma sigmoid_one_sub (a : ℝ) : 1 - sigmoid a = Real.exp (-a) / (1 + Real.exp (-a)) := by
  unfold sigmoid
  have hne : 1 + Real.exp (-a) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-a)])
  field_simp [hne]
  ring

private lemma hasDerivAt_sigmoid (a : ℝ) :
    HasDerivAt sigmoid (sigmoid a * (1 - sigmoid a)) a := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) a := (hasDerivAt_id a).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-a) * (-1)) a :=
    (Real.hasDerivAt_exp (-a)).comp a hneg
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (0 + Real.exp (-a) * (-1)) a :=
    (hasDerivAt_const a (1 : ℝ)).add hexp
  have hden_ne : 1 + Real.exp (-a) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-a)])
  have hdiv : HasDerivAt (fun x : ℝ => 1 / (1 + Real.exp (-x)))
      ((0 * (1 + Real.exp (-a)) - 1 * (0 + Real.exp (-a) * (-1))) / (1 + Real.exp (-a)) ^ 2) a :=
    (hasDerivAt_const a (1 : ℝ)).div hden hden_ne
  have hval : (0 * (1 + Real.exp (-a)) - 1 * (0 + Real.exp (-a) * (-1))) /
      (1 + Real.exp (-a)) ^ 2 = sigmoid a * (1 - sigmoid a) := by
    rw [sigmoid_one_sub]
    unfold sigmoid
    field_simp [hden_ne]
    ring
  rw [hval] at hdiv
  exact hdiv

theorem solution_logistic_bce_proper_scoring : TargetLogisticBCEProperScoring := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨sigmoid_pos a, sigmoid_lt_one a, ?_, hasDerivAt_sigmoid a⟩
    unfold sigmoid
    have hexp : Real.exp (- -a) = Real.exp a := by ring_nf
    rw [hexp]
    have hpos1 : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
    have hpos2 : 0 < 1 + Real.exp (-a) := by linarith [Real.exp_pos (-a)]
    have hprod : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    nlinarith
  · intro y a
    have hs := hasDerivAt_sigmoid a
    have hsp : 0 < sigmoid a := sigmoid_pos a
    have hs1 : 0 < 1 - sigmoid a := by linarith [sigmoid_lt_one a]
    have hlog1 : HasDerivAt (fun z => Real.log (sigmoid z))
        ((sigmoid a * (1 - sigmoid a)) / sigmoid a) a :=
      hs.log (ne_of_gt hsp)
    have hsub : HasDerivAt (fun z => 1 - sigmoid z) (0 - sigmoid a * (1 - sigmoid a)) a :=
      (hasDerivAt_const a (1 : ℝ)).sub hs
    have hlog2 : HasDerivAt (fun z => Real.log (1 - sigmoid z))
        ((0 - sigmoid a * (1 - sigmoid a)) / (1 - sigmoid a)) a :=
      hsub.log (ne_of_gt hs1)
    have hlik : HasDerivAt (fun z => bceLogLik y z)
        (y * ((sigmoid a * (1 - sigmoid a)) / sigmoid a) +
          (1 - y) * ((0 - sigmoid a * (1 - sigmoid a)) / (1 - sigmoid a))) a :=
      (hlog1.const_mul y).add (hlog2.const_mul (1 - y))
    have hneg_lik := hlik.neg
    have hval : -(y * ((sigmoid a * (1 - sigmoid a)) / sigmoid a) +
        (1 - y) * ((0 - sigmoid a * (1 - sigmoid a)) / (1 - sigmoid a))) =
        sigmoid a - y := by
      field_simp [ne_of_gt hsp, ne_of_gt hs1]
      ring
    rw [hval] at hneg_lik
    have hderiv2 : HasDerivAt (fun z => sigmoid z - y) (sigmoid a * (1 - sigmoid a)) a :=
      hs.sub_const y
    exact ⟨hneg_lik, hderiv2, mul_pos hsp hs1⟩
  · intro q p hq0 hq1 hp0 hp1
    have hq1_pos : 0 < 1 - q := by linarith
    have hp1_pos : 0 < 1 - p := by linarith
    have hdiff : expectedBce q p - expectedBce q q =
        q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q)) := by
      unfold expectedBce
      rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hq0),
        Real.log_div (ne_of_gt hp1_pos) (ne_of_gt hq1_pos)]
      ring
    have h1 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hp1_pos hq1_pos)
    have hsum_zero : q * (p / q - 1) + (1 - q) * ((1 - p) / (1 - q) - 1) = 0 := by
      field_simp [ne_of_gt hq0, ne_of_gt hq1_pos]
      ring
    have hle : expectedBce q p ≤ expectedBce q q := by
      have hmul1 : q * Real.log (p / q) ≤ q * (p / q - 1) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hq0)
      have hmul2 : (1 - q) * Real.log ((1 - p) / (1 - q)) ≤ (1 - q) * ((1 - p) / (1 - q) - 1) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hq1_pos)
      linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      by_contra hne
      have hrat_ne : p / q ≠ 1 := by
        intro h1eq
        exact hne ((div_eq_one_iff_eq (ne_of_gt hq0)).mp h1eq)
      have hstrict : Real.log (p / q) < p / q - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hp0 hq0) hrat_ne
      have hmul1 : q * Real.log (p / q) < q * (p / q - 1) :=
        mul_lt_mul_of_pos_left hstrict hq0
      have hmul2 : (1 - q) * Real.log ((1 - p) / (1 - q)) ≤ (1 - q) * ((1 - p) / (1 - q) - 1) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hq1_pos)
      linarith
    · intro hpq
      rw [hpq]

theorem solution_heatmap_threshold_contraction : TargetHeatmapThresholdContraction := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ x hτ
    unfold thresholdMask
    split_ifs with h
    · exact ⟨by linarith, le_max_right 0 x, le_refl _⟩
    · exact ⟨le_refl 0, le_max_left 0 x, by rw [zero_pow (by norm_num)]; exact sq_nonneg x⟩
  · intro τ1 τ2 x hτ1 h12
    unfold thresholdMask
    split_ifs with h2 h1
    · exact le_refl x
    · linarith
    · linarith
    · exact le_refl 0
  · intro m n I τ hτ
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    unfold thresholdMask
    split_ifs
    · exact le_refl _
    · rw [zero_pow (by norm_num)]; exact sq_nonneg (I i j)

end BioProblems.Proofs.MolTransInteraction
