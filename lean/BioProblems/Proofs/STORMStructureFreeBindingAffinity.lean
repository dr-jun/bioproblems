import BioProblems.Statements.STORMStructureFreeBindingAffinity

/-!
# Formal Proofs for STORM Structure-Free Binding Affinity Prediction

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Pandit, Koodli, Deng, Daneshjou, and Dror (2026, `arXiv:2611.23777`, `storm_arxiv.tex`).
-/

namespace BioProblems.STORMStructureFreeBindingAffinity

noncomputable section

open Finset

/-! ### Suite 1: Huber Loss `H_1(r)` Nonnegativity, Symmetry & `C^1` Seam Continuity (`Eq. 1`) -/

theorem solution_huber1_loss_properties :
    (∀ r : ℝ, 0 ≤ huber1 r) ∧
    (∀ r : ℝ, huber1 (-r) = huber1 r) ∧
    (∀ r : ℝ, huber1 r = 0 ↔ r = 0) ∧
    -- Exact seam matching at `|r| = 1`: `(1/2) * 1^2 = 1 - 1/2 = 1/2`
    (huber1 1 = 1 / 2 ∧ huber1 (-1) = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    unfold huber1
    split_ifs with h
    · positivity
    · push Not at h; linarith
  · intro r
    unfold huber1
    simp only [abs_neg, neg_sq]
  · intro r
    unfold huber1
    split_ifs with h
    · constructor
      · intro h0; nlinarith
      · intro hr; rw [hr]; norm_num
    · push Not at h
      constructor
      · intro h0; linarith
      · intro hr; rw [hr, abs_zero] at h; linarith
  · unfold huber1; norm_num

/-! ### Suite 2: Within-Assay Pairwise Ranking Shift Invariance (`Eq. 1`) -/

theorem solution_within_assay_pairwise_shift_invariance :
    (∀ yHati yHatj yi yj sa c : ℝ,
      pairRes (yHati + c) (yHatj + c) yi yj sa = pairRes yHati yHatj yi yj sa) ∧
    (∀ yHati yHatj yi yj sa : ℝ,
      pairRes yHatj yHati yj yi sa = -pairRes yHati yHatj yi yj sa) ∧
    (∀ yHati yHatj yi yj sa : ℝ,
      huber1 (pairRes yHatj yHati yj yi sa) = huber1 (pairRes yHati yHatj yi yj sa)) := by
  refine ⟨fun _ _ _ _ _ _ => by unfold pairRes; ring,
    fun _ _ _ _ _ => by unfold pairRes; ring, ?_⟩
  intro yHati yHatj yi yj sa
  have h : pairRes yHatj yHati yj yi sa = -pairRes yHati yHatj yi yj sa := by unfold pairRes; ring
  rw [h, solution_huber1_loss_properties.2.1]

/-! ### Suite 3: Similarity-Weighted Label Propagation Discrete Maximum Principle (`Eq. 2`) -/

theorem solution_label_propagation_maximum_principle :
    (∀ {N : ℕ} (lam ySelf lo hi : ℝ) (s yNbr : Fin N → ℝ),
      0 ≤ lam → lam ≤ 1 → (∀ j, 0 ≤ s j) → 0 < ∑ j : Fin N, s j →
      lo ≤ ySelf → ySelf ≤ hi → (∀ j, lo ≤ yNbr j ∧ yNbr j ≤ hi) →
      lo ≤ labelPropStep lam ySelf s yNbr ∧ labelPropStep lam ySelf s yNbr ≤ hi) ∧
    -- Exact constant fixed-point preservation
    (∀ {N : ℕ} (lam c : ℝ) (s : Fin N → ℝ), 0 < ∑ j : Fin N, s j →
      labelPropStep lam c s (fun _ => c) = c) := by
  refine ⟨?_, ?_⟩
  · intro N lam ySelf lo hi s yNbr hl0 hl1 hs hsum hlo hhi hnbr
    unfold labelPropStep
    have havg_lo : lo ≤ (∑ j : Fin N, s j * yNbr j) / ∑ j : Fin N, s j := by
      rw [le_div_iff₀ hsum, Finset.mul_sum]
      calc ∑ j : Fin N, lo * s j = ∑ j : Fin N, s j * lo := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ j : Fin N, s j * yNbr j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnbr j).1 (hs j)
    have havg_hi : (∑ j : Fin N, s j * yNbr j) / ∑ j : Fin N, s j ≤ hi := by
      rw [div_le_iff₀ hsum, Finset.mul_sum]
      calc ∑ j : Fin N, s j * yNbr j ≤ ∑ j : Fin N, s j * hi :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnbr j).2 (hs j)
        _ = ∑ j : Fin N, hi * s j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    constructor <;> nlinarith
  · intro N lam c s hsum
    unfold labelPropStep
    rw [← Finset.sum_mul, mul_div_cancel_left₀ c (ne_of_gt hsum)]
    ring

/-! ### Suite 4: 15-Model Vote-Weighted Ensemble Enclosure & Unique Vote Count (`Eq. 3`) -/

theorem solution_vote_ensemble_enclosure_and_unique_counts :
    (∀ {K : ℕ} (v y : Fin K → ℝ) (lo hi : ℝ),
      (∀ k, 0 ≤ v k) → 0 < ∑ k : Fin K, v k → (∀ k, lo ≤ y k ∧ y k ≤ hi) →
      lo ≤ voteEnsemble v y ∧ voteEnsemble v y ≤ hi) ∧
    (∀ {K : ℕ} (v y : Fin K → ℝ) (a b : ℝ), 0 < ∑ k : Fin K, v k →
      voteEnsemble v (fun k => a * y k + b) = a * voteEnsemble v y + b) ∧
    -- Unique composition of STORM's 15-model ensemble with v_k in {1, 2} and sum v_k = 18:
    -- exactly 12 single-vote models and 3 double-vote models!
    (∀ n1 n2 : ℕ, n1 + n2 = 15 → n1 * 1 + n2 * 2 = 18 → n1 = 12 ∧ n2 = 3) := by
  refine ⟨?_, ?_, fun n1 n2 h1 h2 => by omega⟩
  · intro K v y lo hi hv hsum hb
    unfold voteEnsemble
    constructor
    · rw [le_div_iff₀ hsum, Finset.mul_sum]
      calc ∑ k : Fin K, lo * v k = ∑ k : Fin K, v k * lo := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ k : Fin K, v k * y k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).1 (hv k)
    · rw [div_le_iff₀ hsum, Finset.mul_sum]
      calc ∑ k : Fin K, v k * y k ≤ ∑ k : Fin K, v k * hi :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).2 (hv k)
        _ = ∑ k : Fin K, hi * v k := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro K v y a b hsum
    unfold voteEnsemble
    have hsp : ∑ k : Fin K, v k * (a * y k + b) =
        a * (∑ k : Fin K, v k * y k) + b * ∑ k : Fin K, v k := by
      have : ∀ k : Fin K, v k * (a * y k + b) = a * (v k * y k) + b * v k := fun k => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsp]
    field_simp [ne_of_gt hsum]

/-! ### Suite 5: L2-SP Anchor Regularization Positivity & Zero Characterization (`Eq. 4`) -/

theorem solution_l2sp_anchor_regularization_and_audit :
    (∀ {P : ℕ} (lam : ℝ) (theta theta0 : Fin P → ℝ), 0 ≤ lam →
      0 ≤ l2spPenalty lam theta theta0) ∧
    (∀ {P : ℕ} (lam : ℝ) (theta theta0 : Fin P → ℝ), 0 < lam →
      (l2spPenalty lam theta theta0 = 0 ↔ ∀ p : Fin P, theta p = theta0 p)) ∧
    -- Exact quadratic scaling under parameter perturbation `theta0 + alpha * d`
    (∀ {P : ℕ} (lam alpha : ℝ) (theta0 d : Fin P → ℝ),
      l2spPenalty lam (fun p => theta0 p + alpha * d p) theta0 =
        alpha ^ 2 * l2spPenalty lam (fun p => theta0 p + d p) theta0) := by
  refine ⟨fun lam theta theta0 hlam => by unfold l2spPenalty; exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ?_, ?_⟩
  · intro P lam theta theta0 hlam
    unfold l2spPenalty
    constructor
    · intro h0 p
      have hsum0 : ∑ q : Fin P, (theta q - theta0 q) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact h
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 p (Finset.mem_univ p)
      have := sq_eq_zero_iff.mp hp0
      linarith
    · intro heq
      have : ∀ p : Fin P, (theta p - theta0 p) ^ 2 = 0 := fun p => by rw [heq p]; ring
      simp [this]
  · intro P lam alpha theta0 d
    unfold l2spPenalty
    have h1 : ∀ p : Fin P, (theta0 p + alpha * d p - theta0 p) ^ 2 = alpha ^ 2 * (d p) ^ 2 := fun p => by ring
    have h2 : ∀ p : Fin P, (theta0 p + d p - theta0 p) ^ 2 = (d p) ^ 2 := fun p => by ring
    simp_rw [h1, h2]
    rw [← Finset.mul_sum]; ring

end

end BioProblems.STORMStructureFreeBindingAffinity
