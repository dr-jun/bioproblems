import BioProblems.Statements.DomainKnowledgeDiffusionDrugDesign

/-!
# Formal Proofs for Domain-Knowledge Infused Conditional Diffusion Drug Discovery

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit of `Eq. (1)` (per-step `alpha_t` vs cumulative product `alphaBar_t = prod_{s<=t} alpha_s`)
for Hu, Park, Chen, Cho, and Layton (2025, `arXiv:2510.09837`, `neurips_ai4d3_2025.tex`).
-/

namespace BioProblems.DomainKnowledgeDiffusionDrugDesign

noncomputable section

open Finset

/-! ### Suite 1: Forward Diffusion Variance Conservation (`Eq. 2`) -/

theorem solution_forward_diffusion_variance_conservation :
    (∀ alpha v0 : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      forwardVar alpha v0 = alpha * v0 + (1 - alpha)) ∧
    (∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ 1 → forwardVar alpha 1 = 1) ∧
    (∀ alpha v0 : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      min v0 1 ≤ forwardVar alpha v0 ∧ forwardVar alpha v0 ≤ max v0 1) := by
  have hlin : ∀ alpha v0 : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      forwardVar alpha v0 = alpha * v0 + (1 - alpha) := by
    intro a v0 ha0 ha1
    unfold forwardVar
    rw [Real.sq_sqrt ha0, Real.sq_sqrt (by linarith)]; ring
  refine ⟨hlin, fun a ha0 ha1 => by rw [hlin a 1 ha0 ha1]; ring, ?_⟩
  intro a v0 ha0 ha1
  rw [hlin a v0 ha0 ha1]
  have h1a : 0 ≤ 1 - a := by linarith
  constructor
  · have h1 : min v0 1 ≤ v0 := min_le_left _ _
    have h2 : min v0 1 ≤ 1 := min_le_right _ _
    nlinarith
  · have h1 : v0 ≤ max v0 1 := le_max_left _ _
    have h2 : 1 ≤ max v0 1 := le_max_right _ _
    nlinarith

/-! ### Suite 2: Gene Ontology Contrastive InfoNCE Positivity & Monotonicity (`Eq. 5`) -/

theorem solution_go_infonce_positivity_and_monotonicity :
    (∀ {K : ℕ} (sPos : ℝ) (sNeg : Fin K → ℝ),
      0 < sPos → (∀ j, 0 ≤ sNeg j) → 0 ≤ goInfoNCE sPos sNeg) ∧
    (∀ {K : ℕ} (sPos : ℝ) (sNeg : Fin K → ℝ),
      0 < sPos → 0 < ∑ j : Fin K, sNeg j → 0 < goInfoNCE sPos sNeg) ∧
    (∀ {K : ℕ} (sPos1 sPos2 : ℝ) (sNeg : Fin K → ℝ),
      0 < sPos1 → sPos1 < sPos2 → 0 < ∑ j : Fin K, sNeg j →
      goInfoNCE sPos2 sNeg < goInfoNCE sPos1 sNeg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K sPos sNeg hp hn
    unfold goInfoNCE
    have hsum : 0 ≤ ∑ j : Fin K, sNeg j := Finset.sum_nonneg fun j _ => hn j
    have hden : 0 < sPos + ∑ j : Fin K, sNeg j := by linarith
    have hle : sPos / (sPos + ∑ j : Fin K, sNeg j) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hlog : Real.log (sPos / (sPos + ∑ j : Fin K, sNeg j)) ≤ 0 :=
      Real.log_nonpos (le_of_lt (div_pos hp hden)) hle
    linarith
  · intro K sPos sNeg hp hsum
    unfold goInfoNCE
    have hden : 0 < sPos + ∑ j : Fin K, sNeg j := by linarith
    have hlt : sPos / (sPos + ∑ j : Fin K, sNeg j) < 1 := (div_lt_one hden).mpr (by linarith)
    have hlog : Real.log (sPos / (sPos + ∑ j : Fin K, sNeg j)) < 0 :=
      Real.log_neg (div_pos hp hden) hlt
    linarith
  · intro K sPos1 sPos2 sNeg hp1 h12 hsum
    unfold goInfoNCE
    have hp2 : 0 < sPos2 := lt_trans hp1 h12
    have hd1 : 0 < sPos1 + ∑ j : Fin K, sNeg j := by linarith
    have hd2 : 0 < sPos2 + ∑ j : Fin K, sNeg j := by linarith
    have hrat : sPos1 / (sPos1 + ∑ j : Fin K, sNeg j) < sPos2 / (sPos2 + ∑ j : Fin K, sNeg j) := by
      rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
    have hlog := Real.log_lt_log (div_pos hp1 hd1) hrat
    linarith

/-! ### Suite 3: Squared Hellinger Distance Symmetry, Bhattacharyya Identity & `[0, 1]` Bounds (`Eq. 6`) -/

theorem solution_hellinger_squared_metric_and_bhattacharyya :
    (∀ {N : ℕ} (p q : Fin N → ℝ), hellingerSq p q = hellingerSq q p) ∧
    (∀ {N : ℕ} (p q : Fin N → ℝ),
      (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      (∑ i : Fin N, p i = 1) → (∑ i : Fin N, q i = 1) →
      hellingerSq p q = 1 - ∑ i : Fin N, Real.sqrt (p i) * Real.sqrt (q i)) ∧
    (∀ {N : ℕ} (p q : Fin N → ℝ),
      (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      (∑ i : Fin N, p i = 1) → (∑ i : Fin N, q i = 1) →
      0 ≤ hellingerSq p q ∧ hellingerSq p q ≤ 1) ∧
    (∀ {N : ℕ} (p q : Fin N → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      (hellingerSq p q = 0 ↔ ∀ i, p i = q i)) := by
  have hbhatt : ∀ {N : ℕ} (p q : Fin N → ℝ),
      (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      (∑ i : Fin N, p i = 1) → (∑ i : Fin N, q i = 1) →
      hellingerSq p q = 1 - ∑ i : Fin N, Real.sqrt (p i) * Real.sqrt (q i) := by
    intro N p q hp hq hsp hsq
    unfold hellingerSq
    have hexp : ∑ i : Fin N, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
        (∑ i : Fin N, p i) + (∑ i : Fin N, q i) - 2 * ∑ i : Fin N, Real.sqrt (p i) * Real.sqrt (q i) := by
      have h1 : ∀ i : Fin N, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
          p i + q i - 2 * (Real.sqrt (p i) * Real.sqrt (q i)) := by
        intro i
        have := Real.sq_sqrt (hp i)
        have := Real.sq_sqrt (hq i)
        nlinarith
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hsp, hsq]; ring
  refine ⟨fun p q => by unfold hellingerSq; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring,
    hbhatt, ?_, ?_⟩
  · intro N p q hp hq hsp hsq
    refine ⟨by unfold hellingerSq; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
    rw [hbhatt p q hp hq hsp hsq]
    have hnn : 0 ≤ ∑ i : Fin N, Real.sqrt (p i) * Real.sqrt (q i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  · intro N p q hp hq
    unfold hellingerSq
    constructor
    · intro h0 i
      have hsum0 : ∑ k : Fin N, (Real.sqrt (p k) - Real.sqrt (q k)) ^ 2 = 0 := by linarith
      have hi0 : (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hsr : Real.sqrt (p i) = Real.sqrt (q i) := by nlinarith
      have h1 := Real.sq_sqrt (hp i)
      have h2 := Real.sq_sqrt (hq i)
      nlinarith
    · intro heq
      have : ∀ i : Fin N, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 0 := by
        intro i; rw [heq i]; ring
      simp [this]

/-! ### Suite 4: Correlation Drift Metric Bounds & Triangle Inequality (`Eq. 7`) -/

theorem solution_correlation_drift_metric_bounds :
    (∀ r s : ℝ, -1 ≤ r → r ≤ 1 → -1 ≤ s → s ≤ 1 → 0 ≤ corrDrift r s ∧ corrDrift r s ≤ 2) ∧
    (∀ r s : ℝ, corrDrift r s = corrDrift s r) ∧
    (∀ r s t : ℝ, corrDrift r t ≤ corrDrift r s + corrDrift s t) := by
  refine ⟨fun r s hr1 hr2 hs1 hs2 => by unfold corrDrift; exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    fun r s => by unfold corrDrift; exact abs_sub_comm r s,
    fun r s t => by unfold corrDrift; exact abs_sub_le r s t⟩

/-! ### Suite 5: Verbatim Audit of `Eq. (1)` Per-Step `alpha_t` vs Cumulative `alphaBar_t` (`neurips_ai4d3_2025.tex`) -/

theorem solution_verbatim_audit_eq1_cumulative_alpha_schedule :
    -- For any `T >= 2` steps with per-step `alpha_s in (0, 1)`, cumulative `alphaBar_T = prod alpha_s`
    -- is STRICTLY LESS than the last step `alpha_{T-1}`, so printed Eq. (1) understates noise variance `(1 - alpha) < (1 - alphaBar)`!
    (∀ a0 a1 : ℝ, 0 < a0 → a0 < 1 → 0 < a1 → a1 < 1 →
      0 < a0 * a1 ∧ a0 * a1 < a1 ∧ 1 - a1 < 1 - a0 * a1) ∧
    (∀ {T : ℕ} (alpha : Fin (T + 2) → ℝ), (∀ s, 0 < alpha s ∧ alpha s < 1) →
      0 < cumAlpha alpha ∧ cumAlpha alpha < alpha (Fin.last (T + 1))) := by
  refine ⟨fun a0 a1 h0 h01 h1 _ => ⟨mul_pos h0 h1, by nlinarith, by nlinarith⟩, ?_⟩
  intro T alpha ha
  unfold cumAlpha
  have hpos : 0 < ∏ s : Fin (T + 2), alpha s := Finset.prod_pos fun s _ => (ha s).1
  refine ⟨hpos, ?_⟩
  rw [Fin.prod_univ_castSucc]
  have hprev_lt1 : ∏ s : Fin (T + 1), alpha s.castSucc < 1 := by
    have hle1 : ∀ s : Fin (T + 1), alpha s.castSucc ≤ 1 := fun s => le_of_lt (ha s.castSucc).2
    have hlt0 : alpha (0 : Fin (T + 1)).castSucc < 1 := (ha _).2
    have hsplit : ∏ s : Fin (T + 1), alpha s.castSucc =
        alpha (0 : Fin (T + 1)).castSucc * ∏ s ∈ Finset.univ.erase (0 : Fin (T + 1)), alpha s.castSucc :=
      (Finset.mul_prod_erase Finset.univ (fun s : Fin (T + 1) => alpha s.castSucc) (Finset.mem_univ 0)).symm
    have herase_le1 : ∏ s ∈ Finset.univ.erase (0 : Fin (T + 1)), alpha s.castSucc ≤ 1 :=
      Finset.prod_le_one (fun s _ => le_of_lt (ha s.castSucc).1) (fun s _ => hle1 s)
    rw [hsplit]
    nlinarith [(ha (0 : Fin (T + 1)).castSucc).1]
  have hlast_pos : 0 < alpha (Fin.last (T + 1)) := (ha _).1
  nlinarith

end

end BioProblems.DomainKnowledgeDiffusionDrugDesign
