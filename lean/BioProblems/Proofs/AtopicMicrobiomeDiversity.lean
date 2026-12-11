import BioProblems.Statements.AtopicMicrobiomeDiversity

/-!
# Verified Proofs for Atopic Dermatitis & Psoriasis Skin Microbiome–Host Interplay

Machine-checked Lean 4 proofs for Fyhrquist et al. (2019),
*Nature Communications* 10:4703 (`PMC6795799`, DOI `10.1038/s41467-019-12253-y`):
1. Compositional relative-abundance simplex & Shannon alpha-diversity collapse under *S. aureus*
   dominance (`solution_shannon_diversity_collapse`).
2. Bray–Curtis beta-diversity dissimilarity geometry, equal-depth metricity, single-taxon
   dominance lower bound & unequal-depth counterexample (`solution_bray_curtis_geometry`).
3. Multivariate OLS linear regression SCORAD prediction residual orthogonality, ANOVA variance
   decomposition, `R² = cor²` identity & Cauchy–Schwarz `MAE ≤ RMSE` bound
   (`solution_scorad_regression_orthogonality`).
-/

namespace BioProblems.Proofs.AtopicMicrobiomeDiversity

open BioProblems.Statements.AtopicMicrobiomeDiversity

private lemma log_lt_sub_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : Real.log x < x - 1 := by
  have hlogne : Real.log x ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl
    · linarith
    · exact hx1 rfl
    · linarith
  have hlt := Real.add_one_lt_exp hlogne
  rw [Real.exp_log hx] at hlt
  linarith

private lemma simplex_le_one {S : ℕ} {p : Fin S → ℝ} (hp : IsAbundanceSimplex p) (i : Fin S) :
    p i ≤ 1 := by
  have hle := Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

private lemma neg_mul_log_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ -(x * Real.log x) := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
  have hmul : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hlog
  linarith

private lemma gibbs_term_le {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    -(p * Real.log p) ≤ -(p * Real.log u) + (u - p) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_mul, neg_zero, sub_zero, zero_add]
    exact le_of_lt hu
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hdiv : 0 < u / p := div_pos hu hp_pos
    have hlog := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt hp_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
    have hsimp : p * (u / p - 1) = u - p := by
      field_simp [ne_of_gt hp_pos]
    rw [hsimp] at hmul
    linarith

private lemma gibbs_term_lt {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hne : p ≠ u) :
    -(p * Real.log p) < -(p * Real.log u) + (u - p) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_mul, neg_zero, sub_zero, zero_add]
    exact hu
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hdiv : 0 < u / p := div_pos hu hp_pos
    have hne1 : u / p ≠ 1 := by
      intro h1
      have : u = p := by
        have h := congrArg (fun z => z * p) h1
        rw [div_mul_cancel₀ _ (ne_of_gt hp_pos), one_mul] at h
        exact h
      exact hne this.symm
    have hlog := log_lt_sub_one hdiv hne1
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt hp_pos)] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hp_pos
    have hsimp : p * (u / p - 1) = u - p := by
      field_simp [ne_of_gt hp_pos]
    rw [hsimp] at hmul
    linarith

private lemma hasDerivAt_dominanceEntropyCap {S : ℕ} (hS : 2 ≤ S) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (dominanceEntropyCap S)
      (Real.log ((1 - α) / (((S - 1 : ℕ) : ℝ) * α))) α := by
  have h1m : 0 < 1 - α := by linarith
  have hSm1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by
    have : 1 ≤ S - 1 := by omega
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log α + α * α⁻¹) α :=
    (hasDerivAt_id α).mul (Real.hasDerivAt_log (ne_of_gt hα0))
  have hsub0 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) α :=
    (hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) α := by
    rwa [zero_sub] at hsub0
  have hlog_sub : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - α)⁻¹ * (-1)) α :=
    (Real.hasDerivAt_log (ne_of_gt h1m)).comp α hsub
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - α) + (1 - α) * ((1 - α)⁻¹ * (-1))) α :=
    hsub.mul hlog_sub
  have hd3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((S - 1 : ℕ) : ℝ))
      ((-1) * Real.log ((S - 1 : ℕ) : ℝ)) α :=
    hsub.mul_const (Real.log ((S - 1 : ℕ) : ℝ))
  have hd_all : HasDerivAt (dominanceEntropyCap S)
      (-((1 * Real.log α + α * α⁻¹) +
          ((-1) * Real.log (1 - α) + (1 - α) * ((1 - α)⁻¹ * (-1)))) +
        (-1) * Real.log ((S - 1 : ℕ) : ℝ)) α :=
    (hd1.add hd2).neg.add hd3
  have hval :
      -((1 * Real.log α + α * α⁻¹) +
          ((-1) * Real.log (1 - α) + (1 - α) * ((1 - α)⁻¹ * (-1)))) +
        (-1) * Real.log ((S - 1 : ℕ) : ℝ) =
      Real.log ((1 - α) / (((S - 1 : ℕ) : ℝ) * α)) := by
    have hα_ne : α ≠ 0 := ne_of_gt hα0
    have h1m_ne : 1 - α ≠ 0 := ne_of_gt h1m
    have hSm1_ne : ((S - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hSm1_pos
    rw [Real.log_div h1m_ne (mul_ne_zero hSm1_ne hα_ne), Real.log_mul hSm1_ne hα_ne]
    rw [mul_inv_cancel₀ hα_ne]
    have hmul2 : (1 - α) * ((1 - α)⁻¹ * (-1)) = -1 := by
      rw [← mul_assoc, mul_inv_cancel₀ h1m_ne, one_mul]
    rw [hmul2]
    ring
  rwa [hval] at hd_all

private lemma continuous_dominanceEntropyCap (S : ℕ) :
    Continuous (dominanceEntropyCap S) := by
  unfold dominanceEntropyCap binaryEntropy
  have hc1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
  have hc2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hc3 : Continuous (fun t : ℝ => (1 - t) * Real.log ((S - 1 : ℕ) : ℝ)) :=
    (continuous_const.sub continuous_id).mul continuous_const
  exact (hc1.add hc2).neg.add hc3

theorem solution_shannon_diversity_collapse : TargetShannonDiversityCollapse := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1a: Compositional closure onto the simplex and positive scale invariance
    intro S c hc hsum
    constructor
    · constructor
      · intro i
        exact div_nonneg (hc i) (le_of_lt hsum)
      · unfold compositionalClosure
        rw [← Finset.sum_div, div_self (ne_of_gt hsum)]
    · intro lam hlam
      ext i
      unfold compositionalClosure
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (ne_of_gt hlam)]
  · -- Part 1b: Global Shannon diversity bounds and extremizer characterizations
    intro S hS p hp
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hS
    have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
    have hu_pos : (0 : ℝ) < 1 / (S : ℝ) := div_pos zero_lt_one hS_pos
    have hH_rew : shannonDiversity p = ∑ i : Fin S, -(p i * Real.log (p i)) := by
      unfold shannonDiversity
      rw [← Finset.sum_neg_distrib]
    have hH_nonneg : 0 ≤ shannonDiversity p := by
      rw [hH_rew]
      exact Finset.sum_nonneg (fun i _ => neg_mul_log_nonneg (hp.1 i) (simplex_le_one hp i))
    have hH_le : shannonDiversity p ≤ Real.log (S : ℝ) := by
      have hsum_le :
          ∑ i : Fin S, -(p i * Real.log (p i)) ≤
            ∑ i : Fin S, (-(p i * Real.log (1 / (S : ℝ))) + (1 / (S : ℝ) - p i)) :=
        Finset.sum_le_sum (fun i _ => gibbs_term_le (hp.1 i) hu_pos)
      have hrhs :
          ∑ i : Fin S, (-(p i * Real.log (1 / (S : ℝ))) + (1 / (S : ℝ) - p i)) =
            Real.log (S : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hp.2, one_mul]
        rw [Finset.sum_sub_distrib, hp.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [nsmul_eq_mul, mul_one_div_cancel hS_ne, sub_self, add_zero]
        rw [one_div, Real.log_inv, neg_neg]
      rw [hH_rew]
      linarith
    refine ⟨hH_nonneg, hH_le, ?_, ?_⟩
    · -- H(p) = 0 ↔ ∃ k, p k = 1
      constructor
      · intro h0
        rw [hH_rew] at h0
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => neg_mul_log_nonneg (hp.1 i) (simplex_le_one hp i))).mp h0
        by_contra hno
        push Not at hno
        have hall_zero : ∀ i : Fin S, p i = 0 := by
          intro i
          have hi := hall0 i (Finset.mem_univ i)
          have hmul0 : p i * Real.log (p i) = 0 := by linarith
          rcases mul_eq_zero.mp hmul0 with hpi | hlogi
          · exact hpi
          · rcases Real.log_eq_zero.mp hlogi with h1 | h2 | h3
            · exact h1
            · exact absurd h2 (hno i)
            · linarith [hp.1 i]
        have hsum0 : ∑ i : Fin S, p i = 0 := Finset.sum_eq_zero (fun i _ => hall_zero i)
        linarith [hp.2]
      · rintro ⟨k, hk⟩
        have hsum_erase : ∑ i ∈ Finset.univ.erase k, p i = 0 := by
          have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
          linarith [hp.2, hk]
        have hzero_other : ∀ i ∈ Finset.univ.erase k, p i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp.1 i)).mp hsum_erase
        rw [hH_rew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        rw [hk, Real.log_one, mul_zero, neg_zero, zero_add]
        exact Finset.sum_eq_zero (fun i hi => by rw [hzero_other i hi, zero_mul, neg_zero])
    · -- H(p) = ln S ↔ ∀ i, p i = 1 / S
      constructor
      · intro heq
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨j, hj⟩
        have hsum_lt :
            ∑ i : Fin S, -(p i * Real.log (p i)) <
              ∑ i : Fin S, (-(p i * Real.log (1 / (S : ℝ))) + (1 / (S : ℝ) - p i)) :=
          Finset.sum_lt_sum (fun i _ => gibbs_term_le (hp.1 i) hu_pos)
            ⟨j, Finset.mem_univ j, gibbs_term_lt (hp.1 j) hu_pos hj⟩
        have hrhs :
            ∑ i : Fin S, (-(p i * Real.log (1 / (S : ℝ))) + (1 / (S : ℝ) - p i)) =
              Real.log (S : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hp.2, one_mul]
          rw [Finset.sum_sub_distrib, hp.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [nsmul_eq_mul, mul_one_div_cancel hS_ne, sub_self, add_zero]
          rw [one_div, Real.log_inv, neg_neg]
        rw [hH_rew] at heq
        linarith
      · intro hunif
        rw [hH_rew]
        have hcongr : ∑ i : Fin S, -(p i * Real.log (p i)) =
            ∑ _i : Fin S, -((1 / (S : ℝ)) * Real.log (1 / (S : ℝ))) :=
          Finset.sum_congr rfl (fun i _ => by rw [hunif i])
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [one_div, Real.log_inv]
        field_simp [hS_ne]
  · -- Part 1c: Sharp Fano-type dominance collapse bound, attainment, derivative & strict monotonicity
    intro S hS
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hS
    have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
    have hSm1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by
      have : 1 ≤ S - 1 := by omega
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hSm1_ne : ((S - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hSm1_pos
    have hSm1_cast : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
      have : 1 ≤ S := by omega
      simpa using Nat.cast_sub this
    have hcap_le : ∀ (p : Fin S → ℝ) (k : Fin S), IsAbundanceSimplex p →
        shannonDiversity p ≤ dominanceEntropyCap S (p k) := by
      intro p k hp
      have hH_rew : shannonDiversity p = ∑ i : Fin S, -(p i * Real.log (p i)) := by
        unfold shannonDiversity
        rw [← Finset.sum_neg_distrib]
      have hpk1 : p k ≤ 1 := simplex_le_one hp k
      have hsum_erase : ∑ i ∈ Finset.univ.erase k, p i = 1 - p k := by
        have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
        linarith [hp.2]
      have hcard_erase : ((Finset.univ.erase k).card : ℝ) = ((S - 1 : ℕ) : ℝ) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      by_cases hpk_eq : p k = 1
      · have hzero_other : ∀ i ∈ Finset.univ.erase k, p i = 0 := by
          have hs0 : ∑ i ∈ Finset.univ.erase k, p i = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp.1 i)).mp hs0
        rw [hH_rew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        rw [hpk_eq]
        have hsum0 : ∑ i ∈ Finset.univ.erase k, -(p i * Real.log (p i)) = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hzero_other i hi, zero_mul, neg_zero])
        rw [hsum0]
        unfold dominanceEntropyCap binaryEntropy
        simp
      · have h1m_pos : 0 < 1 - p k := by
          have : p k < 1 := lt_of_le_of_ne hpk1 hpk_eq
          linarith
        let u : ℝ := (1 - p k) / ((S - 1 : ℕ) : ℝ)
        have hu_pos : 0 < u := div_pos h1m_pos hSm1_pos
        have hsum_le :
            ∑ i ∈ Finset.univ.erase k, -(p i * Real.log (p i)) ≤
              ∑ i ∈ Finset.univ.erase k, (-(p i * Real.log u) + (u - p i)) :=
          Finset.sum_le_sum (fun i _ => gibbs_term_le (hp.1 i) hu_pos)
        have hrhs :
            ∑ i ∈ Finset.univ.erase k, (-(p i * Real.log u) + (u - p i)) =
              -((1 - p k) * Real.log (1 - p k)) + (1 - p k) * Real.log ((S - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_erase]
          rw [Finset.sum_sub_distrib, hsum_erase, Finset.sum_const, nsmul_eq_mul, hcard_erase]
          have hcu : ((S - 1 : ℕ) : ℝ) * u = 1 - p k := by
            dsimp only [u]
            exact mul_div_cancel₀ _ hSm1_ne
          rw [hcu, sub_self, add_zero]
          dsimp only [u]
          rw [Real.log_div (ne_of_gt h1m_pos) hSm1_ne]
          ring
        rw [hH_rew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        unfold dominanceEntropyCap binaryEntropy
        linarith
    have hstrict_anti :
        ∀ (α₁ α₂ : ℝ), 1 / (S : ℝ) ≤ α₁ → α₁ < α₂ → α₂ ≤ 1 →
          dominanceEntropyCap S α₂ < dominanceEntropyCap S α₁ := by
      intro α₁ α₂ hα₁ hlt hα₂
      have hcont : ContinuousOn (dominanceEntropyCap S) (Set.Icc α₁ α₂) :=
        (continuous_dominanceEntropyCap S).continuousOn
      have hderiv_neg : ∀ x ∈ interior (Set.Icc α₁ α₂), deriv (dominanceEntropyCap S) x < 0 := by
        intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by
          have : (0 : ℝ) < 1 / (S : ℝ) := div_pos zero_lt_one hS_pos
          linarith [hx.1]
        have hx1 : x < 1 := lt_of_lt_of_le hx.2 hα₂
        have hda := hasDerivAt_dominanceEntropyCap hS hx0 hx1
        rw [hda.deriv]
        have hratio_pos : 0 < (1 - x) / (((S - 1 : ℕ) : ℝ) * x) := by
          apply div_pos (by linarith) (mul_pos hSm1_pos hx0)
        have hratio_lt1 : (1 - x) / (((S - 1 : ℕ) : ℝ) * x) < 1 := by
          rw [div_lt_one (mul_pos hSm1_pos hx0)]
          have hSx : 1 < (S : ℝ) * x := by
            have h1 : 1 / (S : ℝ) < x := lt_of_le_of_lt hα₁ hx.1
            have := mul_lt_mul_of_pos_left h1 hS_pos
            rwa [mul_one_div_cancel hS_ne] at this
          rw [hSm1_cast]
          linarith
        exact Real.log_neg hratio_pos hratio_lt1
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc α₁ α₂) hcont hderiv_neg
      exact hanti ⟨le_rfl, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_rfl⟩ hlt
    refine ⟨hcap_le, ?_, ?_, hstrict_anti, ?_, ?_, ?_⟩
    · -- Attainment by dominantUniformProfile
      intro k α hα0 hα1
      have hcard_erase : ((Finset.univ.erase k).card : ℝ) = ((S - 1 : ℕ) : ℝ) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro i
          unfold dominantUniformProfile
          split_ifs
          · exact hα0
          · exact div_nonneg (by linarith) (le_of_lt hSm1_pos)
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
          have hk_val : dominantUniformProfile k α k = α := by
            unfold dominantUniformProfile; simp
          have herase_val :
              ∑ i ∈ Finset.univ.erase k, dominantUniformProfile k α i = 1 - α := by
            have hcongr :
                ∑ i ∈ Finset.univ.erase k, dominantUniformProfile k α i =
                  ∑ _i ∈ Finset.univ.erase k, (1 - α) / ((S - 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              unfold dominantUniformProfile
              rw [if_neg (Finset.ne_of_mem_erase hi)]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_erase, mul_div_cancel₀ _ hSm1_ne]
          linarith
      · unfold dominantUniformProfile; simp
      · unfold shannonDiversity dominanceEntropyCap binaryEntropy
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hk_val : dominantUniformProfile k α k = α := by
          unfold dominantUniformProfile; simp
        rw [hk_val]
        by_cases hα_eq : α = 1
        · subst hα_eq
          have herase0 :
              ∑ i ∈ Finset.univ.erase k,
                dominantUniformProfile k 1 i * Real.log (dominantUniformProfile k 1 i) = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            unfold dominantUniformProfile
            rw [if_neg (Finset.ne_of_mem_erase hi)]
            simp
          rw [herase0]
          simp
        · have h1m_pos : 0 < 1 - α := by
            have : α < 1 := lt_of_le_of_ne hα1 hα_eq
            linarith
          have herase :
              ∑ i ∈ Finset.univ.erase k,
                dominantUniformProfile k α i * Real.log (dominantUniformProfile k α i) =
                (1 - α) * Real.log ((1 - α) / ((S - 1 : ℕ) : ℝ)) := by
            have hcongr :
                ∑ i ∈ Finset.univ.erase k,
                  dominantUniformProfile k α i * Real.log (dominantUniformProfile k α i) =
                  ∑ _i ∈ Finset.univ.erase k,
                    ((1 - α) / ((S - 1 : ℕ) : ℝ)) *
                      Real.log ((1 - α) / ((S - 1 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              unfold dominantUniformProfile
              rw [if_neg (Finset.ne_of_mem_erase hi)]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_erase, ← mul_assoc,
              mul_div_cancel₀ _ hSm1_ne]
          rw [herase, Real.log_div (ne_of_gt h1m_pos) hSm1_ne]
          ring
    · -- Exact derivative of dominanceEntropyCap S
      intro α hα0 hα1
      exact hasDerivAt_dominanceEntropyCap hS hα0 hα1
    · -- dominanceEntropyCap S 1 = 0
      unfold dominanceEntropyCap binaryEntropy
      simp
    · -- dominanceEntropyCap S (1 / S) = ln S
      unfold dominanceEntropyCap binaryEntropy
      have h1m : (1 : ℝ) - 1 / (S : ℝ) = ((S - 1 : ℕ) : ℝ) / (S : ℝ) := by
        rw [hSm1_cast]
        field_simp [hS_ne]
      rw [h1m, one_div, Real.log_inv, Real.log_div hSm1_ne hS_ne]
      have hsum_coeff : (S : ℝ)⁻¹ + ((S - 1 : ℕ) : ℝ) / (S : ℝ) = 1 := by
        rw [hSm1_cast]
        field_simp [hS_ne]
        ring
      have hrw :
          -((S : ℝ)⁻¹ * -Real.log (S : ℝ) +
              ((S - 1 : ℕ) : ℝ) / (S : ℝ) * (Real.log ((S - 1 : ℕ) : ℝ) - Real.log (S : ℝ))) +
            ((S - 1 : ℕ) : ℝ) / (S : ℝ) * Real.log ((S - 1 : ℕ) : ℝ) =
          ((S : ℝ)⁻¹ + ((S - 1 : ℕ) : ℝ) / (S : ℝ)) * Real.log (S : ℝ) := by
        ring
      rw [hrw, hsum_coeff, one_mul]
    · -- Universal dominance threshold corollary
      intro p k α₀ hp hα₀_ge hα₀_le
      have hle1 : shannonDiversity p ≤ dominanceEntropyCap S (p k) := hcap_le p k hp
      have hpk1 : p k ≤ 1 := simplex_le_one hp k
      rcases eq_or_lt_of_le hα₀_le with rfl | hlt
      · exact hle1
      · exact le_trans hle1 (le_of_lt (hstrict_anti α₀ (p k) hα₀_ge hlt hpk1))

private lemma abs_sub_add_two_min (a b : ℝ) : |a - b| + 2 * min a b = a + b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_right h]
    ring

private lemma abs_sub_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ a + b := by
  have h := abs_sub_add_two_min a b
  have hmin : 0 ≤ min a b := le_min ha hb
  linarith

theorem solution_bray_curtis_geometry : TargetBrayCurtisGeometry := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 2a: Symmetry, [0,1] bounds, zero/disjoint characterizations, overlap identity, scale invariance
    intro S x y hx hy
    have hdenom_nonneg : 0 ≤ ∑ i : Fin S, (x i + y i) :=
      Finset.sum_nonneg (fun i _ => add_nonneg (hx i) (hy i))
    have hnum_nonneg : 0 ≤ ∑ i : Fin S, |x i - y i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hnum_le : ∑ i : Fin S, |x i - y i| ≤ ∑ i : Fin S, (x i + y i) :=
      Finset.sum_le_sum (fun i _ => abs_sub_le_add_of_nonneg (hx i) (hy i))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Symmetry
      unfold brayCurtis
      have hsum_comm : ∑ i : Fin S, (x i + y i) = ∑ i : Fin S, (y i + x i) :=
        Finset.sum_congr rfl (fun i _ => add_comm (x i) (y i))
      have habs_comm : ∑ i : Fin S, |x i - y i| = ∑ i : Fin S, |y i - x i| :=
        Finset.sum_congr rfl (fun i _ => abs_sub_comm (x i) (y i))
      rw [hsum_comm, habs_comm]
    · -- Non-negativity
      unfold brayCurtis
      split_ifs
      · exact le_rfl
      · exact div_nonneg hnum_nonneg hdenom_nonneg
    · -- Upper bound ≤ 1
      unfold brayCurtis
      split_ifs with h0
      · norm_num
      · have hpos : 0 < ∑ i : Fin S, (x i + y i) := lt_of_le_of_ne hdenom_nonneg (Ne.symm h0)
        exact (div_le_one hpos).mpr hnum_le
    · -- brayCurtis x y = 0 ↔ x = y
      unfold brayCurtis
      split_ifs with h0
      · constructor
        · intro _
          have hall := (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => add_nonneg (hx i) (hy i))).mp h0
          ext i
          have hi := hall i (Finset.mem_univ i)
          linarith [hx i, hy i]
        · intro _; rfl
      · rw [div_eq_zero_iff]
        constructor
        · rintro (hnum0 | hden0)
          · have hall := (Finset.sum_eq_zero_iff_of_nonneg
              (fun i _ => abs_nonneg (x i - y i))).mp hnum0
            ext i
            have hi := hall i (Finset.mem_univ i)
            exact sub_eq_zero.mp (abs_eq_zero.mp hi)
          · exact absurd hden0 h0
        · intro heq
          left
          subst heq
          simp
    · -- Min-overlap identity and disjoint-support characterization when total count > 0
      intro hpos
      have hne : ∑ i : Fin S, (x i + y i) ≠ 0 := ne_of_gt hpos
      have hdecomp :
          ∑ i : Fin S, |x i - y i| + 2 * ∑ i : Fin S, min (x i) (y i) =
            ∑ i : Fin S, (x i + y i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => abs_sub_add_two_min (x i) (y i))
      have hident :
          brayCurtis x y =
            1 - (2 * ∑ i : Fin S, min (x i) (y i)) / (∑ i : Fin S, (x i + y i)) := by
        unfold brayCurtis
        rw [if_neg hne]
        field_simp [hne]
        linarith
      refine ⟨hident, ?_⟩
      rw [hident]
      have hmin_nonneg : ∀ i ∈ Finset.univ, 0 ≤ min (x i) (y i) :=
        fun i _ => le_min (hx i) (hy i)
      constructor
      · intro h1
        have hfrac0 : (2 * ∑ i : Fin S, min (x i) (y i)) / (∑ i : Fin S, (x i + y i)) = 0 := by
          linarith
        have hsum0 : ∑ i : Fin S, min (x i) (y i) = 0 := by
          rcases div_eq_zero_iff.mp hfrac0 with hnum | hden
          · linarith
          · exact absurd hden hne
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg hmin_nonneg).mp hsum0 i (Finset.mem_univ i)
      · intro hdisj
        have hsum0 : ∑ i : Fin S, min (x i) (y i) = 0 :=
          Finset.sum_eq_zero (fun i _ => hdisj i)
        rw [hsum0, mul_zero, zero_div, sub_zero]
    · -- Positive scale invariance
      intro lam hlam
      unfold brayCurtis
      have hden_scale :
          ∑ i : Fin S, (lam * x i + lam * y i) = lam * ∑ i : Fin S, (x i + y i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hnum_scale :
          ∑ i : Fin S, |lam * x i - lam * y i| = lam * ∑ i : Fin S, |x i - y i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_pos hlam]
      rw [hden_scale, hnum_scale]
      by_cases h0 : ∑ i : Fin S, (x i + y i) = 0
      · rw [if_pos (by rw [h0, mul_zero]), if_pos h0]
      · rw [if_neg (mul_ne_zero (ne_of_gt hlam) h0), if_neg h0]
        rw [mul_div_mul_left _ _ (ne_of_gt hlam)]
  · -- Part 2b: Equal-depth / simplex L1 identity, exact triangle inequality & dominance separation
    intro S T hT x y z _hx _hy _hz hxT hyT hzT
    have h2T_pos : 0 < 2 * T := by linarith
    have h2T_ne : 2 * T ≠ 0 := ne_of_gt h2T_pos
    have hbc_eq : ∀ u v : Fin S → ℝ, (∑ i : Fin S, u i = T) → (∑ i : Fin S, v i = T) →
        brayCurtis u v = (∑ i : Fin S, |u i - v i|) / (2 * T) := by
      intro u v hu hv
      unfold brayCurtis
      have hden : ∑ i : Fin S, (u i + v i) = 2 * T := by
        rw [Finset.sum_add_distrib, hu, hv]
        ring
      rw [hden, if_neg h2T_ne]
    refine ⟨hbc_eq x y hxT hyT, ?_, ?_⟩
    · -- Exact triangle inequality on equal-depth profiles
      rw [hbc_eq x z hxT hzT, hbc_eq x y hxT hyT, hbc_eq y z hyT hzT, ← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt h2T_pos)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => abs_sub_le (x i) (y i) (z i))
    · -- Single-taxon dominance lower bound: |x k - y k| / T ≤ brayCurtis x y
      intro k
      rw [hbc_eq x y hxT hyT]
      have hsum_erase : ∑ i ∈ Finset.univ.erase k, (y i - x i) = x k - y k := by
        have hx_split := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)
        have hy_split := Finset.add_sum_erase Finset.univ y (Finset.mem_univ k)
        rw [Finset.sum_sub_distrib]
        linarith
      have htri : |x k - y k| ≤ ∑ i ∈ Finset.univ.erase k, |x i - y i| := by
        calc |x k - y k|
            = |∑ i ∈ Finset.univ.erase k, (y i - x i)| := by rw [hsum_erase]
          _ ≤ ∑ i ∈ Finset.univ.erase k, |y i - x i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.univ.erase k, |x i - y i| :=
              Finset.sum_congr rfl (fun i _ => abs_sub_comm (y i) (x i))
      have hsplit_abs :
          ∑ i : Fin S, |x i - y i| =
            |x k - y k| + ∑ i ∈ Finset.univ.erase k, |x i - y i| :=
        (Finset.add_sum_erase Finset.univ (fun i => |x i - y i|) (Finset.mem_univ k)).symm
      have h2le : 2 * |x k - y k| ≤ ∑ i : Fin S, |x i - y i| := by linarith
      have hrew : |x k - y k| / T = (2 * |x k - y k|) / (2 * T) := by
        field_simp [ne_of_gt hT]
      rw [hrew]
      exact div_le_div_of_nonneg_right h2le (le_of_lt h2T_pos)
  · -- Part 2c: Explicit unequal-depth counterexample to the triangle inequality
    refine ⟨![1, 0], ![1, 1], ![0, 1], ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · unfold brayCurtis
      norm_num [Fin.sum_univ_two]

private lemma dotProd_linearPredict_eq {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (v : Fin p → ℝ) (r : Fin n → ℝ) :
    dotProd (linearPredict X v) r = ∑ j : Fin p, v j * ∑ i : Fin n, X i j * r i := by
  unfold dotProd linearPredict
  calc ∑ i : Fin n, (∑ j : Fin p, X i j * v j) * r i
      = ∑ i : Fin n, ∑ j : Fin p, v j * (X i j * r i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j : Fin p, ∑ i : Fin n, v j * (X i j * r i) := Finset.sum_comm
    _ = ∑ j : Fin p, v j * ∑ i : Fin n, X i j * r i := by
          exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)

private lemma sqNorm_add {n : ℕ} (u v : Fin n → ℝ) :
    sqNorm (fun i => u i + v i) = sqNorm u + 2 * dotProd u v + sqNorm v := by
  unfold sqNorm dotProd
  have hterm : ∀ i : Fin n, (u i + v i) * (u i + v i) =
      u i * u i + 2 * (u i * v i) + v i * v i := fun i => by ring
  calc ∑ i : Fin n, (u i + v i) * (u i + v i)
      = ∑ i : Fin n, (u i * u i + 2 * (u i * v i) + v i * v i) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i : Fin n, u i * u i + ∑ i : Fin n, 2 * (u i * v i) + ∑ i : Fin n, v i * v i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ i : Fin n, u i * u i + 2 * ∑ i : Fin n, u i * v i + ∑ i : Fin n, v i * v i := by
          rw [← Finset.mul_sum]

private lemma sqNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ sqNorm u := by
  unfold sqNorm dotProd
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

private lemma sqNorm_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : sqNorm u = 0 ↔ u = 0 := by
  unfold sqNorm dotProd
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (u i))]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · intro h i _
    subst h
    simp

private lemma linearPredict_sub {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (β₁ β₂ : Fin p → ℝ) (i : Fin n) :
    linearPredict X (fun j => β₁ j - β₂ j) i = linearPredict X β₁ i - linearPredict X β₂ i := by
  unfold linearPredict
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem solution_scorad_regression_orthogonality : TargetSCORADRegressionOrthogonality := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 3a: Normal equations ↔ global OLS optimality, Pythagoras & full-rank uniqueness
    intro n p X y βhat
    have hdecomp_of_normal : SatisfiesNormalEq X y βhat →
        ∀ β : Fin p → ℝ,
          residualSumSq X y β =
            residualSumSq X y βhat +
              sqNorm (fun i => linearPredict X βhat i - linearPredict X β i) := by
      intro hnorm β
      have hres_split :
          residualVec X y β =
            fun i => residualVec X y βhat i +
              linearPredict X (fun j => βhat j - β j) i := by
        ext i
        rw [linearPredict_sub]
        unfold residualVec
        ring
      have horth :
          dotProd (residualVec X y βhat) (linearPredict X (fun j => βhat j - β j)) = 0 := by
        have hcomm :
            dotProd (residualVec X y βhat) (linearPredict X (fun j => βhat j - β j)) =
              dotProd (linearPredict X (fun j => βhat j - β j)) (residualVec X y βhat) := by
          unfold dotProd
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        rw [hcomm, dotProd_linearPredict_eq]
        exact Finset.sum_eq_zero (fun j _ => by rw [hnorm j, mul_zero])
      have hfun_eq :
          linearPredict X (fun j => βhat j - β j) =
            fun i => linearPredict X βhat i - linearPredict X β i := by
        ext i
        exact linearPredict_sub X βhat β i
      unfold residualSumSq
      rw [hres_split, sqNorm_add, horth, mul_zero, add_zero, hfun_eq]
    have hiff :
        SatisfiesNormalEq X y βhat ↔
          ∀ β : Fin p → ℝ, residualSumSq X y βhat ≤ residualSumSq X y β := by
      constructor
      · intro hnorm β
        rw [hdecomp_of_normal hnorm β]
        linarith [sqNorm_nonneg (fun i => linearPredict X βhat i - linearPredict X β i)]
      · intro hmin j
        let a : ℝ := ∑ i : Fin n, X i j * X i j
        let b : ℝ := ∑ i : Fin n, X i j * residualVec X y βhat i
        have hquad : ∀ t : ℝ, 0 ≤ t * t * a - 2 * t * b := by
          intro t
          let βt : Fin p → ℝ := fun k => if k = j then βhat k + t else βhat k
          have hpred_t : ∀ i : Fin n,
              linearPredict X βt i = linearPredict X βhat i + t * X i j := by
            intro i
            unfold linearPredict
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            rw [← Finset.add_sum_erase Finset.univ (fun k => X i k * βhat k) (Finset.mem_univ j)]
            have hcongr :
                ∑ k ∈ Finset.univ.erase j, X i k * βt k =
                  ∑ k ∈ Finset.univ.erase j, X i k * βhat k := by
              refine Finset.sum_congr rfl (fun k hk => ?_)
              dsimp only [βt]
              rw [if_neg (Finset.ne_of_mem_erase hk)]
            rw [hcongr]
            dsimp only [βt]
            rw [if_pos rfl]
            ring
          have hres_t : residualVec X y βt = fun i => residualVec X y βhat i + (-(t * X i j)) := by
            ext i
            unfold residualVec
            rw [hpred_t i]
            ring
          have hrss_t :
              residualSumSq X y βt = residualSumSq X y βhat - 2 * t * b + t * t * a := by
            unfold residualSumSq
            rw [hres_t, sqNorm_add]
            have hcross :
                dotProd (residualVec X y βhat) (fun i => -(t * X i j)) = -t * b := by
              unfold dotProd
              dsimp only [b]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring)
            have hsq : sqNorm (fun i => -(t * X i j)) = t * t * a := by
              unfold sqNorm dotProd
              dsimp only [a]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring)
            rw [hcross, hsq]
            ring
          have hle := hmin βt
          linarith
        have ha_nonneg : 0 ≤ a := Finset.sum_nonneg (fun i _ => mul_self_nonneg (X i j))
        by_cases ha0 : a = 0
        · have hb := hquad b
          rw [ha0, mul_zero, zero_sub] at hb
          have hb2 : b * b ≤ 0 := by linarith
          exact mul_self_eq_zero.mp (le_antisymm hb2 (mul_self_nonneg b))
        · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
          have hstep := hquad (b / a)
          have hsimp : (b / a) * (b / a) * a - 2 * (b / a) * b = -(b * b / a) := by
            field_simp [ha0]
            ring
          rw [hsimp] at hstep
          have hb2_nonpos : b * b ≤ 0 := by
            have hdiv : b * b / a ≤ 0 := by linarith
            have := mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt ha_pos)
            rwa [div_mul_cancel₀ _ ha0] at this
          exact mul_self_eq_zero.mp (le_antisymm hb2_nonpos (mul_self_nonneg b))
    refine ⟨hiff, ?_, ?_⟩
    · intro hnorm
      have horth_col : ∀ v : Fin p → ℝ, dotProd (linearPredict X v) (residualVec X y βhat) = 0 := by
        intro v
        rw [dotProd_linearPredict_eq]
        exact Finset.sum_eq_zero (fun j _ => by rw [hnorm j, mul_zero])
      refine ⟨hdecomp_of_normal hnorm, horth_col, ?_⟩
      have hy_split : y = fun i => linearPredict X βhat i + residualVec X y βhat i := by
        ext i
        unfold residualVec
        ring
      calc sqNorm y
          = sqNorm (fun i => linearPredict X βhat i + residualVec X y βhat i) := by
              conv_lhs => rw [hy_split]
        _ = sqNorm (linearPredict X βhat) +
              2 * dotProd (linearPredict X βhat) (residualVec X y βhat) +
              residualSumSq X y βhat := by
              unfold residualSumSq
              exact sqNorm_add _ _
        _ = sqNorm (linearPredict X βhat) + residualSumSq X y βhat := by
              rw [horth_col βhat, mul_zero, add_zero]
    · -- Uniqueness under full column rank
      intro hfull β₁ β₂ h1 h2
      have hdecomp1 :
          residualSumSq X y β₂ =
            residualSumSq X y β₁ +
              sqNorm (fun i => linearPredict X β₁ i - linearPredict X β₂ i) := by
        have hres_split :
            residualVec X y β₂ =
              fun i => residualVec X y β₁ i +
                linearPredict X (fun j => β₁ j - β₂ j) i := by
          ext i
          rw [linearPredict_sub]
          unfold residualVec
          ring
        have horth1 :
            dotProd (residualVec X y β₁) (linearPredict X (fun j => β₁ j - β₂ j)) = 0 := by
          have hcomm :
              dotProd (residualVec X y β₁) (linearPredict X (fun j => β₁ j - β₂ j)) =
                dotProd (linearPredict X (fun j => β₁ j - β₂ j)) (residualVec X y β₁) := by
            unfold dotProd
            exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
          rw [hcomm, dotProd_linearPredict_eq]
          exact Finset.sum_eq_zero (fun j _ => by rw [h1 j, mul_zero])
        have hfun_eq :
            linearPredict X (fun j => β₁ j - β₂ j) =
              fun i => linearPredict X β₁ i - linearPredict X β₂ i := by
          ext i
          exact linearPredict_sub X β₁ β₂ i
        unfold residualSumSq
        rw [hres_split, sqNorm_add, horth1, mul_zero, add_zero, hfun_eq]
      have hle12 : residualSumSq X y β₁ ≤ residualSumSq X y β₂ := by
        rw [hdecomp1]
        linarith [sqNorm_nonneg (fun i => linearPredict X β₁ i - linearPredict X β₂ i)]
      have hle21 : residualSumSq X y β₂ ≤ residualSumSq X y β₁ := by
        have hres_split :
            residualVec X y β₁ =
              fun i => residualVec X y β₂ i +
                linearPredict X (fun j => β₂ j - β₁ j) i := by
          ext i
          rw [linearPredict_sub]
          unfold residualVec
          ring
        have horth2 :
            dotProd (residualVec X y β₂) (linearPredict X (fun j => β₂ j - β₁ j)) = 0 := by
          have hcomm :
              dotProd (residualVec X y β₂) (linearPredict X (fun j => β₂ j - β₁ j)) =
                dotProd (linearPredict X (fun j => β₂ j - β₁ j)) (residualVec X y β₂) := by
            unfold dotProd
            exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
          rw [hcomm, dotProd_linearPredict_eq]
          exact Finset.sum_eq_zero (fun j _ => by rw [h2 j, mul_zero])
        unfold residualSumSq
        rw [hres_split, sqNorm_add, horth2, mul_zero, add_zero]
        linarith [sqNorm_nonneg (linearPredict X (fun j => β₂ j - β₁ j))]
      have hsq0 : sqNorm (linearPredict X (fun j => β₁ j - β₂ j)) = 0 := by
        have hfun_eq :
            linearPredict X (fun j => β₁ j - β₂ j) =
              fun i => linearPredict X β₁ i - linearPredict X β₂ i := by
          ext i
          exact linearPredict_sub X β₁ β₂ i
        rw [hfun_eq]
        linarith
      have hpred0 : linearPredict X (fun j => β₁ j - β₂ j) = 0 :=
        (sqNorm_eq_zero_iff _).mp hsq0
      have hdiff0 : (fun j => β₁ j - β₂ j) = 0 := hfull _ hpred0
      ext j
      have hj := congrFun hdiff0 j
      dsimp only [Pi.zero_apply] at hj
      linarith
  · -- Part 3b: Intercept-inclusive ANOVA variance decomposition & exact R² = cor(y, ŷ)²
    intro n p _hn X y βhat hnorm ⟨c, hc⟩
    dsimp only
    have horth_col : ∀ v : Fin p → ℝ, dotProd (linearPredict X v) (residualVec X y βhat) = 0 := by
      intro v
      rw [dotProd_linearPredict_eq]
      exact Finset.sum_eq_zero (fun j _ => by rw [hnorm j, mul_zero])
    have hsum_r : ∑ i : Fin n, residualVec X y βhat i = 0 := by
      have h := horth_col c
      unfold dotProd at h
      have hcongr :
          ∑ i : Fin n, linearPredict X c i * residualVec X y βhat i =
            ∑ i : Fin n, residualVec X y βhat i :=
        Finset.sum_congr rfl (fun i _ => by rw [hc i, one_mul])
      linarith
    have hmean_eq : sampleMean (linearPredict X βhat) = sampleMean y := by
      unfold sampleMean
      have hsum_eq : ∑ i : Fin n, linearPredict X βhat i = ∑ i : Fin n, y i := by
        have hsub :
            ∑ i : Fin n, y i - ∑ i : Fin n, linearPredict X βhat i =
              ∑ i : Fin n, residualVec X y βhat i := by
          rw [← Finset.sum_sub_distrib]
          rfl
        linarith
      rw [hsum_eq]
    have horth_c :
        dotProd (fun i => linearPredict X βhat i - sampleMean y) (residualVec X y βhat) = 0 := by
      unfold dotProd
      have hsplit :
          ∑ i : Fin n, (linearPredict X βhat i - sampleMean y) * residualVec X y βhat i =
            dotProd (linearPredict X βhat) (residualVec X y βhat) -
              sampleMean y * ∑ i : Fin n, residualVec X y βhat i := by
        unfold dotProd
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsplit, horth_col βhat, hsum_r, mul_zero, sub_zero]
    have hyc_split :
        (fun i : Fin n => y i - sampleMean y) =
          fun i => (linearPredict X βhat i - sampleMean y) + residualVec X y βhat i := by
      ext i
      unfold residualVec
      ring
    have hanova :
        sqNorm (fun i => y i - sampleMean y) =
          sqNorm (fun i => linearPredict X βhat i - sampleMean y) +
            sqNorm (residualVec X y βhat) := by
      calc sqNorm (fun i => y i - sampleMean y)
          = sqNorm (fun i => (linearPredict X βhat i - sampleMean y) +
              residualVec X y βhat i) := by
              conv_lhs => rw [hyc_split]
        _ = sqNorm (fun i => linearPredict X βhat i - sampleMean y) +
              2 * dotProd (fun i => linearPredict X βhat i - sampleMean y)
                (residualVec X y βhat) +
              sqNorm (residualVec X y βhat) := sqNorm_add _ _
        _ = sqNorm (fun i => linearPredict X βhat i - sampleMean y) +
              sqNorm (residualVec X y βhat) := by
              rw [horth_c, mul_zero, add_zero]
    have hdot_eq :
        dotProd (fun i => y i - sampleMean y) (fun i => linearPredict X βhat i - sampleMean y) =
          sqNorm (fun i => linearPredict X βhat i - sampleMean y) := by
      unfold dotProd sqNorm
      have hsplit :
          ∑ i : Fin n, (y i - sampleMean y) * (linearPredict X βhat i - sampleMean y) =
            ∑ i : Fin n, (linearPredict X βhat i - sampleMean y) *
                (linearPredict X βhat i - sampleMean y) +
              dotProd (fun i => linearPredict X βhat i - sampleMean y)
                (residualVec X y βhat) := by
        unfold dotProd
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold residualVec
        ring
      rw [hsplit, horth_c, add_zero]
      rfl
    refine ⟨hsum_r, hmean_eq, horth_c, hanova, hdot_eq, ?_⟩
    intro htss hess
    have htss_ne : sqNorm (fun i => y i - sampleMean y) ≠ 0 := ne_of_gt htss
    have hess_ne : sqNorm (fun i => linearPredict X βhat i - sampleMean y) ≠ 0 := ne_of_gt hess
    refine ⟨?_, ?_, div_nonneg (le_of_lt hess) (le_of_lt htss), ?_⟩
    · rw [hdot_eq]
      field_simp [htss_ne, hess_ne]
    · field_simp [htss_ne]
      linarith
    · rw [div_le_one htss]
      linarith [sqNorm_nonneg (residualVec X y βhat)]
  · -- Part 3c: Cauchy–Schwarz MAE ≤ RMSE bound
    intro n r hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
    have hcs : (∑ i : Fin n, |r i|) ^ 2 ≤ (n : ℝ) * sqNorm r := by
      have hdouble_nonneg :
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|r i| - |r j|) ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      have hdouble_eq :
          ∑ i : Fin n, ∑ j : Fin n, (|r i| - |r j|) ^ 2 =
            2 * ((n : ℝ) * sqNorm r - (∑ i : Fin n, |r i|) ^ 2) := by
        have hstep1 :
            ∑ i : Fin n, ∑ j : Fin n, (|r i| - |r j|) ^ 2 =
              ∑ i : Fin n, ∑ j : Fin n, (r i * r i - 2 * (|r i| * |r j|) + r j * r j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          have hi : |r i| ^ 2 = r i * r i := by rw [sq_abs, sq]
          have hj : |r j| ^ 2 = r j * r j := by rw [sq_abs, sq]
          nlinarith [hi, hj]
        rw [hstep1]
        have h1 :
            ∑ i : Fin n, ∑ j : Fin n, (r i * r i - 2 * (|r i| * |r j|) + r j * r j) =
              (∑ i : Fin n, ∑ _j : Fin n, r i * r i) -
                (∑ i : Fin n, ∑ j : Fin n, 2 * (|r i| * |r j|)) +
                (∑ _i : Fin n, ∑ j : Fin n, r j * r j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [h1]
        have ha : ∑ i : Fin n, ∑ _j : Fin n, r i * r i = (n : ℝ) * sqNorm r := by
          unfold sqNorm dotProd
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
        have hc : ∑ _i : Fin n, ∑ j : Fin n, r j * r j = (n : ℝ) * sqNorm r := by
          unfold sqNorm dotProd
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hb : ∑ i : Fin n, ∑ j : Fin n, 2 * (|r i| * |r j|) =
            2 * (∑ i : Fin n, |r i|) ^ 2 := by
          have hinner : ∀ i : Fin n,
              ∑ j : Fin n, 2 * (|r i| * |r j|) = (2 * |r i|) * ∑ j : Fin n, |r j| := by
            intro i
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by ring)
          simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [ha, hb, hc]
        ring
      linarith
    unfold meanAbsError rootMeanSqError
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    have hrew : sqNorm r / (n : ℝ) = ((n : ℝ) * sqNorm r) / (n : ℝ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]
    rw [hrew]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

end BioProblems.Proofs.AtopicMicrobiomeDiversity
