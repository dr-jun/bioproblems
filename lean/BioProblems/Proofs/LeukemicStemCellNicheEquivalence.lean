import BioProblems.Statements.LeukemicStemCellNicheEquivalence

/-!
# Verified Proofs: Niche-Controlled Proliferation of Leukemic Stem Cells

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.LeukemicStemCellNicheEquivalence` for Harnisch et al. (2026),
*Bulletin of Mathematical Biology* (`PMC13789009`).
-/

namespace BioProblems.Proofs.LeukemicStemCellNicheEquivalence

open BioProblems.Statements.LeukemicStemCellNicheEquivalence

theorem solution_monoclonal_equivalence_and_stability :
    TargetMonoclonalEquivalenceAndStability := by
  refine ⟨?_, ?_⟩
  · intro tAQ tQA KQ KA pA dA c htAQ htQA hKQ hKA hpA hdc
    have hpA_ne : pA ≠ 0 := ne_of_gt hpA
    have hal_lt1 : (pA - dA - c) / pA < 1 := by
      rw [div_lt_one hpA]; linarith
    refine ⟨hal_lt1, by ring, ?_, ?_, ?_⟩
    · intro hal_neg
      have hpa : pA * ((pA - dA - c) / pA) < 0 := mul_neg_of_pos_of_neg hpA hal_neg
      exact ⟨by linarith, by nlinarith⟩
    · intro hal_pos
      have hpa : 0 < pA * ((pA - dA - c) / pA) := mul_pos hpA hal_pos
      nlinarith
    · intro hal_pos
      set al := (pA - dA - c) / pA with hal_def
      have h1mal : 0 < 1 - al := by linarith
      have hal_ne : al ≠ 0 := ne_of_gt hal_pos
      have htAQ_ne : tAQ ≠ 0 := ne_of_gt htAQ
      have hKA_ne : KA ≠ 0 := ne_of_gt hKA
      have hKQ_ne : KQ ≠ 0 := ne_of_gt hKQ
      have hden_pos : 0 < al * KA * tAQ + (1 - al) * KQ * tQA := by
        have h1 : 0 < al * KA * tAQ := mul_pos (mul_pos hal_pos hKA) htAQ
        have h2 : 0 < (1 - al) * KQ * tQA := mul_pos (mul_pos h1mal hKQ) htQA
        linarith
      have hden_ne : al * KA * tAQ + (1 - al) * KQ * tQA ≠ 0 := ne_of_gt hden_pos
      have hratio_pos : 0 < (tQA / tAQ) * (KQ / KA) * ((1 - al) / al) :=
        mul_pos (mul_pos (div_pos htQA htAQ) (div_pos hKQ hKA)) (div_pos h1mal hal_pos)
      have h1r_pos : 0 < 1 + (tQA / tAQ) * (KQ / KA) * ((1 - al) / al) := by linarith
      have h1r_ne : 1 + (tQA / tAQ) * (KQ / KA) * ((1 - al) / al) ≠ 0 := ne_of_gt h1r_pos
      have hNQ_eq : KQ / (1 + (tQA / tAQ) * (KQ / KA) * ((1 - al) / al)) =
          al * KA * KQ * tAQ / (al * KA * tAQ + (1 - al) * KQ * tQA) := by
        field_simp [h1r_ne, hden_ne, htAQ_ne, hKA_ne, hal_ne]
      have hpal : pA * al = pA - dA - c := by
        rw [hal_def]; exact mul_div_cancel₀ _ hpA_ne
      have hpal0 : (1 - al) * pA - dA - c = 0 := by linarith [hpal]
      refine ⟨div_pos hKQ h1r_pos, (div_lt_iff₀ h1r_pos).mpr (by nlinarith),
        mul_pos hal_pos hKA, by nlinarith, ?_, ?_, ?_, ?_, ?_⟩
      · unfold fQHoff
        rw [hNQ_eq]
        field_simp [hden_ne, hKQ_ne, hKA_ne]
        ring
      · unfold fAHoff fQHoff
        rw [hNQ_eq]
        have hzer : pA * (1 - al * KA / KA) - dA - c = 0 := by
          rw [mul_div_cancel_right₀ al hKA_ne]; linarith [hpal0]
        have hfQ : tAQ * (1 - al * KA * KQ * tAQ / (al * KA * tAQ + (1 - al) * KQ * tQA) / KQ) *
            (al * KA) - tQA * (1 - al * KA / KA) *
            (al * KA * KQ * tAQ / (al * KA * tAQ + (1 - al) * KQ * tQA)) = 0 := by
          field_simp [hden_ne, hKQ_ne, hKA_ne]; ring
        rw [hfQ, hzer]; ring
      · have hterm1 : 0 < (1 - al) * tQA := mul_pos h1mal htQA
        have hterm2 : 0 < al * KA * tAQ / KQ := div_pos (mul_pos (mul_pos hal_pos hKA) htAQ) hKQ
        have hterm3 : 0 < pA * al := mul_pos hpA hal_pos
        have hterm4 : 0 < KQ * tAQ * tQA / (al * KA * tAQ + (1 - al) * KQ * tQA) :=
          div_pos (mul_pos (mul_pos hKQ htAQ) htQA) hden_pos
        linarith
      · ring
      · have h1 : 0 < al * KA * tAQ / KQ + (1 - al) * tQA :=
          add_pos (div_pos (mul_pos (mul_pos hal_pos hKA) htAQ) hKQ) (mul_pos h1mal htQA)
        have h2 : 0 < pA * al := mul_pos hpA hal_pos
        have heq : (-((1 - al) * tQA + al * KA * tAQ / KQ)) *
            (-pA * al - KQ * tAQ * tQA / (al * KA * tAQ + (1 - al) * KQ * tQA)) -
            KQ * tAQ * tQA / (al * KA * tAQ + (1 - al) * KQ * tQA) *
            ((1 - al) * tQA + al * KA * tAQ / KQ) =
            (al * KA * tAQ / KQ + (1 - al) * tQA) * pA * al := by ring
        rw [heq]
        nlinarith
  · intro tAQ tQA KQ pA dA c htAQ htQA hKQ hpA hdc
    have hpt_pos : 0 < pA * tAQ := mul_pos hpA htAQ
    have hpt_ne : pA * tAQ ≠ 0 := ne_of_gt hpt_pos
    have hal_lt1 : (pA * tAQ - dA - c) / (pA * tAQ) < 1 := by
      rw [div_lt_one hpt_pos]; linarith
    have hptal : pA * tAQ * ((pA * tAQ - dA - c) / (pA * tAQ)) = pA * tAQ - dA - c :=
      mul_div_cancel₀ _ hpt_ne
    refine ⟨hal_lt1, by nlinarith [hptal], ?_, ?_, ?_⟩
    · intro hal_neg
      exact ⟨by linarith, by nlinarith [mul_pos hpt_pos htQA]⟩
    · intro hal_pos
      nlinarith [mul_pos hpt_pos htQA]
    · intro hal_pos
      set al := (pA * tAQ - dA - c) / (pA * tAQ) with hal_def
      have h1mal : 0 < 1 - al := by linarith
      have h1mal_ne : 1 - al ≠ 0 := ne_of_gt h1mal
      have htAQ_ne : tAQ ≠ 0 := ne_of_gt htAQ
      have hKQ_ne : KQ ≠ 0 := ne_of_gt hKQ
      have hptal' : pA * tAQ * al = pA * tAQ - dA - c := hptal
      refine ⟨mul_pos hal_pos hKQ, by nlinarith,
        div_pos (mul_pos (mul_pos htQA hal_pos) hKQ) (mul_pos htAQ h1mal), ?_, ?_, ?_, ?_, ?_⟩
      · unfold fQPed; field_simp [hKQ_ne, htAQ_ne, h1mal_ne]; ring
      · unfold fAPed fQPed
        have hfQ : tAQ * (1 - al * KQ / KQ) * (tQA * al * KQ / (tAQ * (1 - al))) -
            tQA * (al * KQ) = 0 := by field_simp [hKQ_ne, htAQ_ne, h1mal_ne]; ring
        rw [hfQ, neg_zero, zero_add]
        have hrem : pA * tAQ * (1 - al) - (dA + c) = 0 := by linarith [hptal']
        have heq : pA * tQA * (al * KQ) - (dA + c) * (tQA * al * KQ / (tAQ * (1 - al))) =
            (tQA * al * KQ / (tAQ * (1 - al))) * (pA * tAQ * (1 - al) - (dA + c)) := by
          field_simp [htAQ_ne, h1mal_ne]
        rw [heq, hrem, mul_zero]
      · have h1 : 0 < tQA / (1 - al) := div_pos htQA h1mal
        have h2 : 0 < tAQ * (1 + pA) * (1 - al) := mul_pos (mul_pos htAQ (by linarith)) h1mal
        have htr_eq : -(-tQA / (1 - al) + -tAQ * (1 + pA) * (1 - al)) =
            tQA / (1 - al) + tAQ * (1 + pA) * (1 - al) := by ring
        linarith
      · field_simp [h1mal_ne]; ring
      · have heq : -tQA / (1 - al) * (-tAQ * (1 + pA) * (1 - al)) -
            tAQ * (1 - al) * (tQA * (pA + 1 / (1 - al))) = pA * tAQ * tQA * al := by
          field_simp [h1mal_ne]; ring
        rw [heq]
        exact mul_pos (mul_pos (mul_pos hpA htAQ) htQA) hal_pos

theorem solution_two_clone_competitive_exclusion_and_audit :
    TargetTwoCloneCompetitiveExclusionAndAudit := by
  refine ⟨?_, ?_⟩
  · intro KQ KA tAQn tQAn tAQl tQAl pAl aln all_ al1 hKQ hKA htAQn htQAn htAQl htQAl hpAl haln0 haln1 hall1
    have h1maln : 0 < 1 - aln := by linarith
    have hden_pos : 0 < aln * KA * tAQn + (1 - aln) * KQ * tQAn :=
      add_pos (mul_pos (mul_pos haln0 hKA) htAQn) (mul_pos (mul_pos h1maln hKQ) htQAn)
    have hden_ne : aln * KA * tAQn + (1 - aln) * KQ * tQAn ≠ 0 := ne_of_gt hden_pos
    have hdet : (-(1 - aln) * tQAl) *
        (-KQ * tAQl * tQAn * (1 - aln) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn) - pAl * (aln - all_)) -
        KQ * tAQl * tQAn * (1 - aln) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn) *
        ((1 - aln) * tQAl) = (1 - aln) * tQAl * pAl * (aln - all_) := by ring
    have htr : -(-(1 - aln) * tQAl +
        (-KQ * tAQl * tQAn * (1 - aln) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn) - pAl * (aln - all_))) =
        d1HoffExact KQ KA tAQn tQAn tAQl tQAl pAl aln all_ := by
      unfold d1HoffExact; ring
    refine ⟨hdet, htr, ?_, ?_⟩
    · rw [hdet, htr]
      constructor
      · rintro ⟨hd0, _⟩
        have hfac : 0 < (1 - aln) * tQAl * pAl := mul_pos (mul_pos h1maln htQAl) hpAl
        have hdiff : 0 < aln - all_ := pos_of_mul_pos_right hd0 (le_of_lt hfac)
        linarith
      · intro hlt
        have hdiff : 0 < aln - all_ := by linarith
        refine ⟨mul_pos (mul_pos (mul_pos h1maln htQAl) hpAl) hdiff, ?_⟩
        unfold d1HoffExact
        have h1 : 0 < (1 - aln) * tQAl := mul_pos h1maln htQAl
        have h2 : 0 < KQ * tAQl * tQAn * (1 - aln) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn) :=
          div_pos (mul_pos (mul_pos (mul_pos hKQ htAQl) htQAn) h1maln) hden_pos
        have h3 : 0 < pAl * (aln - all_) := mul_pos hpAl hdiff
        linarith
    · unfold d1HoffExact d1HoffPub
      field_simp [hden_ne]
      ring
  · intro tAQl tQAl pAn pAl aln all_ htAQl htQAl hpAn hpAl haln0 haln1 hall1
    have h1maln : 0 < 1 - aln := by linarith
    have h1mall : 0 < 1 - all_ := by linarith
    have hdet : (-tQAl) * (-tAQl * (1 - aln + pAl * (1 - all_))) -
        tAQl * (1 - aln) * (tQAl * (1 + pAl)) = tQAl * tAQl * pAl * (aln - all_) := by ring
    have htr : -(-tQAl + -tAQl * (1 - aln + pAl * (1 - all_))) =
        d1PedExact tAQl tQAl pAl aln all_ := by
      unfold d1PedExact; ring
    refine ⟨hdet, htr, ?_, ?_⟩
    · rw [hdet, htr]
      constructor
      · rintro ⟨hd0, _⟩
        have hfac : 0 < tQAl * tAQl * pAl := mul_pos (mul_pos htQAl htAQl) hpAl
        have hdiff : 0 < aln - all_ := pos_of_mul_pos_right hd0 (le_of_lt hfac)
        linarith
      · intro hlt
        have hdiff : 0 < aln - all_ := by linarith
        refine ⟨mul_pos (mul_pos (mul_pos htQAl htAQl) hpAl) hdiff, ?_⟩
        unfold d1PedExact
        have h1 : 0 < 1 - aln + pAl * (1 - all_) := by nlinarith
        nlinarith
    · unfold d1PedExact d1PedPub; ring

theorem solution_unified_model_equilibrium_and_dulac :
    TargetUnifiedModelEquilibriumAndDulac := by
  refine ⟨?_, ?_⟩
  · intro tAQ tQA KQ KA pA pQ dA c htAQ htQA hKQ hKA hpA hpQ hdc
    have h0 : uniQuad tAQ tQA KQ KA pA pQ dA c 0 =
        (pA + tAQ * pQ - (dA + c)) * KA ^ 2 * KQ * tQA := by
      unfold uniQuad; ring
    have hK : uniQuad tAQ tQA KQ KA pA pQ dA c KA = -KA ^ 3 * tAQ * (dA + c) := by
      unfold uniQuad; ring
    refine ⟨h0, hK, ?_⟩
    intro hal
    set al := pA + tAQ * pQ - (dA + c) with hal_def
    set kap := tAQ * KA - tQA * KQ with hkap_def
    set b2 := -kap * pA with hb2_def
    set b1 := (kap * (al + pA) - KA * tAQ * (pA + tAQ * pQ)) * KA with hb1_def
    set b0 := al * KA ^ 2 * KQ * tQA with hb0_def
    have hu_eq : ∀ x : ℝ, uniQuad tAQ tQA KQ KA pA pQ dA c x = b2 * x ^ 2 + b1 * x + b0 := by
      intro x; unfold uniQuad; rfl
    have hu0_pos : 0 < uniQuad tAQ tQA KQ KA pA pQ dA c 0 := by
      rw [h0]; exact mul_pos (mul_pos (mul_pos hal (sq_pos_of_pos hKA)) hKQ) htQA
    have huK_neg : uniQuad tAQ tQA KQ KA pA pQ dA c KA < 0 := by
      rw [hK]
      have : 0 < KA ^ 3 * tAQ * (dA + c) := mul_pos (mul_pos (pow_pos hKA 3) htAQ) hdc
      linarith
    have hcont : ContinuousOn (fun x => uniQuad tAQ tQA KQ KA pA pQ dA c x) (Set.Icc 0 KA) := by
      refine Continuous.continuousOn ?_
      unfold uniQuad; fun_prop
    -- Existence of root in `(0, KA)` via IVT
    have hmem : (0 : ℝ) ∈ Set.Icc (uniQuad tAQ tQA KQ KA pA pQ dA c KA)
        (uniQuad tAQ tQA KQ KA pA pQ dA c 0) := ⟨le_of_lt huK_neg, le_of_lt hu0_pos⟩
    obtain ⟨NA, hNA_mem, hNA_root⟩ :=
      intermediate_value_Icc' (le_of_lt hKA) hcont hmem
    have hNA_pos : 0 < NA := by
      rcases eq_or_lt_of_le hNA_mem.1 with rfl | hgt
      · linarith [hu0_pos, hNA_root]
      · exact hgt
    have hNA_lt : NA < KA := by
      rcases eq_or_lt_of_le hNA_mem.2 with rfl | hlt
      · linarith [huK_neg, hNA_root]
      · exact hlt
    -- Show `NQ` properties and ODE equilibrium for any root in `(0, KA)`
    have h_eq_props : ∀ x : ℝ, 0 < x → x < KA → uniQuad tAQ tQA KQ KA pA pQ dA c x = 0 →
        let NQ := tAQ * KA * KQ * x / (tQA * KA * KQ + kap * x)
        0 < NQ ∧ NQ < KQ ∧ fQUni tAQ tQA KQ KA NQ x = 0 ∧ fAUni tAQ tQA KQ KA pA pQ dA c NQ x = 0 := by
      intro x hx0 hxK hrx
      have hden_eq : tQA * KA * KQ + kap * x = tQA * KQ * (KA - x) + tAQ * KA * x := by
        rw [hkap_def]; ring
      have hden_pos : 0 < tQA * KA * KQ + kap * x := by
        rw [hden_eq]
        exact add_pos (mul_pos (mul_pos htQA hKQ) (by linarith)) (mul_pos (mul_pos htAQ hKA) hx0)
      have hden_ne : tQA * KA * KQ + kap * x ≠ 0 := ne_of_gt hden_pos
      have hKQ_ne : KQ ≠ 0 := ne_of_gt hKQ
      have hKA_ne : KA ≠ 0 := ne_of_gt hKA
      have hNQ_pos : 0 < tAQ * KA * KQ * x / (tQA * KA * KQ + kap * x) :=
        div_pos (mul_pos (mul_pos (mul_pos htAQ hKA) hKQ) hx0) hden_pos
      have hNQ_lt : tAQ * KA * KQ * x / (tQA * KA * KQ + kap * x) < KQ := by
        rw [div_lt_iff₀ hden_pos, hden_eq]
        have : 0 < KQ * (tQA * KQ * (KA - x)) :=
          mul_pos hKQ (mul_pos (mul_pos htQA hKQ) (by linarith))
        nlinarith
      have hfQ : fQUni tAQ tQA KQ KA (tAQ * KA * KQ * x / (tQA * KA * KQ + kap * x)) x = 0 := by
        unfold fQUni
        set D := tQA * KA * KQ + kap * x with hD_def
        have hD_ne : D ≠ 0 := hden_ne
        field_simp [hD_ne, hKQ_ne, hKA_ne]
        rw [hD_def, hkap_def]; ring
      have hfA : fAUni tAQ tQA KQ KA pA pQ dA c
          (tAQ * KA * KQ * x / (tQA * KA * KQ + kap * x)) x = 0 := by
        unfold fAUni
        rw [hfQ, neg_zero, zero_add]
        set D := tQA * KA * KQ + kap * x with hD_def
        have hD_ne : D ≠ 0 := hden_ne
        have hu_exp : b2 * x ^ 2 + b1 * x + b0 = 0 := by rw [← hu_eq x]; exact hrx
        have hid : (pA * x * D + pQ * tQA * (tAQ * KA * KQ * x)) * (KA - x) -
            (dA + c) * x * (KA * D) = x * (b2 * x ^ 2 + b1 * x + b0) := by
          rw [hD_def, hb2_def, hb1_def, hb0_def, hal_def, hkap_def]; ring
        have hnum0 : (pA * x * D + pQ * tQA * (tAQ * KA * KQ * x)) * (KA - x) -
            (dA + c) * x * (KA * D) = 0 := by
          rw [hid, hu_exp, mul_zero]
        have hfrac : (pA * x + pQ * tQA * (tAQ * KA * KQ * x / D)) * (1 - x / KA) -
            (dA + c) * x =
            ((pA * x * D + pQ * tQA * (tAQ * KA * KQ * x)) * (KA - x) -
              (dA + c) * x * (KA * D)) / (KA * D) := by
          field_simp [hD_ne, hKA_ne]
        rw [hfrac, hnum0, zero_div]
      exact ⟨hNQ_pos, hNQ_lt, hfQ, hfA⟩
    refine ⟨NA, ⟨hNA_pos, hNA_lt, hNA_root, h_eq_props NA hNA_pos hNA_lt hNA_root⟩, ?_⟩
    -- Uniqueness of root in `(0, KA)`: quadratic with `u(0) > 0 > u(KA)` has at most 1 root in `(0, KA)`
    rintro y ⟨hy0, hyK, hry, _⟩
    by_contra hne
    have h1 : b2 * NA ^ 2 + b1 * NA + b0 = 0 := by rw [← hu_eq]; exact hNA_root
    have h2 : b2 * y ^ 2 + b1 * y + b0 = 0 := by rw [← hu_eq]; exact hry
    have hsub : (y - NA) * (b2 * (y + NA) + b1) = 0 := by linarith
    have hvieta_sum : b2 * (y + NA) + b1 = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hvieta_prod : b2 * (y * NA) = b0 := by
      have hid : b2 * (y * NA) - b0 = y * (b2 * (y + NA) + b1) - (b2 * y ^ 2 + b1 * y + b0) := by ring
      rw [hvieta_sum, h2] at hid
      linarith
    have hvieta_K : b2 * (y - KA) * (NA - KA) = uniQuad tAQ tQA KQ KA pA pQ dA c KA := by
      rw [hu_eq KA]
      have hid : b2 * (y - KA) * (NA - KA) - (b2 * KA ^ 2 + b1 * KA + b0) =
          -KA * (b2 * (y + NA) + b1) + (b2 * (y * NA) - b0) := by ring
      rw [hvieta_sum, hvieta_prod] at hid
      linarith
    have hb0_pos : 0 < b0 := by
      rw [hb0_def]
      exact mul_pos (mul_pos (mul_pos hal (sq_pos_of_pos hKA)) hKQ) htQA
    have hyNA_pos : 0 < y * NA := mul_pos hy0 hNA_pos
    have hb2_pos : 0 < b2 := by
      by_contra hle
      push Not at hle
      have : b2 * (y * NA) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hyNA_pos)
      linarith [hvieta_prod, hb0_pos]
    have hprod_pos : 0 < (y - KA) * (NA - KA) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hlhs_pos : 0 < b2 * (y - KA) * (NA - KA) := by
      rw [mul_assoc]; exact mul_pos hb2_pos hprod_pos
    linarith [huK_neg, hvieta_K, hlhs_pos]
  · intro tAQ tQA KQ KA pA pQ dA c NQ NA htAQ htQA hKQ hKA hpA hpQ hNQ hNA
    have hNQ_ne : NQ ≠ 0 := ne_of_gt hNQ
    have hNA_ne : NA ≠ 0 := ne_of_gt hNA
    have hKQ_ne : KQ ≠ 0 := ne_of_gt hKQ
    have hKA_ne : KA ≠ 0 := ne_of_gt hKA
    refine ⟨?_, ?_, ?_⟩
    · have heq : (fun x => fQUni tAQ tQA KQ KA x NA / (x * NA)) =ᶠ[nhds NQ]
          (fun x => tAQ * x⁻¹ - tAQ / KQ - tQA * (1 - NA / KA) / NA) := by
        filter_upwards [eventually_ne_nhds hNQ_ne] with x hx
        unfold fQUni; field_simp [hx, hNA_ne, hKQ_ne, hKA_ne]
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(NQ ^ 2)⁻¹) NQ := hasDerivAt_inv hNQ_ne
      have h1 : HasDerivAt (fun x : ℝ => tAQ * x⁻¹ - tAQ / KQ - tQA * (1 - NA / KA) / NA)
          (tAQ * (-(NQ ^ 2)⁻¹)) NQ :=
        ((hinv.const_mul tAQ).sub_const _).sub_const _
      have hder : tAQ * (-(NQ ^ 2)⁻¹) = -tAQ / NQ ^ 2 := by field_simp [hNQ_ne]
      rwa [hder] at h1
    · have heq : (fun y => fAUni tAQ tQA KQ KA pA pQ dA c NQ y / (NQ * y)) =ᶠ[nhds NA]
          (fun y => (pQ + 1) * tQA * y⁻¹ - (pA / (KA * NQ)) * y +
            ((pA - dA - c) / NQ - tAQ * (1 - NQ / KQ) / NQ - (pQ + 1) * tQA / KA)) := by
        filter_upwards [eventually_ne_nhds hNA_ne] with y hy
        unfold fAUni fQUni
        field_simp [hy, hNQ_ne, hKQ_ne, hKA_ne]
        ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(NA ^ 2)⁻¹) NA := hasDerivAt_inv hNA_ne
      have hid : HasDerivAt (fun y : ℝ => y) 1 NA := hasDerivAt_id NA
      have h1 := ((hinv.const_mul ((pQ + 1) * tQA)).sub (hid.const_mul (pA / (KA * NQ)))).add_const
        ((pA - dA - c) / NQ - tAQ * (1 - NQ / KQ) / NQ - (pQ + 1) * tQA / KA)
      have hder : (pQ + 1) * tQA * (-(NA ^ 2)⁻¹) - pA / (KA * NQ) * 1 =
          -pA / (KA * NQ) - (pQ + 1) * tQA / NA ^ 2 := by
        field_simp [hNA_ne, hKA_ne, hNQ_ne]; ring
      rwa [hder] at h1
    · have h1 : 0 < tAQ / NQ ^ 2 := div_pos htAQ (sq_pos_of_pos hNQ)
      have h2 : 0 < pA / (KA * NQ) := div_pos hpA (mul_pos hKA hNQ)
      have h3 : 0 < (pQ + 1) * tQA / NA ^ 2 :=
        div_pos (mul_pos (by linarith) htQA) (sq_pos_of_pos hNA)
      have hsum : -tAQ / NQ ^ 2 + (-pA / (KA * NQ) - (pQ + 1) * tQA / NA ^ 2) =
          -(tAQ / NQ ^ 2 + pA / (KA * NQ) + (pQ + 1) * tQA / NA ^ 2) := by ring
      linarith

/- PMC13789009, (1)–(2), (25), combined proliferation and discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13789009.1/PMC13789009.1.xml -/

theorem solution_two_sinks_equilibria :
    pairedField (2/3) (1/3) 0 0 = (0,0,0,0) ∧
    pairedField 0 0 (1/3) (2/3) = (0,0,0,0) ∧
    (2/3 : ℝ) ≠ 0 := by norm_num [pairedField]

theorem solution_sink_blocks (z : ℂ) (h :
    (6*z^2+31*z+12)*(9*z^2+117*z+32) = 0 ∨
    (3*z^2+62*z+48)*(9*z^2+36*z+1) = 0) : z.re < 0 := by
  by_contra! hh
  rcases h with h | h <;> rcases mul_eq_zero.mp h with he | he
  all_goals
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    norm_num [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im] at hr hi
    have hz : z.im = 0 := by
      rcases lt_trichotomy z.im 0 with hn | hn | hn
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh hn.le]
      · exact hn
      · nlinarith [mul_nonneg hh hn.le]
    rw [hz] at hr
    nlinarith [sq_nonneg z.re]

theorem solution_invasion_test (u v x y p w loss : ℝ) (hv : 0 < v) (hx : 0 < x) :
    (-v*x) * (-u*y+p*x-loss) - u*y*((1+w)*v*x) > 0 ↔ p*x+w*u*y < loss := by
  rw [show -v*x*(-u*y+p*x-loss)-u*y*((1+w)*v*x) =
    v*x*(loss-(p*x+w*u*y)) by ring]
  exact (mul_pos_iff_of_pos_left (mul_pos hv hx)).trans sub_pos

end BioProblems.Proofs.LeukemicStemCellNicheEquivalence
