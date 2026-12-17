import BioProblems.Statements.PIGNet2MorsePotentialKLAudit

/-!
# Verified Proofs: PIGNet2 Morse Potential, Enrichment Bounds & KL-Divergence Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.PIGNet2MorsePotentialKLAudit` for Moon et al. (2023/2024),
`arXiv:2307.01066`.
-/

namespace BioProblems.Proofs.PIGNet2MorsePotentialKLAudit

open BioProblems.Statements.PIGNet2MorsePotentialKLAudit

private lemma morse_hasDerivAt (w a r d : ℝ) :
    HasDerivAt (morse w a r) (morseDeriv w a r d) d := by
  unfold morse morseDeriv
  have hlin : HasDerivAt (fun x : ℝ => -a * (x - r)) (-a * 1) d :=
    ((hasDerivAt_id d).sub_const r).const_mul (-a)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-a * (x - r)))
      (Real.exp (-a * (d - r)) * (-a * 1)) d :=
    hlin.exp
  have h1m : HasDerivAt (fun x : ℝ => 1 - Real.exp (-a * (x - r)))
      (0 - Real.exp (-a * (d - r)) * (-a * 1)) d :=
    (hasDerivAt_const d (1 : ℝ)).sub hexp
  have hsq : HasDerivAt (fun x : ℝ => (1 - Real.exp (-a * (x - r))) ^ 2)
      ((0 - Real.exp (-a * (d - r)) * (-a * 1)) * (1 - Real.exp (-a * (d - r))) +
        (1 - Real.exp (-a * (d - r))) * (0 - Real.exp (-a * (d - r)) * (-a * 1))) d :=
    (h1m.mul h1m).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq _)
  have hsub := hsq.sub_const 1
  have hder : w * ((0 - Real.exp (-a * (d - r)) * (-a * 1)) * (1 - Real.exp (-a * (d - r))) +
      (1 - Real.exp (-a * (d - r))) * (0 - Real.exp (-a * (d - r)) * (-a * 1))) =
      2 * w * a * Real.exp (-a * (d - r)) * (1 - Real.exp (-a * (d - r))) := by ring
  simpa only [hder] using hsub.const_mul w

private lemma morseDeriv_hasDerivAt (w a r d : ℝ) :
    HasDerivAt (morseDeriv w a r) (morseSecondDeriv w a r d) d := by
  unfold morseDeriv morseSecondDeriv
  have hlin : HasDerivAt (fun x : ℝ => -a * (x - r)) (-a * 1) d :=
    ((hasDerivAt_id d).sub_const r).const_mul (-a)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-a * (x - r)))
      (Real.exp (-a * (d - r)) * (-a * 1)) d :=
    hlin.exp
  have h1m : HasDerivAt (fun x : ℝ => 1 - Real.exp (-a * (x - r)))
      (0 - Real.exp (-a * (d - r)) * (-a * 1)) d :=
    (hasDerivAt_const d (1 : ℝ)).sub hexp
  have hprod : HasDerivAt
      (fun x : ℝ => (2 * w * a * Real.exp (-a * (x - r))) * (1 - Real.exp (-a * (x - r))))
      ((2 * w * a * (Real.exp (-a * (d - r)) * (-a * 1))) * (1 - Real.exp (-a * (d - r))) +
        (2 * w * a * Real.exp (-a * (d - r))) * (0 - Real.exp (-a * (d - r)) * (-a * 1))) d :=
    (hexp.const_mul (2 * w * a)).mul h1m
  convert hprod using 1
  ring

private lemma morse_eq_zero_iff (w a r d : ℝ) (hw : 0 < w) (ha : 0 < a) :
    morse w a r d = 0 ↔ d = r - Real.log 2 / a := by
  unfold morse
  rw [mul_eq_zero]
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hexp_pos : 0 < Real.exp (-a * (d - r)) := Real.exp_pos _
  constructor
  · intro h
    have hsq : (1 - Real.exp (-a * (d - r))) ^ 2 = 1 := by linarith [h.resolve_left hw_ne]
    have hfac : Real.exp (-a * (d - r)) * (Real.exp (-a * (d - r)) - 2) = 0 := by nlinarith
    have h2 : Real.exp (-a * (d - r)) = 2 := by
      have := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hexp_pos)
      linarith
    have hlog : -a * (d - r) = Real.log 2 := by
      rw [← Real.exp_eq_exp, h2, Real.exp_log (by norm_num)]
    field_simp [ha_ne]
    linarith
  · intro hd
    right
    have harg : -a * (d - r) = Real.log 2 := by
      rw [hd]; field_simp [ha_ne]; ring
    rw [harg, Real.exp_log (by norm_num)]
    norm_num

private lemma morse_pos_iff (w a r d : ℝ) (hw : 0 < w) (ha : 0 < a) :
    0 < morse w a r d ↔ d < r - Real.log 2 / a := by
  unfold morse
  rw [mul_pos_iff_of_pos_left hw]
  have hexp_pos : 0 < Real.exp (-a * (d - r)) := Real.exp_pos _
  have hfac : (1 - Real.exp (-a * (d - r))) ^ 2 - 1 =
      Real.exp (-a * (d - r)) * (Real.exp (-a * (d - r)) - 2) := by ring
  have hgt2 : 2 < Real.exp (-a * (d - r)) ↔ Real.log 2 < -a * (d - r) := by
    constructor
    · intro h
      have h' : Real.exp (Real.log 2) < Real.exp (-a * (d - r)) := by
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mp h'
    · intro h
      have h' := Real.exp_lt_exp.mpr h
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h'
  rw [hfac, mul_pos_iff_of_pos_left hexp_pos, sub_pos, hgt2]
  constructor
  · intro h
    have h1 : Real.log 2 / a < r - d := (div_lt_iff₀ ha).mpr (by linarith)
    linarith
  · intro h
    have h1 : Real.log 2 / a < r - d := by linarith
    have h2 : Real.log 2 < (r - d) * a := (div_lt_iff₀ ha).mp h1
    linarith

private lemma morse_neg_iff (w a r d : ℝ) (hw : 0 < w) (ha : 0 < a) :
    morse w a r d < 0 ↔ r - Real.log 2 / a < d := by
  unfold morse
  have hmul : w * ((1 - Real.exp (-a * (d - r))) ^ 2 - 1) < 0 ↔
      (1 - Real.exp (-a * (d - r))) ^ 2 - 1 < 0 := by
    constructor
    · intro h; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hw h
  rw [hmul]
  have hexp_pos : 0 < Real.exp (-a * (d - r)) := Real.exp_pos _
  have hfac : (1 - Real.exp (-a * (d - r))) ^ 2 - 1 =
      Real.exp (-a * (d - r)) * (Real.exp (-a * (d - r)) - 2) := by ring
  rw [hfac]
  have hmul2 : Real.exp (-a * (d - r)) * (Real.exp (-a * (d - r)) - 2) < 0 ↔
      Real.exp (-a * (d - r)) < 2 := by
    constructor
    · intro h; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hexp_pos (by linarith)
  have hlt2 : Real.exp (-a * (d - r)) < 2 ↔ -a * (d - r) < Real.log 2 := by
    constructor
    · intro h
      have h' : Real.exp (-a * (d - r)) < Real.exp (Real.log 2) := by
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mp h'
    · intro h
      have h' := Real.exp_lt_exp.mpr h
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h'
  rw [hmul2, hlt2]
  constructor
  · intro h
    have h1 : r - d < Real.log 2 / a := (lt_div_iff₀ ha).mpr (by linarith)
    linarith
  · intro h
    have h1 : r - d < Real.log 2 / a := by linarith
    have h2 : (r - d) * a < Real.log 2 := (lt_div_iff₀ ha).mp h1
    linarith

theorem solution_piecewise_morse_potential_analysis :
    TargetPiecewiseMorsePotentialAnalysis := by
  intro w a_plus a_minus r hw hap ham
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd0_lt : r - Real.log 2 / a_minus < r := by
    have : 0 < Real.log 2 / a_minus := div_pos hlog2_pos ham
    linarith
  have hdInfl_gt : r < r + Real.log 2 / a_plus := by
    have : 0 < Real.log 2 / a_plus := div_pos hlog2_pos hap
    linarith
  refine ⟨?_, ?_, ⟨hd0_lt, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨hdInfl_gt, ?_, ?_, ?_, ?_⟩⟩
  · unfold morsePW morse
    simp
  · intro d hd
    unfold morsePW morse
    split_ifs with hgt
    · have harg : -a_plus * (d - r) ≠ 0 := mul_ne_zero (by linarith) (sub_ne_zero.mpr hd)
      have hne1 : Real.exp (-a_plus * (d - r)) ≠ 1 := by
        intro h1; exact harg (Real.exp_injective (by simpa [Real.exp_zero] using h1))
      have hsq : 0 < (1 - Real.exp (-a_plus * (d - r))) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1.symm)
      nlinarith
    · have harg : -a_minus * (d - r) ≠ 0 := mul_ne_zero (by linarith) (sub_ne_zero.mpr hd)
      have hne1 : Real.exp (-a_minus * (d - r)) ≠ 1 := by
        intro h1; exact harg (Real.exp_injective (by simpa [Real.exp_zero] using h1))
      have hsq : 0 < (1 - Real.exp (-a_minus * (d - r))) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1.symm)
      nlinarith
  · intro d
    unfold morsePW
    split_ifs with hgt
    · constructor
      · intro h0
        have := (morse_eq_zero_iff w a_plus r d hw hap).mp h0
        have : 0 < Real.log 2 / a_plus := div_pos hlog2_pos hap
        linarith
      · intro hd; linarith
    · exact morse_eq_zero_iff w a_minus r d hw ham
  · intro d
    unfold morsePW
    split_ifs with hgt
    · constructor
      · intro hpos
        have := (morse_pos_iff w a_plus r d hw hap).mp hpos
        have : 0 < Real.log 2 / a_plus := div_pos hlog2_pos hap
        linarith
      · intro hd; linarith
    · exact morse_pos_iff w a_minus r d hw ham
  · intro d
    unfold morsePW
    split_ifs with hgt
    · constructor
      · intro _; linarith
      · intro _
        rw [morse_neg_iff w a_plus r d hw hap]
        have : 0 < Real.log 2 / a_plus := div_pos hlog2_pos hap
        linarith
    · exact morse_neg_iff w a_minus r d hw ham
  · intro d
    exact ⟨morse_hasDerivAt w a_plus r d, morseDeriv_hasDerivAt w a_plus r d,
      morse_hasDerivAt w a_minus r d, morseDeriv_hasDerivAt w a_minus r d⟩
  · -- Global `C¹` derivative `HasDerivAt (morsePW ...) 0 r` via matching left & right derivatives
    have hR : HasDerivWithinAt (morsePW w a_plus a_minus r) 0 (Set.Ici r) r := by
      have hm : HasDerivWithinAt (morse w a_plus r) 0 (Set.Ici r) r := by
        have h := (morse_hasDerivAt w a_plus r r).hasDerivWithinAt (s := Set.Ici r)
        have hz : morseDeriv w a_plus r r = 0 := by unfold morseDeriv; simp
        rwa [hz] at h
      refine hm.congr (fun d hd => ?_) (by unfold morsePW morse; simp)
      unfold morsePW
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hd) with rfl | hgt
      · unfold morse; simp
      · rw [if_pos hgt]
    have hL : HasDerivWithinAt (morsePW w a_plus a_minus r) 0 (Set.Iic r) r := by
      have hm : HasDerivWithinAt (morse w a_minus r) 0 (Set.Iic r) r := by
        have h := (morse_hasDerivAt w a_minus r r).hasDerivWithinAt (s := Set.Iic r)
        have hz : morseDeriv w a_minus r r = 0 := by unfold morseDeriv; simp
        rwa [hz] at h
      refine hm.congr (fun d hd => ?_) (by unfold morsePW; simp)
      unfold morsePW
      rw [if_neg (not_lt.mpr (Set.mem_Iic.mp hd))]
    have hboth : HasDerivWithinAt (morsePW w a_plus a_minus r) 0 (Set.Iic r ∪ Set.Ici r) r :=
      hL.union hR
    have huniv : Set.Iic r ∪ Set.Ici r = Set.univ := Set.Iic_union_Ici
    rw [huniv, hasDerivWithinAt_univ] at hboth
    exact hboth
  · unfold morseSecondDeriv; simp only [sub_self, mul_zero, Real.exp_zero]; ring
  · unfold morseSecondDeriv; simp only [sub_self, mul_zero, Real.exp_zero]
    constructor
    · intro h
      have hsq : a_plus ^ 2 = a_minus ^ 2 := by nlinarith
      nlinarith
    · intro h; rw [h]
  · unfold morse
    have hap_ne : a_plus ≠ 0 := ne_of_gt hap
    have harg : -a_plus * (r + Real.log 2 / a_plus - r) = -Real.log 2 := by
      field_simp [hap_ne]; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  · intro d
    unfold morseSecondDeriv
    have hap_ne : a_plus ≠ 0 := ne_of_gt hap
    have hpref : 0 < 2 * w * a_plus ^ 2 * Real.exp (-a_plus * (d - r)) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hw) (sq_pos_of_pos hap)) (Real.exp_pos _)
    rw [mul_eq_zero]
    constructor
    · intro h
      have h2 : Real.exp (-a_plus * (d - r)) = (2 : ℝ)⁻¹ := by
        have := h.resolve_left (ne_of_gt hpref); linarith
      have hlog : -a_plus * (d - r) = -Real.log 2 := by
        rw [← Real.exp_eq_exp, h2, Real.exp_neg, Real.exp_log (by norm_num)]
      field_simp [hap_ne]
      linarith
    · intro hd
      right
      have harg : -a_plus * (d - r) = -Real.log 2 := by
        rw [hd]; field_simp [hap_ne]; ring
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
  · unfold morseDeriv
    have hap_ne : a_plus ≠ 0 := ne_of_gt hap
    have harg : -a_plus * (r + Real.log 2 / a_plus - r) = -Real.log 2 := by
      field_simp [hap_ne]; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  · intro d _hd
    unfold morseDeriv
    set e := Real.exp (-a_plus * (d - r))
    have hquad : e * (1 - e) ≤ 1 / 4 := by nlinarith [sq_nonneg (e - 1 / 2)]
    have hwa : 0 < 2 * w * a_plus := mul_pos (mul_pos (by norm_num) hw) hap
    nlinarith

theorem solution_enrichment_factor_bounds :
    TargetEnrichmentFactorBounds := by
  refine ⟨?_, ?_⟩
  · intro ntbAlpha ntbTotal N alpha ha0 ha1 htot htotN hna0 hnatot hnaN
    have hden_pos : 0 < ntbTotal * alpha := mul_pos htot ha0
    unfold enrichmentFactor
    refine ⟨div_nonneg hna0 (le_of_lt hden_pos), le_min ?_ ?_⟩
    · rw [div_le_div_iff₀ hden_pos ha0]
      nlinarith
    · rw [div_le_div_iff₀ hden_pos htot]
      nlinarith
  · intro ntbAlpha ntbTotal htot hna0 hnatot hnaN
    unfold enrichmentFactor
    have hden_pos : 0 < ntbTotal * (1 / 100 : ℝ) := mul_pos htot (by norm_num)
    constructor
    · rw [div_le_iff₀ hden_pos]
      linarith
    · norm_num

private lemma kl_term_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have hratio : 0 < q / p := div_pos hq hp
  have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos hratio
  have hinv : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    ring
  rw [hinv]
  have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
  have hpq : p * (q / p - 1) = q - p := by field_simp [ne_of_gt hp]
  linarith

private lemma kl_term_strict (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < p * Real.log (p / q) := by
  have hratio : 0 < q / p := div_pos hq hp
  have hrne1 : q / p ≠ 1 := by
    intro h1
    apply hne
    have := (div_eq_one_iff_eq (ne_of_gt hp)).mp h1
    exact this.symm
  have hlog : Real.log (q / p) < q / p - 1 := Real.log_lt_sub_one_of_pos hratio hrne1
  have hinv : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    ring
  rw [hinv]
  have hmul : p * Real.log (q / p) < p * (q / p - 1) := mul_lt_mul_of_pos_left hlog hp
  have hpq : p * (q / p - 1) = q - p := by field_simp [ne_of_gt hp]
  linarith

theorem solution_published_kl_divergence_sign_audit :
    TargetPublishedKLDivergenceSignAudit := by
  refine ⟨?_, ?_⟩
  · intro s P Q hpos hsumP hsumQ
    have hneg : klPrinted s P Q = -klTrue s P Q := by
      unfold klPrinted klTrue
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases hpos i hi with ⟨hp, hq⟩
      rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp), Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
      ring
    have hnonneg : 0 ≤ klTrue s P Q := by
      unfold klTrue
      have hsum_le : ∑ i ∈ s, (P i - Q i) ≤ ∑ i ∈ s, P i * Real.log (P i / Q i) :=
        Finset.sum_le_sum fun i hi =>
          kl_term_nonneg (P i) (Q i) (hpos i hi).1 (hpos i hi).2
      have hzero : ∑ i ∈ s, (P i - Q i) = 0 := by
        rw [Finset.sum_sub_distrib, hsumP, hsumQ, sub_self]
      linarith
    have hzero_iff : klTrue s P Q = 0 ↔ ∀ i ∈ s, P i = Q i := by
      constructor
      · intro h0 i hi
        by_contra hne
        have hlt : ∑ j ∈ s, (P j - Q j) < ∑ j ∈ s, P j * Real.log (P j / Q j) :=
          Finset.sum_lt_sum
            (fun j hj => kl_term_nonneg (P j) (Q j) (hpos j hj).1 (hpos j hj).2)
            ⟨i, hi, kl_term_strict (P i) (Q i) (hpos i hi).1 (hpos i hi).2 hne⟩
        have hsum0 : ∑ j ∈ s, (P j - Q j) = 0 := by
          rw [Finset.sum_sub_distrib, hsumP, hsumQ, sub_self]
        unfold klTrue at h0
        linarith
      · intro heq
        unfold klTrue
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [heq i hi, div_self (ne_of_gt (hpos i hi).2), Real.log_one, mul_zero]
    refine ⟨hneg, hnonneg, by linarith, hzero_iff, ?_⟩
    rw [hneg]
    constructor
    · intro hlt
      by_contra hall
      push Not at hall
      have h0 := hzero_iff.mpr hall
      linarith
    · rintro ⟨i, hi, hne⟩
      have hne0 : klTrue s P Q ≠ 0 := by
        intro h0; exact hne (hzero_iff.mp h0 i hi)
      have hpos_kl : 0 < klTrue s P Q := lt_of_le_of_ne hnonneg (Ne.symm hne0)
      linarith
  · dsimp only
    have hval : klPrinted ({0, 1} : Finset ℕ)
        (fun i => if i = 0 then (3 / 4 : ℝ) else 1 / 4)
        (fun i => if i = 0 then (1 / 4 : ℝ) else 3 / 4) = -(1 / 2) * Real.log 3 := by
      unfold klPrinted
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      simp only [↓reduceIte, one_ne_zero]
      have h1 : (1 / 4 : ℝ) / (3 / 4) = (3 : ℝ)⁻¹ := by norm_num
      have h2 : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
      rw [h1, h2, Real.log_inv]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith

end BioProblems.Proofs.PIGNet2MorsePotentialKLAudit
