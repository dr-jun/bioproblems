import BioProblems.Statements.EpidermalWoundStemClones

/-!
# Verified Proofs for Epidermal Wound-Healing Stem Cell Clonal Dynamics

Machine-checked Lean 4 proofs for Aragona, Dekoninck, Rulands, Simons & Blanpain (2017),
*Nature Communications* 8:14684 (`PMC5339881`, Supplementary Note 1 Eqs. 13–24):
1. First-moment mean basal clone size ODE & linear scaling (`solution_mean_clone_size_ode`).
2. Corrected negative-binomial `b_t`, Riccati ODE & published Eq. (20) erratum disproof
   (`solution_corrected_negbinom_and_erratum`).
3. Balanced super-Poissonian Fano factor & Lrig1 Poisson-burst slope amplification
   (`solution_variance_fano_and_lrig1_burst`).
-/

namespace BioProblems.Proofs.EpidermalWoundStemClones

open BioProblems.Statements.EpidermalWoundStemClones

theorem solution_mean_clone_size_ode : TargetMeanCloneSizeODE := by
  constructor
  · intro α lam1 lam3 t
    unfold meanBasal
    by_cases h : lam1 = lam3
    · simp only [h, ↓reduceIte, sub_self, zero_mul, add_zero, mul_zero, true_and]
      simpa using (hasDerivAt_id t).const_mul α
    · simp only [h, ↓reduceIte]
      have hne : lam1 - lam3 ≠ 0 := sub_ne_zero.mpr h
      constructor
      · simp
      · have hexp : HasDerivAt (fun s => Real.exp ((lam1 - lam3) * s))
            (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3)) t := by
          have hl : HasDerivAt (fun s : ℝ => (lam1 - lam3) * s) (lam1 - lam3) t := by
            simpa using (hasDerivAt_id t).const_mul (lam1 - lam3)
          exact (Real.hasDerivAt_exp ((lam1 - lam3) * t)).comp t hl
        have hsub : HasDerivAt (fun s => Real.exp ((lam1 - lam3) * s) - 1)
            (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3)) t :=
          hexp.sub_const 1
        have hfull := (hsub.const_mul α).div_const (lam1 - lam3)
        have hval : α * (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3)) / (lam1 - lam3) =
            α + (lam1 - lam3) * (α * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 - lam3)) := by
          field_simp [hne]
          ring
        rwa [hval] at hfull
  · intro α lam t hα ht
    unfold meanBasal
    rw [if_pos rfl]
    exact ⟨rfl, mul_nonneg (le_of_lt hα) ht⟩

private lemma bt_den_pos (lam1 lam3 t : ℝ) (h1 : 0 < lam1) (_h3 : 0 < lam3) (ht : 0 ≤ t) (hne : lam1 ≠ lam3) :
    0 < (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) / (lam1 - lam3) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : lam1 - lam3 < 0 := by linarith
    have hexp_le : Real.exp ((lam1 - lam3) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) ht)
    have hnum_neg : lam1 * Real.exp ((lam1 - lam3) * t) - lam3 < 0 := by nlinarith
    exact div_pos_of_neg_of_neg hnum_neg hneg
  · have hpos : 0 < lam1 - lam3 := by linarith
    have hexp_ge : 1 ≤ Real.exp ((lam1 - lam3) * t) :=
      Real.one_le_exp (mul_nonneg (le_of_lt hpos) ht)
    have hnum_pos : 0 < lam1 * Real.exp ((lam1 - lam3) * t) - lam3 := by nlinarith
    exact div_pos hnum_pos hpos

theorem solution_corrected_negbinom_and_erratum : TargetCorrectedNegBinomAndErratum := by
  refine ⟨?_, ?_, ?_⟩
  · intro α lam1 lam3 t hα h1 h3 ht
    unfold btCorrected meanBasal
    by_cases h : lam1 = lam3
    · simp only [h, ↓reduceIte]
      have hden_pos : 0 < 1 + lam3 * t := by nlinarith
      have hden_ne : 1 + lam3 * t ≠ 0 := ne_of_gt hden_pos
      refine ⟨div_nonneg (by nlinarith) (le_of_lt hden_pos), (div_lt_one hden_pos).mpr (by linarith), ?_, ?_⟩
      · have hnum : HasDerivAt (fun s : ℝ => lam3 * s) lam3 t := by
          simpa using (hasDerivAt_id t).const_mul lam3
        have hden : HasDerivAt (fun s : ℝ => 1 + lam3 * s) lam3 t :=
          hnum.const_add 1
        have hq := hnum.div hden hden_ne
        have hval : (lam3 * (1 + lam3 * t) - lam3 * t * lam3) / (1 + lam3 * t) ^ 2 =
            (1 - lam3 * t / (1 + lam3 * t)) * (lam3 - lam3 * (lam3 * t / (1 + lam3 * t))) := by
          field_simp [hden_ne]
          ring
        rwa [hval] at hq
      · have h3_ne : lam3 ≠ 0 := ne_of_gt h3
        field_simp [h3_ne, hden_ne]
        ring
    · simp only [h, ↓reduceIte]
      have hdiff_ne : lam1 - lam3 ≠ 0 := sub_ne_zero.mpr h
      have hquot_pos := bt_den_pos lam1 lam3 t h1 h3 ht h
      have hden_ne : lam1 * Real.exp ((lam1 - lam3) * t) - lam3 ≠ 0 := by
        intro hz
        rw [hz, zero_div] at hquot_pos
        linarith
      have hbt_bounds : 0 ≤ lam1 * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) ∧
          lam1 * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) < 1 := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have hneg : lam1 - lam3 < 0 := by linarith
          have hexp_le : Real.exp ((lam1 - lam3) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) ht)
          have hden_neg : lam1 * Real.exp ((lam1 - lam3) * t) - lam3 < 0 := by nlinarith
          have hnum_nonpos : lam1 * (Real.exp ((lam1 - lam3) * t) - 1) ≤ 0 := by nlinarith
          constructor
          · exact div_nonneg_of_nonpos hnum_nonpos (le_of_lt hden_neg)
          · rw [div_lt_one_of_neg hden_neg]
            linarith
        · have hpos : 0 < lam1 - lam3 := by linarith
          have hexp_ge : 1 ≤ Real.exp ((lam1 - lam3) * t) :=
            Real.one_le_exp (mul_nonneg (le_of_lt hpos) ht)
          have hden_pos : 0 < lam1 * Real.exp ((lam1 - lam3) * t) - lam3 := by nlinarith
          have hnum_nonneg : 0 ≤ lam1 * (Real.exp ((lam1 - lam3) * t) - 1) := by nlinarith
          constructor
          · exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
          · rw [div_lt_one hden_pos]
            linarith
      refine ⟨hbt_bounds.1, hbt_bounds.2, ?_, ?_⟩
      · have hexp : HasDerivAt (fun s => Real.exp ((lam1 - lam3) * s))
            (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3)) t := by
          have hl : HasDerivAt (fun s : ℝ => (lam1 - lam3) * s) (lam1 - lam3) t := by
            simpa using (hasDerivAt_id t).const_mul (lam1 - lam3)
          exact (Real.hasDerivAt_exp ((lam1 - lam3) * t)).comp t hl
        have hnum : HasDerivAt (fun s => lam1 * (Real.exp ((lam1 - lam3) * s) - 1))
            (lam1 * (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3))) t :=
          (hexp.sub_const 1).const_mul lam1
        have hden : HasDerivAt (fun s => lam1 * Real.exp ((lam1 - lam3) * s) - lam3)
            (lam1 * (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3))) t :=
          (hexp.const_mul lam1).sub_const lam3
        have hq := hnum.div hden hden_ne
        have hval :
            (lam1 * (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3)) * (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) -
              lam1 * (Real.exp ((lam1 - lam3) * t) - 1) * (lam1 * (Real.exp ((lam1 - lam3) * t) * (lam1 - lam3)))) /
            (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) ^ 2 =
            (1 - lam1 * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3)) *
              (lam1 - lam3 * (lam1 * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3))) := by
          field_simp [hden_ne]
          ring
        rwa [hval] at hq
      · have h1_ne : lam1 ≠ 0 := ne_of_gt h1
        have h1m_ne : 1 - lam1 * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) ≠ 0 :=
          ne_of_gt (sub_pos.mpr hbt_bounds.2)
        have h1m_eq : 1 - lam1 * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) =
            (lam1 - lam3) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3) := by
          field_simp [hden_ne]
          ring
        rw [h1m_eq]
        field_simp [h1_ne, hdiff_ne, hden_ne]
  · unfold btPrinted
    have hexp_gt1 : 1 < Real.exp ((14 / 10 - 13 / 10) * 1) := by
      have hpos : (0 : ℝ) < (14 / 10 - 13 / 10) * 1 := by norm_num
      exact Real.one_lt_exp_iff.mpr hpos
    have hexp_lt : Real.exp ((14 / 10 - 13 / 10) * 1) < 13 / 10 := by
      have harg : (14 / 10 - 13 / 10 : ℝ) * 1 = 1 / 10 := by norm_num
      rw [harg]
      -- exp(1/10) ≤ (1 - 1/10)⁻¹ = 10/9 < 13/10 (via exp(-x) ≥ 1 - x)
      have hneg : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
        have := Real.add_one_le_exp (-(1 / 10 : ℝ))
        linarith
      have hinv : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 10 : ℝ)]
    exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  · intro α hα heq
    unfold btPrinted meanBasal at heq
    have h2ne : (2 : ℝ) ≠ 1 / 2 := by norm_num
    simp only [h2ne, ↓reduceIte] at heq
    have harg : ((2 : ℝ) - 1 / 2) * 1 = 3 / 2 := by norm_num
    rw [harg] at heq
    have hexp_gt1 : 1 < Real.exp (3 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hden_pos : 0 < Real.exp (3 / 2) - 1 / 2 := by linarith
    have hden_ne : Real.exp (3 / 2) - 1 / 2 ≠ 0 := ne_of_gt hden_pos
    have h2ne' : 2 * Real.exp (3 / 2) - 1 ≠ 0 := by linarith
    have h1m : 1 - (Real.exp (3 / 2) - 1) / (Real.exp (3 / 2) - 1 / 2) =
        (1 / 2) / (Real.exp (3 / 2) - 1 / 2) := by
      field_simp [hden_ne, h2ne']
      ring
    rw [h1m] at heq
    have hsimp : α * ((Real.exp (3 / 2) - 1) / (Real.exp (3 / 2) - 1 / 2) /
        ((1 / 2) / (Real.exp (3 / 2) - 1 / 2))) = 2 * α * (Real.exp (3 / 2) - 1) := by
      field_simp [hden_ne, h2ne']
    rw [hsimp] at heq
    have hrhs : α * (Real.exp (3 / 2) - 1) / (2 - 1 / 2) =
        (2 / 3) * α * (Real.exp (3 / 2) - 1) := by ring
    rw [hrhs] at heq
    have hpos_prod : 0 < α * (Real.exp (3 / 2) - 1) := mul_pos hα (by linarith)
    linarith

theorem solution_variance_fano_and_lrig1_burst : TargetVarianceFanoAndLrig1Burst := by
  constructor
  · intro α lam t hα hlam ht
    have hderiv : HasDerivAt (fun s : ℝ => varBalanced α lam s) (α + 2 * α * lam * t) t := by
      have hrew : (fun s : ℝ => varBalanced α lam s) = (fun s : ℝ => α * s + α * lam * s ^ 2) := by
        funext s; unfold varBalanced; ring
      rw [hrew]
      have h1 : HasDerivAt (fun s : ℝ => α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have h2 : HasDerivAt (fun s : ℝ => α * lam * s ^ 2) (α * lam * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (α * lam)
      have hall := h1.add h2
      have hval : α + α * lam * (2 * t) = α + 2 * α * lam * t := by ring
      rwa [hval] at hall
    have hfano : varBalanced α lam t / meanBasal α lam lam t = 1 + lam * t := by
      unfold varBalanced meanBasal
      simp only [↓reduceIte]
      have hne : α * t ≠ 0 := ne_of_gt (mul_pos hα ht)
      field_simp [hne]
    refine ⟨hderiv, hfano, ?_⟩
    rw [hfano]
    nlinarith
  · intro μ hμ
    unfold burstMultiplier
    have hexp_lt1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
    have hden_pos : 0 < 1 - Real.exp (-μ) := by linarith
    have hden_lt1 : 1 - Real.exp (-μ) < 1 := by linarith
    have h1 : 1 - Real.exp (-μ) < μ := by
      -- Since e^(-μ) > 1 - μ for μ > 0 (Wait: 1 + (-μ) < e^(-μ) for μ ≠ 0!)
      have hstrict : -μ + 1 < Real.exp (-μ) :=
        Real.add_one_lt_exp (ne_of_lt (by linarith : -μ < 0))
      linarith
    constructor
    · exact (one_lt_div hden_pos).mpr h1
    · exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)

end BioProblems.Proofs.EpidermalWoundStemClones
