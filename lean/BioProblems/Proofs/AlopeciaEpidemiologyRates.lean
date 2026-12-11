import BioProblems.Statements.AlopeciaEpidemiologyRates

/-!
# Verified Proofs for Nationwide US Alopecia Areata, Totalis, and Universalis Cohort Epidemiology

Machine-checked Lean 4 proofs for Mostaghimi et al. (2023), *JAMA Dermatology* 159(4):411–418
(`PMC9979012`, DOI `10.1001/jamadermatol.2023.0002`):
1. Steady-state prevalence–incidence–duration identity, rare-disease bound, duration inversion,
   and `HasDerivAt` sensitivities (`solution_steady_state_prevalence_incidence_duration`).
2. Cohort AA vs AT/AU and demographic/regional subgroup ordering, plus exact Table partition
   audit and 2018 Male count erratum counterexample + correction
   (`solution_cohort_ordering_and_table_erratum`).
3. Person-year subtype rate additivity, ACS-weighted & crude stratum pooling convex-hull bounds,
   and 2-year lookback prevalence / 1-year washout incidence identities
   (`solution_person_year_rate_additivity_and_pooling_bounds`).
-/

namespace BioProblems.Proofs.AlopeciaEpidemiologyRates

open BioProblems.Statements.AlopeciaEpidemiologyRates

theorem solution_steady_state_prevalence_incidence_duration :
    TargetSteadyStatePrevalenceIncidenceDuration := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I D hI hD
    have hID : 0 ≤ I * D := mul_nonneg hI hD
    have hden : 0 < 1 + I * D := by linarith
    have hden_ne : 1 + I * D ≠ 0 := ne_of_gt hden
    have h1m : 1 - steadyPrevalence I D = 1 / (1 + I * D) := by
      unfold steadyPrevalence
      field_simp [hden_ne]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg hID (le_of_lt hden)
    · exact (div_lt_one hden).mpr (by linarith)
    · exact div_le_self hID (by linarith)
    · rw [h1m]
      unfold steadyPrevalence
      field_simp [hden_ne]
    · unfold steadyPrevalence
      field_simp [hden_ne]
      ring
  · intro I D hI hD
    have hID_ne : I * D ≠ 0 := ne_of_gt (mul_pos hI hD)
    have hden_ne : 1 + I * D ≠ 0 := ne_of_gt (by nlinarith)
    unfold steadyPrevalence
    field_simp [hID_ne, hden_ne]
    ring
  · intro P I hP0 hP1 hI
    have h1P : 0 < 1 - P := by linarith
    have hI_ne : I ≠ 0 := ne_of_gt hI
    have h1P_ne : 1 - P ≠ 0 := ne_of_gt h1P
    constructor
    · unfold steadyPrevalence impliedDuration
      field_simp [hI_ne, h1P_ne]
      ring
    · have hsub : impliedDuration P I - P / I = P ^ 2 / (I * (1 - P)) := by
        unfold impliedDuration
        field_simp [hI_ne, h1P_ne]
        ring
      have hnn : 0 ≤ P ^ 2 / (I * (1 - P)) :=
        div_nonneg (sq_nonneg P) (le_of_lt (mul_pos hI h1P))
      linarith
  · intro I D hI hD
    have hden : 0 < 1 + I * D := by nlinarith
    have hden_ne : 1 + I * D ≠ 0 := ne_of_gt hden
    have hI_ne : I ≠ 0 := ne_of_gt hI
    have h1m : 1 - steadyPrevalence I D = 1 / (1 + I * D) := by
      unfold steadyPrevalence
      field_simp [hden_ne]
      ring
    unfold impliedDuration
    rw [h1m]
    unfold steadyPrevalence
    field_simp [hI_ne, hden_ne]
  · intro I D hI hD
    have hden_ne : 1 + I * D ≠ 0 := ne_of_gt (by nlinarith)
    constructor
    · change HasDerivAt (fun x : ℝ => (x * D) / (1 + x * D)) (D / (1 + I * D) ^ 2) I
      have hnum : HasDerivAt (fun x : ℝ => x * D) D I := by
        simpa using (hasDerivAt_id I).mul_const D
      have hdenD : HasDerivAt (fun x : ℝ => 1 + x * D) D I := hnum.const_add 1
      have hq := hnum.div hdenD hden_ne
      have heq : (D * (1 + I * D) - I * D * D) / (1 + I * D) ^ 2 = D / (1 + I * D) ^ 2 := by ring
      rw [← heq]
      exact hq
    · change HasDerivAt (fun d : ℝ => (I * d) / (1 + I * d)) (I / (1 + I * D) ^ 2) D
      have hnum : HasDerivAt (fun d : ℝ => I * d) I D := by
        simpa using (hasDerivAt_id D).const_mul I
      have hdenD : HasDerivAt (fun d : ℝ => 1 + I * d) I D := hnum.const_add 1
      have hq := hnum.div hdenD hden_ne
      have heq : (I * (1 + I * D) - I * D * I) / (1 + I * D) ^ 2 = I / (1 + I * D) ^ 2 := by ring
      rw [← heq]
      exact hq
  · intro I1 I2 D hI1 hlt hD
    have h1 : 0 < 1 + I1 * D := by nlinarith
    have h2 : 0 < 1 + I2 * D := by nlinarith
    have hsub :
        steadyPrevalence I2 D - steadyPrevalence I1 D =
          (I2 - I1) * D / ((1 + I1 * D) * (1 + I2 * D)) := by
      unfold steadyPrevalence
      field_simp [ne_of_gt h1, ne_of_gt h2]
      ring
    have hpos : 0 < (I2 - I1) * D / ((1 + I1 * D) * (1 + I2 * D)) :=
      div_pos (mul_pos (by linarith) hD) (mul_pos h1 h2)
    linarith
  · intro I D1 D2 hI hD1 hlt
    have h1 : 0 < 1 + I * D1 := by nlinarith
    have h2 : 0 < 1 + I * D2 := by nlinarith
    have hsub :
        steadyPrevalence I D2 - steadyPrevalence I D1 =
          I * (D2 - D1) / ((1 + I * D1) * (1 + I * D2)) := by
      unfold steadyPrevalence
      field_simp [ne_of_gt h1, ne_of_gt h2]
      ring
    have hpos : 0 < I * (D2 - D1) / ((1 + I * D1) * (1 + I * D2)) :=
      div_pos (mul_pos hI (by linarith)) (mul_pos h1 h2)
    linarith
  · dsimp only
    unfold impliedDuration steadyPrevalence
    norm_num

private lemma ratio_ge_of_bounds {a b a0 b1 r : ℝ}
    (ha0 : a0 ≤ a) (hb_pos : 0 < b) (hb1 : b ≤ b1) (hr0 : 0 ≤ r) (hr : r * b1 ≤ a0) :
    r ≤ a / b := by
  rw [le_div_iff₀ hb_pos]
  nlinarith

private lemma ratio_gt_of_bounds {a b a0 b1 r : ℝ}
    (ha0 : a0 ≤ a) (hb_pos : 0 < b) (hb1 : b ≤ b1) (hr0 : 0 ≤ r) (hr : r * b1 < a0) :
    r < a / b := by
  rw [lt_div_iff₀ hb_pos]
  nlinarith

theorem solution_cohort_ordering_and_table_erratum :
    TargetCohortOrderingAndTableErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · intro pF pM hpF_lo _ hpM_lo hpM_hi
    refine ⟨by linarith, ratio_ge_of_bounds hpF_lo (by linarith) hpM_hi (by norm_num) (by norm_num)⟩
  · intro pA pC hpA_lo _ hpC_lo hpC_hi
    refine ⟨by linarith, ratio_ge_of_bounds hpA_lo (by linarith) hpC_hi (by norm_num) (by norm_num)⟩
  · intro pNE pO hpNE_lo _ hpO_lo hpO_hi
    refine ⟨by linarith, ratio_ge_of_bounds hpNE_lo (by linarith) hpO_hi (by norm_num) (by norm_num)⟩
  · intro p12 p05 hp12_lo _ hp05_lo hp05_hi
    refine ⟨by linarith, ratio_gt_of_bounds hp12_lo (by linarith) hp05_hi (by norm_num) (by norm_num)⟩
  · intro p18 p65 hp18_lo _ hp65_lo hp65_hi
    refine ⟨by linarith, ratio_gt_of_bounds hp18_lo (by linarith) hp65_hi (by norm_num) (by norm_num)⟩
  · intro iF iM hiF_lo _ hiM_lo hiM_hi
    refine ⟨by linarith, ratio_gt_of_bounds hiF_lo (by linarith) hiM_hi (by norm_num) (by norm_num)⟩
  · intro iA iC hiA_lo _ hiC_lo hiC_hi
    refine ⟨by linarith, ratio_gt_of_bounds hiA_lo (by linarith) hiC_hi (by norm_num) (by norm_num)⟩
  · intro iNE iO hiNE_lo _ hiO_lo hiO_hi
    refine ⟨by linarith, ratio_gt_of_bounds hiNE_lo (by linarith) hiO_hi (by norm_num) (by norm_num)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold isPartitionConsistent cohort2016; decide
    · unfold isPartitionConsistent cohort2017; decide
    · unfold isPartitionConsistent cohort2019; decide
    · unfold isPartitionConsistent cohort2018Published; decide
    · unfold cohort2018Published; decide
    · unfold cohort2018Published; norm_num
    · unfold isPartitionConsistent cohort2018Corrected cohort2018Published; decide
    · intro m
      unfold cohort2018Published cohort2018Corrected
      dsimp only
      omega
    · unfold cohort2018Corrected cohort2018Published; norm_num
    · unfold cohort2016; norm_num
    · unfold cohort2016; norm_num
    · unfold cohort2017; norm_num
    · unfold cohort2017; norm_num
    · unfold cohort2018Corrected cohort2018Published; norm_num
    · unfold cohort2018Corrected cohort2018Published; norm_num
    · unfold cohort2019; norm_num
    · unfold cohort2019; norm_num
    · unfold cohort2019 cohort2018Corrected cohort2018Published; norm_num
    · unfold cohort2018Corrected cohort2018Published cohort2017; norm_num
    · unfold cohort2017 cohort2016; norm_num

private lemma weighted_pooling_core
    (n : ℕ) (w cases py : Fin n → ℝ)
    (hn : 0 < n) (hw : ∀ i, 0 < w i) (hpy : ∀ i, 0 < py i) :
    let W := ∑ i : Fin n, w i * py i
    0 < W ∧
    (∑ i : Fin n, (w i * py i) / W = 1) ∧
    weightedPooledRate w cases py =
      ∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i) ∧
    (∀ L : ℝ, (∀ i, L ≤ personYearRate (cases i) (py i)) → L ≤ weightedPooledRate w cases py) ∧
    (∀ U : ℝ, (∀ i, personYearRate (cases i) (py i) ≤ U) → weightedPooledRate w cases py ≤ U) ∧
    ((∃ i j : Fin n, personYearRate (cases i) (py i) < personYearRate (cases j) (py j)) →
      (∃ i : Fin n, personYearRate (cases i) (py i) < weightedPooledRate w cases py) ∧
      (∃ j : Fin n, weightedPooledRate w cases py < personYearRate (cases j) (py j))) := by
  dsimp only
  set W : ℝ := ∑ i : Fin n, w i * py i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hWpos : 0 < W := Finset.sum_pos (fun i _ => mul_pos (hw i) (hpy i)) hne
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hsum1 : ∑ i : Fin n, (w i * py i) / W = 1 := by
    rw [← Finset.sum_div, div_self hWne]
  have hdecomp :
      weightedPooledRate w cases py =
        ∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i) := by
    unfold weightedPooledRate personYearRate
    change (∑ i : Fin n, w i * cases i) / W = _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpy_ne : py i ≠ 0 := ne_of_gt (hpy i)
    field_simp [hpy_ne, hWne]
  have hα_pos : ∀ i : Fin n, 0 < (w i * py i) / W :=
    fun i => div_pos (mul_pos (hw i) (hpy i)) hWpos
  refine ⟨hWpos, hsum1, hdecomp, ?_, ?_, ?_⟩
  · intro L hL
    rw [hdecomp]
    calc L = 1 * L := (one_mul L).symm
      _ = (∑ i : Fin n, (w i * py i) / W) * L := by rw [hsum1]
      _ = ∑ i : Fin n, ((w i * py i) / W) * L := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (le_of_lt (hα_pos i))
  · intro U hU
    rw [hdecomp]
    calc ∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i)
        ≤ ∑ i : Fin n, ((w i * py i) / W) * U :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hU i) (le_of_lt (hα_pos i))
      _ = (∑ i : Fin n, (w i * py i) / W) * U := (Finset.sum_mul _ _ _).symm
      _ = 1 * U := by rw [hsum1]
      _ = U := one_mul U
  · rintro ⟨i0, j0, hij⟩
    set R : ℝ := weightedPooledRate w cases py
    constructor
    · by_contra hno
      have hno' : ∀ i : Fin n, R ≤ personYearRate (cases i) (py i) :=
        fun i => le_of_not_gt fun h => hno ⟨i, h⟩
      have hzero :
          ∑ i : Fin n, ((w i * py i) / W) * (personYearRate (cases i) (py i) - R) = 0 := by
        have h1 :
            ∑ i : Fin n, ((w i * py i) / W) * (personYearRate (cases i) (py i) - R) =
              (∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i)) -
                (∑ i : Fin n, ((w i * py i) / W) * R) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h1, ← hdecomp, ← Finset.sum_mul, hsum1, one_mul, sub_self]
      have hnonneg :
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ ((w i * py i) / W) * (personYearRate (cases i) (py i) - R) :=
        fun i _ => mul_nonneg (le_of_lt (hα_pos i)) (sub_nonneg.mpr (hno' i))
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
      have hi_eq : personYearRate (cases i0) (py i0) = R := by
        have hterm := hall i0 (Finset.mem_univ i0)
        rcases mul_eq_zero.mp hterm with hα0 | hsub0
        · exact absurd hα0 (ne_of_gt (hα_pos i0))
        · linarith
      have hj_eq : personYearRate (cases j0) (py j0) = R := by
        have hterm := hall j0 (Finset.mem_univ j0)
        rcases mul_eq_zero.mp hterm with hα0 | hsub0
        · exact absurd hα0 (ne_of_gt (hα_pos j0))
        · linarith
      linarith
    · by_contra hno
      have hno' : ∀ i : Fin n, personYearRate (cases i) (py i) ≤ R :=
        fun i => le_of_not_gt fun h => hno ⟨i, h⟩
      have hzero :
          ∑ i : Fin n, ((w i * py i) / W) * (R - personYearRate (cases i) (py i)) = 0 := by
        have h1 :
            ∑ i : Fin n, ((w i * py i) / W) * (R - personYearRate (cases i) (py i)) =
              (∑ i : Fin n, ((w i * py i) / W) * R) -
                (∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h1, ← hdecomp, ← Finset.sum_mul, hsum1, one_mul, sub_self]
      have hnonneg :
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ ((w i * py i) / W) * (R - personYearRate (cases i) (py i)) :=
        fun i _ => mul_nonneg (le_of_lt (hα_pos i)) (sub_nonneg.mpr (hno' i))
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
      have hi_eq : personYearRate (cases i0) (py i0) = R := by
        have hterm := hall i0 (Finset.mem_univ i0)
        rcases mul_eq_zero.mp hterm with hα0 | hsub0
        · exact absurd hα0 (ne_of_gt (hα_pos i0))
        · linarith
      have hj_eq : personYearRate (cases j0) (py j0) = R := by
        have hterm := hall j0 (Finset.mem_univ j0)
        rcases mul_eq_zero.mp hterm with hα0 | hsub0
        · exact absurd hα0 (ne_of_gt (hα_pos j0))
        · linarith
      linarith

theorem solution_person_year_rate_additivity_and_pooling_bounds :
    TargetPersonYearRateAdditivityAndPoolingBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 py
    unfold personYearRate
    exact add_div c1 c2 py
  · intro c1 c2 py hc1 hc2 hpy
    unfold personYearRate
    exact ⟨div_nonneg hc1 (le_of_lt hpy),
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hpy)⟩
  · intro n w cases py hn hw hpy
    exact weighted_pooling_core n w cases py hn hw hpy
  · intro n cases py hn hpy
    have hcore := weighted_pooling_core n (fun _ => 1) cases py hn (fun _ => by norm_num) hpy
    dsimp only at hcore ⊢
    rcases hcore with ⟨hWpos, _, hdecomp, hL, hU, _⟩
    have hW_eq : (∑ i : Fin n, (1 : ℝ) * py i) = ∑ i : Fin n, py i := by
      refine Finset.sum_congr rfl fun i _ => one_mul (py i)
    refine ⟨?_, ?_, ?_⟩
    · simpa [hW_eq] using hWpos
    · unfold pooledRate
      rw [hdecomp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul, hW_eq]
    · intro L U hLU
      exact ⟨hL L (fun i => (hLU i).1), hU U (fun i => (hLU i).2)⟩
  · intro N Cprior Cinc hCp hCi hlt
    have hN : 0 < N := by linarith
    have hNr : 0 < N - Cprior := by linarith
    have hN_ne : N ≠ 0 := ne_of_gt hN
    have hNr_ne : N - Cprior ≠ 0 := ne_of_gt hNr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (add_nonneg hCp hCi) (le_of_lt hN)
    · exact (div_lt_one hN).mpr hlt
    · exact div_nonneg hCi (le_of_lt hNr)
    · exact (div_lt_one hNr).mpr (by linarith)
    · unfold annualPrevalence washoutIncidence
      field_simp [hN_ne, hNr_ne]
      ring
    · have hdiff :
          washoutIncidence N Cprior Cinc - Cinc / N =
            (Cinc * Cprior) / (N * (N - Cprior)) := by
        unfold washoutIncidence
        field_simp [hN_ne, hNr_ne]
        ring
      have hnn : 0 ≤ (Cinc * Cprior) / (N * (N - Cprior)) :=
        div_nonneg (mul_nonneg hCi hCp) (le_of_lt (mul_pos hN hNr))
      linarith
    · intro hCp_pos hCi_pos
      have hdiff :
          washoutIncidence N Cprior Cinc - Cinc / N =
            (Cinc * Cprior) / (N * (N - Cprior)) := by
        unfold washoutIncidence
        field_simp [hN_ne, hNr_ne]
        ring
      have hpos : 0 < (Cinc * Cprior) / (N * (N - Cprior)) :=
        div_pos (mul_pos hCi_pos hCp_pos) (mul_pos hN hNr)
      linarith
    · unfold annualPrevalence
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN)

end BioProblems.Proofs.AlopeciaEpidemiologyRates
