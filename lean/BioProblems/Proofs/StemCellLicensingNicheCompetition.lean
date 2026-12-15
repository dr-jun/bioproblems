import BioProblems.Statements.StemCellLicensingNicheCompetition

/-!
# Verified Proofs: Stem Cell Licensing & Niche Competition in Spermatogenesis

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.StemCellLicensingNicheCompetition` for García-Tejera et al. (2025),
*Development* 152(2):dev202796 (`PMC11829763`).
-/

namespace BioProblems.Proofs.StemCellLicensingNicheCompetition

open BioProblems.Statements.StemCellLicensingNicheCompetition

/-- Helper for rational limit `(a * u² + b * u + c) / (d * u² + e * u) → a / d` as `u → +∞`. -/
private lemma tendsto_quad_div_quad (a b c d e : ℝ) (hd : d ≠ 0) :
    Filter.Tendsto (fun α : ℝ =>
      (a * (α - 1) ^ 2 + b * (α - 1) + c) / (d * (α - 1) ^ 2 + e * (α - 1)))
      Filter.atTop (nhds (a / d)) := by
  have hshift : Filter.Tendsto (fun α : ℝ => α - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
  have hinv1 : Filter.Tendsto (fun α : ℝ => (α - 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hshift
  have hinv2 : Filter.Tendsto (fun α : ℝ => ((α - 1)⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv1.pow 2
  have hnum : Filter.Tendsto (fun α : ℝ => a + b * (α - 1)⁻¹ + c * ((α - 1)⁻¹) ^ 2)
      Filter.atTop (nhds a) := by
    have h1 := (tendsto_const_nhds (x := a)).add (hinv1.const_mul b)
    have h2 := h1.add (hinv2.const_mul c)
    simpa using h2
  have hden : Filter.Tendsto (fun α : ℝ => d + e * (α - 1)⁻¹) Filter.atTop (nhds d) := by
    simpa using (tendsto_const_nhds (x := d)).add (hinv1.const_mul e)
  have hdiv : Filter.Tendsto
      (fun α : ℝ => (a + b * (α - 1)⁻¹ + c * ((α - 1)⁻¹) ^ 2) / (d + e * (α - 1)⁻¹))
      Filter.atTop (nhds (a / d)) := hnum.div hden hd
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
  have hu : α - 1 ≠ 0 := by linarith
  field_simp [hu]

/-- Proof of Target 1: SL model positive rate threshold, unique equilibrium, and Routh-Hurwitz
local asymptotic stability. -/
theorem solution_sl_model_stability : TargetSLModelStability := by
  intro α nS nL hnS hnL
  have hnL_ne : nL ≠ 0 := ne_of_gt hnL
  refine ⟨?_, ?_, ?_⟩
  · unfold slK3
    rw [div_pos_iff_of_pos_right hnL, mul_pos_iff_of_pos_right hnS]
    constructor <;> intro h <;> linarith
  · unfold slK4
    positivity
  · intro hα
    have ha1 : 0 < α - 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold slRHS_S slK3
      field_simp [hnL_ne]
      ring
    · unfold slRHS_L slK3 slK4
      field_simp [hnL_ne]
      ring
    · intro S L hS hL h1 h2
      unfold slRHS_S slK3 at h1
      unfold slRHS_L slK3 slK4 at h2
      have hS_eq : S = (nS / nL) * L := by
        have h1' : (α - 1) * (S * nL - nS * L) = 0 := by
          have := congrArg (fun x => x * nL) h1
          field_simp [hnL_ne] at this
          linarith
        rcases mul_eq_zero.mp h1' with h0 | h0
        · linarith
        · have hSnL : S * nL = nS * L := by linarith
          have hSdiv : S = nS * L / nL := (eq_div_iff hnL_ne).mpr hSnL
          rw [hSdiv]; ring
      have hsum : S - (nS / nL ^ 2) * L ^ 2 = 0 := by
        have h12 : slRHS_S α nS nL S L + slRHS_L α nS nL S L = 0 := by
          unfold slRHS_S slRHS_L slK3 slK4; linarith
        unfold slRHS_S slRHS_L slK3 slK4 at h12
        field_simp [hnL_ne] at h12 ⊢
        linarith
      rw [hS_eq] at hsum
      have hL_fac : (nS * L / nL ^ 2) * (nL - L) = 0 := by
        field_simp [hnL_ne] at hsum ⊢
        linarith
      rcases mul_eq_zero.mp hL_fac with h0 | h0
      · have : 0 < nS * L / nL ^ 2 := by positivity
        linarith
      · have hL_eq : L = nL := by linarith
        refine ⟨?_, hL_eq⟩
        rw [hS_eq, hL_eq]
        field_simp [hnL_ne]
    · unfold slJ11 slJ22
      have h1 : (1 - α) + (-((α - 1) * nS / nL) - 2 * nS / nL) =
          -((α - 1) * (nL + nS) + 2 * nS) / nL := by
        field_simp [hnL_ne]
        ring
      rw [h1]
      have hnum : 0 < (α - 1) * (nL + nS) + 2 * nS := by positivity
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hnL
    · unfold slJ11 slJ12 slJ21 slJ22
      have hdet : (1 - α) * (-((α - 1) * nS / nL) - 2 * nS / nL) -
          ((α - 1) * nS / nL) * α = nS * (α - 1) / nL := by
        field_simp [hnL_ne]
        ring
      rw [hdet]
      positivity

/-- Proof of Target 2: Exact LNA Lyapunov matrix solution, published Eq. (5) erratum,
super-Poissonian Fano lower bounds, and asymptotic limits as `α → +∞`. -/
theorem solution_lna_lyapunov_and_eq5_erratum : TargetLNALyapunovAndEq5Erratum := by
  refine ⟨?_, ?_⟩
  · intro α nS nL hα hnS hnL
    have ha1 : 0 < α - 1 := by linarith
    have hA_pos : 0 < lnaDenom α nS nL := by
      unfold lnaDenom
      positivity
    have hA_ne : lnaDenom α nS nL ≠ 0 := ne_of_gt hA_pos
    have hnL_ne : nL ≠ 0 := ne_of_gt hnL
    have hsum_pos : 0 < nL + nS := add_pos hnL hnS
    have htot_eq : lnaVarTotalExact α nS nL =
        (3 * (nL + nS) ^ 2 * (α - 1) ^ 2 +
          (12 * nS ^ 2 + 4 * nL ^ 2 + 17 * nS * nL) * (α - 1) +
          2 * (2 * nS + nL) ^ 2) / lnaDenom α nS nL := by
      unfold lnaVarTotalExact lnaVarS lnaVarL lnaCovSL
      field_simp [hA_ne]
      ring
    refine ⟨?_, ?_, ?_, htot_eq, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1,1) Lyapunov equation
      unfold slJ11 slJ12 slD11 lnaVarS lnaCovSL lnaDenom
      have hden : 2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS) ≠ 0 := hA_ne
      field_simp [hnL_ne, hden]
      ring
    · -- (1,2) Lyapunov equation
      unfold slJ11 slJ12 slJ21 slJ22 slD12 lnaVarS lnaVarL lnaCovSL lnaDenom
      have hden : 2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS) ≠ 0 := hA_ne
      field_simp [hnL_ne, hden]
      ring
    · -- (2,2) Lyapunov equation
      unfold slJ21 slJ22 slD22 lnaVarL lnaCovSL lnaDenom
      have hden : 2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS) ≠ 0 := hA_ne
      field_simp [hnL_ne, hden]
      ring
    · -- Exact discrepancy with printed Eq. (5)
      rw [htot_eq]
      unfold lnaVarTotalPrinted
      field_simp [hA_ne]
      ring
    · -- Printed Eq. (5) strictly underestimates true variance whenever 2 nS + nL > 2
      intro hgt
      have hdiff : lnaVarTotalExact α nS nL - lnaVarTotalPrinted α nS nL =
          (2 * (2 * nS + nL) ^ 2 - 8) / lnaDenom α nS nL := by
        rw [htot_eq]; unfold lnaVarTotalPrinted; field_simp [hA_ne]; ring
      have hpos_num : 0 < 2 * (2 * nS + nL) ^ 2 - 8 := by nlinarith
      have hpos : 0 < lnaVarTotalExact α nS nL - lnaVarTotalPrinted α nS nL := by
        rw [hdiff]; exact div_pos hpos_num hA_pos
      linarith
    · -- Asymptotic naive variance limit strictly exceeds Poissonian nS
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · -- Exact naive variance strictly exceeds its α → ∞ super-Poissonian floor
      unfold lnaVarS lnaDenom
      have hden1 : 0 < 2 * (nL + nS) := by positivity
      have hden2 : 0 < 2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS) := hA_pos
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden1 hden2]
      have hgap :
          nS * ((2 * nL + 3 * nS) * (α - 1) ^ 2 + 2 * (nL + 6 * nS) * (α - 1) + 8 * nS) *
            (2 * (nL + nS)) -
          nS * (2 * nL + 3 * nS) * (2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS)) =
          4 * nS * (nL ^ 2 + 5 * nL * nS + 3 * nS ^ 2) * (α - 1) +
            16 * nS ^ 2 * (nL + nS) := by ring
      have hgap_pos : 0 < 4 * nS * (nL ^ 2 + 5 * nL * nS + 3 * nS ^ 2) * (α - 1) +
          16 * nS ^ 2 * (nL + nS) := by positivity
      linarith
    · -- Exact total variance strictly exceeds (3/2)(nS + nL) for all α > 1
      rw [htot_eq]
      unfold lnaDenom
      have hden : 0 < 2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS) := hA_pos
      rw [lt_div_iff₀ hden]
      have hgap :
          (3 * (nL + nS) ^ 2 * (α - 1) ^ 2 +
            (12 * nS ^ 2 + 4 * nL ^ 2 + 17 * nS * nL) * (α - 1) +
            2 * (2 * nS + nL) ^ 2) -
          (3 / 2 : ℝ) * (nS + nL) * (2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS)) =
          (6 * nS ^ 2 + 4 * nL ^ 2 + 11 * nS * nL) * (α - 1) + 2 * (2 * nS + nL) ^ 2 := by ring
      have hgap_pos : 0 < (6 * nS ^ 2 + 4 * nL ^ 2 + 11 * nS * nL) * (α - 1) +
          2 * (2 * nS + nL) ^ 2 := by positivity
      linarith
  · -- Asymptotic limits as α → +∞
    intro nS nL hnS hnL
    have hd_ne : 2 * (nL + nS) ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · have hlim := tendsto_quad_div_quad
        (nS * (2 * nL + 3 * nS)) (2 * nS * (nL + 6 * nS)) (8 * nS ^ 2)
        (2 * (nL + nS)) (4 * nS) hd_ne
      refine hlim.congr ?_
      intro α
      unfold lnaVarS lnaDenom
      ring
    · have hlim := tendsto_quad_div_quad
        (3 * (nL + nS) ^ 2) (12 * nS ^ 2 + 4 * nL ^ 2 + 17 * nS * nL) (2 * (2 * nS + nL) ^ 2)
        (2 * (nL + nS)) (4 * nS) hd_ne
      have hval : 3 * (nL + nS) ^ 2 / (2 * (nL + nS)) = (3 / 2 : ℝ) * (nS + nL) := by
        have hsn : nL + nS ≠ 0 := by positivity
        field_simp [hsn]
        ring
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
      have ha1 : 0 < α - 1 := by linarith
      have hA_ne : lnaDenom α nS nL ≠ 0 := by unfold lnaDenom; positivity
      unfold lnaVarTotalExact lnaVarS lnaVarL lnaCovSL lnaDenom at *
      field_simp [hA_ne]
      ring

/-- Proof of Target 3: Niche-competition `vSL` model relaxed threshold, exact equilibrium, and
unconditional local asymptotic stability (`tr(J_vSL) < 0, det(J_vSL) > 0`). -/
theorem solution_niche_competition_vsl_stability : TargetNicheCompetitionVSLStability := by
  intro α nS nL N hnS hnL hnSN
  have hN_pos : 0 < N := lt_trans hnS hnSN
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hnL_ne : nL ≠ 0 := ne_of_gt hnL
  have hs_pos : 0 < 1 - nS / N := by
    have : nS / N < 1 := (div_lt_one hN_pos).mpr hnSN
    linarith
  have hs_ne : 1 - nS / N ≠ 0 := ne_of_gt hs_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 : 1 < α / (1 - nS / N) := by linarith
      have h2 := (lt_div_iff₀ hs_pos).mp h1
      linarith
    · intro h
      have h1 : 1 < α / (1 - nS / N) := (lt_div_iff₀ hs_pos).mpr (by linarith)
      linarith
  · unfold vslRHS_S
    have hNnS : N - nS ≠ 0 := by linarith
    have hs_eq : 1 - nS / N = (N - nS) / N := by field_simp [hN_ne]
    rw [hs_eq]
    field_simp [hN_ne, hnL_ne, hNnS]
    ring
  · unfold vslRHS_L
    have hNnS : N - nS ≠ 0 := by linarith
    have hs_eq : 1 - nS / N = (N - nS) / N := by field_simp [hN_ne]
    rw [hs_eq]
    field_simp [hN_ne, hnL_ne, hNnS]
    ring
  · intro hα
    have hd : 0 < α - (1 - nS / N) := by linarith
    have heps : 0 < nS / N := div_pos hnS hN_pos
    have hα_pos : 0 < α := by linarith
    refine ⟨?_, ?_⟩
    · -- Trace < 0 via manifestly positive numerator factorization
      unfold vslTrace
      dsimp only
      set eps := nS / N
      set s := 1 - eps
      have hs_ne' : s ≠ 0 := hs_ne
      have htr : (1 - α - 2 * eps - eps * (α / s - 1)) +
          (-(nS / nL) * (α / s - 1) * s - 2 * nS * s / nL) =
          -(nL * ((α - s) + eps * s) + nS * s * (α + s)) / (nL * s) := by
        field_simp [hnL_ne, hs_ne']
        ring
      rw [htr]
      have hnum : 0 < nL * ((α - s) + eps * s) + nS * s * (α + s) := by
        have hαs : 0 < α - s := hd
        have hs' : 0 < s := hs_pos
        positivity
      have hden : 0 < nL * s := mul_pos hnL hs_pos
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    · -- Determinant > 0 via manifestly positive numerator factorization
      unfold vslDet
      dsimp only
      set eps := nS / N
      set s := 1 - eps
      have hs_ne' : s ≠ 0 := hs_ne
      have hdet :
          (1 - α - 2 * eps - eps * (α / s - 1)) *
            (-((nS / nL) * (α / s - 1) * s) - 2 * nS * s / nL) -
          (nS / nL) * (α / s - 1) * s * (α + eps * (α / s - 1)) =
          nS * ((α - s) + 2 * α * eps) / nL := by
        field_simp [hnL_ne, hs_ne']
        ring
      rw [hdet]
      have hαs : 0 < α - s := hd
      positivity

end BioProblems.Proofs.StemCellLicensingNicheCompetition
