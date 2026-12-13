import BioProblems.Statements.TherapyInducedDrugResistanceDIRF

/-!
# Verified Proofs for Therapy-Induced Cancer Drug Resistance & DIRF Feedback

Machine-checked Lean 4 proofs for Sun X, Bao J & Shao Y (2016), *Scientific Reports* 6:22498
(`PMC4772546`):
1. `solution_resistance_takeover_and_angiogenesis`
2. `solution_dirf_qss_and_feedback`
3. `solution_combination_synergy_and_sign_audit`
-/

namespace BioProblems.Proofs.TherapyInducedDrugResistanceDIRF

open BioProblems.Statements.TherapyInducedDrugResistanceDIRF

private lemma michaelis_lt_one {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    x / (K + x) < 1 := by
  have hden : 0 < K + x := by linarith
  rw [div_lt_one hden]
  linarith

private lemma michaelis_nonneg {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    0 ≤ x / (K + x) :=
  div_nonneg hx (by linarith)

private lemma michaelis_strictMono {K x1 x2 : ℝ} (hK : 0 < K) (hx1 : 0 ≤ x1) (hlt : x1 < x2) :
    x1 / (K + x1) < x2 / (K + x2) := by
  have hd1 : 0 < K + x1 := by linarith
  have hd2 : 0 < K + x2 := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

theorem solution_resistance_takeover_and_angiogenesis : TargetResistanceTakeoverAndAngiogenesis := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rSe rRe u dSe Tmax CS CR hrSe hrRe hu hdSe hTmax hCS hCR
    constructor
    · rintro ⟨hsum_pos, hEqS, hEqR⟩
      have hCS_zero : CS = 0 := by
        by_contra hne
        have hCS_pos : 0 < CS := lt_of_le_of_ne hCS (Ne.symm hne)
        have hfac : 1 - (CS + CR) / Tmax = (u + dSe) / rSe := by
          unfold dCSDrift at hEqS
          have h1 : CS * (rSe * (1 - (CS + CR) / Tmax) - (u + dSe)) = 0 := by linarith
          have h2 : rSe * (1 - (CS + CR) / Tmax) - (u + dSe) = 0 :=
            (mul_eq_zero.mp h1).resolve_left (ne_of_gt hCS_pos)
          have hrSe_ne : rSe ≠ 0 := ne_of_gt hrSe
          rw [eq_div_iff hrSe_ne]
          linarith
        have hfac_pos : 0 < 1 - (CS + CR) / Tmax := by
          rw [hfac]
          exact div_pos (by linarith) hrSe
        unfold dCRDrift at hEqR
        have hterm1 : 0 ≤ rRe * CR * (1 - (CS + CR) / Tmax) :=
          mul_nonneg (mul_nonneg (le_of_lt hrRe) hCR) (le_of_lt hfac_pos)
        have hterm2 : 0 < u * CS := mul_pos hu hCS_pos
        linarith
      subst hCS_zero
      have hCR_pos : 0 < CR := by linarith
      unfold dCRDrift at hEqR
      have h1 : rRe * CR * (1 - CR / Tmax) = 0 := by simpa using hEqR
      have h2 : 1 - CR / Tmax = 0 :=
        (mul_eq_zero.mp h1).resolve_left (ne_of_gt (mul_pos hrRe hCR_pos))
      have hT_ne : Tmax ≠ 0 := ne_of_gt hTmax
      have hCR_eq : CR = Tmax := by
        have h3 : CR / Tmax = 1 := by linarith
        exact (div_eq_one_iff_eq hT_ne).mp h3
      exact ⟨rfl, hCR_eq⟩
    · rintro ⟨hCS0, hCR0⟩
      rw [hCS0, hCR0]
      have hT_ne : Tmax ≠ 0 := ne_of_gt hTmax
      refine ⟨by linarith, ?_, ?_⟩
      · unfold dCSDrift; simp
      · unfold dCRDrift; field_simp [hT_ne]; ring
  · intro rSe rRe u dSe Tmax hrSe hrRe hu hdSe hTmax
    have hT_ne : Tmax ≠ 0 := ne_of_gt hTmax
    have hS1 : HasDerivAt (fun x => dCSDrift rSe u dSe Tmax x Tmax) (-(u + dSe)) 0 := by
      have hfn : (fun x => dCSDrift rSe u dSe Tmax x Tmax) =
          fun x => -(rSe / Tmax) * x ^ 2 + (-(u + dSe)) * x := by
        funext x
        unfold dCSDrift
        field_simp [hT_ne]
        ring
      rw [hfn]
      have hd1 : HasDerivAt (fun x : ℝ => -(rSe / Tmax) * x ^ 2) (-(rSe / Tmax) * (2 * (0 : ℝ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(rSe / Tmax))
      have hd2 : HasDerivAt (fun x : ℝ => -(u + dSe) * x) (-(u + dSe)) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-(u + dSe))
      have hsum : HasDerivAt (fun x : ℝ => -(rSe / Tmax) * x ^ 2 + -(u + dSe) * x)
          (-(rSe / Tmax) * (2 * (0 : ℝ) ^ 1) + -(u + dSe)) 0 := hd1.add hd2
      exact hsum.congr_deriv (by ring)
    have hS2 : HasDerivAt (fun y => dCSDrift rSe u dSe Tmax 0 y) 0 Tmax := by
      have hfn : (fun y => dCSDrift rSe u dSe Tmax 0 y) = fun _ => (0 : ℝ) := by
        funext y; unfold dCSDrift; simp
      rw [hfn]
      exact hasDerivAt_const Tmax (0 : ℝ)
    have hR1 : HasDerivAt (fun x => dCRDrift rRe u Tmax x Tmax) (u - rRe) 0 := by
      have hfn : (fun x => dCRDrift rRe u Tmax x Tmax) = fun x => (u - rRe) * x := by
        funext x
        unfold dCRDrift
        field_simp [hT_ne]
        ring
      rw [hfn]
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (u - rRe)
    have hR2 : HasDerivAt (fun y => dCRDrift rRe u Tmax 0 y) (-rRe) Tmax := by
      have hfn : (fun y => dCRDrift rRe u Tmax 0 y) =
          fun y => rRe * y - (rRe / Tmax) * y ^ 2 := by
        funext y
        unfold dCRDrift
        field_simp [hT_ne]
        ring
      rw [hfn]
      have hd1 : HasDerivAt (fun y : ℝ => rRe * y) rRe Tmax := by
        simpa using (hasDerivAt_id' Tmax).const_mul rRe
      have hd2 : HasDerivAt (fun y : ℝ => (rRe / Tmax) * y ^ 2) ((rRe / Tmax) * (2 * Tmax ^ 1)) Tmax :=
        (hasDerivAt_pow 2 Tmax).const_mul (rRe / Tmax)
      have hsub : HasDerivAt (fun y : ℝ => rRe * y - (rRe / Tmax) * y ^ 2)
          (rRe - (rRe / Tmax) * (2 * Tmax ^ 1)) Tmax := hd1.sub hd2
      have hval : rRe - (rRe / Tmax) * (2 * Tmax ^ 1) = -rRe := by
        field_simp [hT_ne]; ring
      exact hsub.congr_deriv hval
    refine ⟨hS1, hS2, hR1, hR2, by linarith, by nlinarith⟩
  · intro p hp y CK hy
    rcases hp with ⟨_, _, _, _, _, hrK, hKmax, hdK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hden_pos : 0 < p.rK * y + p.dK * p.Kmax := by nlinarith
    have hKmax_ne : p.Kmax ≠ 0 := ne_of_gt hKmax
    have hden_ne : p.rK * y + p.dK * p.Kmax ≠ 0 := ne_of_gt hden_pos
    have hy2_ne : y ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hy)
    refine ⟨?_, ?_, ?_⟩
    · unfold dCKDrift ckEquilibrium
      constructor
      · intro h0
        have hlin : p.rK * y - CK * (p.rK * y / p.Kmax + p.dK) = 0 := by
          have hfac : y ^ 2 * (p.rK * y - CK * (p.rK * y / p.Kmax + p.dK)) = 0 := by
            field_simp [hKmax_ne] at h0 ⊢
            linarith
          exact (mul_eq_zero.mp hfac).resolve_left hy2_ne
        field_simp [hKmax_ne, hden_ne] at hlin ⊢
        linarith
      · intro hCK
        rw [hCK]
        field_simp [hKmax_ne, hden_ne]
        ring
    · unfold ckEquilibrium
      exact div_pos (mul_pos (mul_pos hrK hKmax) hy) hden_pos
    · unfold ckEquilibrium
      rw [div_lt_iff₀ hden_pos]
      nlinarith [mul_pos hdK (sq_pos_of_pos hKmax)]
  · intro p hp y1 y2 hy1 hlt
    rcases hp with ⟨_, _, _, _, _, hrK, hKmax, hdK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    unfold ckEquilibrium
    have hd1 : 0 < p.rK * y1 + p.dK * p.Kmax := by nlinarith
    have hd2 : 0 < p.rK * y2 + p.dK * p.Kmax := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [mul_pos (mul_pos hrK hKmax) (mul_pos hdK hKmax)]
  · intro p hp CK1 CK2 hCK1 hlt
    rcases hp with ⟨_, _, _, _, _, _, _, _, hKTm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hKTm_ne : p.KTm ≠ 0 := ne_of_gt hKTm
    have hrew : ∀ c : ℝ, 0 < c → tMaxCapacity p c = p.KTm * c / (p.KTm + c) := by
      intro c hc
      unfold tMaxCapacity
      have h1 : 1 + c / p.KTm ≠ 0 := ne_of_gt (by positivity)
      have h2 : p.KTm + c ≠ 0 := ne_of_gt (by linarith)
      field_simp [hKTm_ne, h1, h2]
    have hCK2 : 0 < CK2 := lt_trans hCK1 hlt
    rw [hrew CK1 hCK1, hrew CK2 hCK2]
    refine ⟨?_, ?_, ?_⟩
    · exact div_pos (mul_pos hKTm hCK1) (by linarith)
    · have h1 : 0 < p.KTm + CK1 := by linarith
      have h2 : 0 < p.KTm + CK2 := by linarith
      rw [div_lt_div_iff₀ h1 h2]
      nlinarith [sq_pos_of_pos hKTm]
    · have h2 : 0 < p.KTm + CK2 := by linarith
      rw [div_lt_iff₀ h2]
      nlinarith

theorem solution_dirf_qss_and_feedback : TargetDIRFQuasiSteadyStateAndFeedback := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp D CS F0 t hD _hCS
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, hKDS, hdDIRF, _, _, _, _, _, _, _, _, _, _, _, _⟩
    constructor
    · unfold dirfAnalytic
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-p.dDIRF * s))
          (Real.exp (-p.dDIRF * t) * (-p.dDIRF)) t := by
        have hlin : HasDerivAt (fun s : ℝ => -p.dDIRF * s) (-p.dDIRF) t := by
          simpa using (hasDerivAt_id' t).const_mul (-p.dDIRF)
        exact hlin.exp
      have hmul := hexp.const_mul (F0 - dirfQSS p D CS)
      have hadd := hmul.const_add (dirfQSS p D CS)
      have hd_ne : p.dDIRF ≠ 0 := ne_of_gt hdDIRF
      have hk_ne : p.KDS + D ≠ 0 := ne_of_gt (by linarith)
      have hval : (F0 - dirfQSS p D CS) * (Real.exp (-p.dDIRF * t) * -p.dDIRF) =
          p.VDS * D / (p.KDS + D) * CS -
            p.dDIRF * (dirfQSS p D CS + (F0 - dirfQSS p D CS) * Real.exp (-p.dDIRF * t)) := by
        unfold dirfQSS
        field_simp [hd_ne, hk_ne]
        ring
      exact hadd.congr_deriv hval
    · unfold dirfAnalytic
      simp
  · intro p hp D CS F0 _hD _hCS
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, hdDIRF, _, _, _, _, _, _, _, _, _, _, _, _⟩
    unfold dirfAnalytic
    have hmul_tendsto :
        Filter.Tendsto (fun t : ℝ => -p.dDIRF * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hdDIRF) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-p.dDIRF * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul_tendsto
    have hprod :
        Filter.Tendsto (fun t : ℝ => (F0 - dirfQSS p D CS) * Real.exp (-p.dDIRF * t))
          Filter.atTop (nhds ((F0 - dirfQSS p D CS) * 0)) :=
      hexp.const_mul (F0 - dirfQSS p D CS)
    have hadd := hprod.const_add (dirfQSS p D CS)
    simpa using hadd
  · intro p hp F hF
    rcases hp with ⟨hrS, hrR, _, _, _, _, _, _, _, _, _, _, hK1, hK2, hK3, hKlam, hqM, _, hlam, _, _, _, _, _⟩
    unfold rSTilde rRTilde qMTilde lamTilde
    have h1a := michaelis_nonneg hK1 hF
    have h1b := michaelis_lt_one hK1 hF
    have h2a := michaelis_nonneg hK2 hF
    have h2b := michaelis_lt_one hK2 hF
    have h3a := michaelis_nonneg hK3 hF
    have h3b := michaelis_lt_one hK3 hF
    have h4a := michaelis_nonneg hKlam hF
    have h4b := michaelis_lt_one hKlam hF
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
            by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro p hp F1 F2 hF1 hlt
    rcases hp with ⟨hrS, hrR, _, _, _, _, _, _, _, _, _, _, hK1, hK2, hK3, hKlam, hqM, _, hlam, _, _, _, _, _⟩
    unfold rSTilde rRTilde qMTilde lamTilde
    have h1 := michaelis_strictMono hK1 hF1 hlt
    have h2 := michaelis_strictMono hK2 hF1 hlt
    have h3 := michaelis_strictMono hK3 hF1 hlt
    have h4 := michaelis_strictMono hKlam hF1 hlt
    exact ⟨mul_lt_mul_of_pos_left (by linarith) hrS,
           mul_lt_mul_of_pos_left (by linarith) hrR,
           mul_lt_mul_of_pos_left (by linarith) hqM,
           mul_lt_mul_of_pos_left h4 hlam⟩

private lemma dirf_rates_strictMono (p : ResistanceDIRFParams) (hp : p.IsPos)
    {F1 F2 : ℝ} (hF1 : 0 ≤ F1) (hlt : F1 < F2) :
    rSTilde p F1 < rSTilde p F2 ∧
    rRTilde p F1 < rRTilde p F2 ∧
    qMTilde p F1 < qMTilde p F2 ∧
    lamTilde p F1 < lamTilde p F2 := by
  rcases hp with ⟨hrS, hrR, _, _, _, _, _, _, _, _, _, _, hK1, hK2, hK3, hKlam, hqM, _, hlam, _, _, _, _, _⟩
  unfold rSTilde rRTilde qMTilde lamTilde
  have h1 := michaelis_strictMono hK1 hF1 hlt
  have h2 := michaelis_strictMono hK2 hF1 hlt
  have h3 := michaelis_strictMono hK3 hF1 hlt
  have h4 := michaelis_strictMono hKlam hF1 hlt
  exact ⟨mul_lt_mul_of_pos_left (by linarith) hrS,
         mul_lt_mul_of_pos_left (by linarith) hrR,
         mul_lt_mul_of_pos_left (by linarith) hqM,
         mul_lt_mul_of_pos_left h4 hlam⟩

theorem solution_combination_synergy_and_sign_audit : TargetCombinationSynergyAndSignAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp B M CS hB hM hCS
    have hp' := hp
    rcases hp with ⟨_, _, _, hdS, _, _, _, _, _, hVDS, _, hdDIRF, _, _, _, _, _, _, _,
      hKB, hKM, hKDS1, hKDS2, _⟩
    have hdS_inc : dSCombo p B 0 < dSCombo p B M := by
      unfold dSCombo
      have hterm : 0 < M / (p.KMEKi + M) := div_pos hM (by linarith)
      have h0 : (0 : ℝ) / (p.KMEKi + 0) = 0 := zero_div _
      rw [h0]
      nlinarith
    have hdS_ub : dSCombo p B M < 2 * p.dS := by
      unfold dSCombo
      have h1 := michaelis_lt_one hKB (le_of_lt hB)
      have h2 := michaelis_lt_one hKM (le_of_lt hM)
      nlinarith
    have hF0_nonneg : 0 ≤ dirfCombo p B 0 CS := by
      unfold dirfCombo
      have h0 : (0 : ℝ) / (p.KDS2 + 0) = 0 := zero_div _
      rw [h0, add_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hVDS) (le_of_lt hdDIRF))
        (div_nonneg (le_of_lt hB) (by linarith))) (le_of_lt hCS)
    have hF_inc : dirfCombo p B 0 CS < dirfCombo p B M CS := by
      unfold dirfCombo
      have h0 : (0 : ℝ) / (p.KDS2 + 0) = 0 := zero_div _
      rw [h0, add_zero]
      have hterm : 0 < M / (p.KDS2 + M) := div_pos hM (by linarith)
      have hcoeff : 0 < p.VDS / p.dDIRF * CS := mul_pos (div_pos hVDS hdDIRF) hCS
      nlinarith
    have hm := dirf_rates_strictMono p hp' hF0_nonneg hF_inc
    exact ⟨hdS_inc, hdS_ub, hF_inc, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · intro p hp FBRAF P hF hP
    have hp' := hp
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hKP⟩
    have hpos : 0 < dirfEffPI3K p FBRAF P := by
      unfold dirfEffPI3K
      exact mul_pos hF (div_pos hKP (by linarith))
    have hlt : dirfEffPI3K p FBRAF P < FBRAF := by
      unfold dirfEffPI3K
      have hfrac : p.KPI3Ki / (p.KPI3Ki + P) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      nlinarith
    have hm := dirf_rates_strictMono p hp' (le_of_lt hpos) hlt
    exact ⟨hpos, hlt, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · intro p hp
    rcases hp with ⟨_, _, _, hdS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hKB, hKM, _, _, _⟩
    constructor
    · intro hdS_le B M hB hM
      unfold dSCombo
      have h1 := michaelis_lt_one hKB hB
      have h2 := michaelis_lt_one hKM hM
      nlinarith
    · intro hdS_gt
      have hgap : 0 < 2 * p.dS - 1 := by linarith
      set t : ℝ := 2 * p.dS / (2 * p.dS - 1)
      have ht_pos : 0 < t := div_pos (by linarith) hgap
      refine ⟨t * p.KBRAFi, t * p.KMEKi, mul_pos ht_pos hKB, mul_pos ht_pos hKM, ?_⟩
      unfold dSCombo
      have h1 : t * p.KBRAFi / (p.KBRAFi + t * p.KBRAFi) = t / (1 + t) := by
        have hKB_ne : p.KBRAFi ≠ 0 := ne_of_gt hKB
        have hd1 : p.KBRAFi + t * p.KBRAFi ≠ 0 := ne_of_gt (by nlinarith)
        have hd2 : 1 + t ≠ 0 := ne_of_gt (by linarith)
        field_simp [hKB_ne, hd1, hd2]
      have h2 : t * p.KMEKi / (p.KMEKi + t * p.KMEKi) = t / (1 + t) := by
        have hKM_ne : p.KMEKi ≠ 0 := ne_of_gt hKM
        have hd1 : p.KMEKi + t * p.KMEKi ≠ 0 := ne_of_gt (by nlinarith)
        have hd2 : 1 + t ≠ 0 := ne_of_gt (by linarith)
        field_simp [hKM_ne, hd1, hd2]
      rw [h1, h2]
      have hden : 0 < 1 + t := by linarith
      have hstep : 1 < p.dS * (t / (1 + t) + t / (1 + t)) := by
        have hlhs : p.dS * (t / (1 + t) + t / (1 + t)) = 2 * p.dS * t / (1 + t) := by ring
        rw [hlhs, one_lt_div hden]
        have hval : (2 * p.dS - 1) * t = 2 * p.dS := by
          dsimp only [t]
          field_simp [ne_of_gt hgap]
        linarith
      linarith
  · intro R1 R2 R12
    unfold blissCI
    refine ⟨by ring, by ring, ?_⟩
    intro h1a h1b h2a h2b h12a h12b
    have hprod_nonneg : 0 ≤ (1 - R1) * (1 - R2) := mul_nonneg (by linarith) (by linarith)
    have hprod_le : (1 - R1) * (1 - R2) ≤ 1 := by nlinarith
    constructor <;> nlinarith

end BioProblems.Proofs.TherapyInducedDrugResistanceDIRF
