import BioProblems.Statements.EpidermalStemnessNotch

/-!
# Verified Proofs for Epidermal Stemness & Differentiation (Delta–Notch–Wnt–YAP)

Machine-checked Lean 4 proofs for Shukla & Singh (2025), *npj Syst. Biol. Appl.*:
1. Exact Delta–Notch transcritical threshold `d_Cr` and global TDC attraction
   (`solution_delta_transcritical_threshold`).
2. 4D Notch–Wnt(SC)–Wnt(TA)–YAP trapping hypercube invariance
   (`solution_signaling_box_invariance`).
3. Reciprocal Hill regulation monotonicity (`solution_notch_wnt_yap_monotonicity`).
-/

namespace BioProblems.Proofs.EpidermalStemnessNotch

open BioProblems.Statements.EpidermalStemnessNotch

theorem solution_delta_transcritical_threshold : TargetDeltaTranscriticalThreshold := by
  have hfac : ∀ (p : EpidermalParams) (d c : ℝ), 0 < p.k2 + c →
      dCTdc p d c = p.kd1 * (cTdcEq p d - c) * c / (p.k2 + c) := by
    intro p d c hden
    unfold dCTdc cTdcEq
    have hkd_ne : p.kd1 ≠ 0 := ne_of_gt p.h_kd1
    have hden_ne : p.k2 + c ≠ 0 := ne_of_gt hden
    field_simp [hkd_ne, hden_ne]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro p d c hd hc
    have hden : 0 < p.k2 + c := by linarith [p.h_k2]
    rw [hfac p d c hden]
    have hce_nonpos : cTdcEq p d ≤ 0 := by
      unfold cTdcEq
      unfold dCrit at hd
      have h1 : p.k1 * d ≤ p.k2 * p.kd1 := by
        have hmul := mul_le_mul_of_nonneg_left hd (le_of_lt p.h_k1)
        have hcancel : p.k1 * (p.k2 * p.kd1 / p.k1) = p.k2 * p.kd1 := by
          field_simp [ne_of_gt p.h_k1]
        linarith
      have h2 : p.k1 * d / p.kd1 ≤ p.k2 := (div_le_iff₀ p.h_kd1).mpr h1
      linarith
    have hnum_neg : p.kd1 * (cTdcEq p d - c) * c < 0 := by
      have hsub : cTdcEq p d - c < 0 := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.h_kd1 hsub) hc
    exact div_neg_of_neg_of_pos hnum_neg hden
  · intro p d hd
    have hce_pos : 0 < cTdcEq p d := by
      unfold cTdcEq
      unfold dCrit at hd
      have h1 : p.k2 * p.kd1 < p.k1 * d := by
        have hmul := mul_lt_mul_of_pos_left hd p.h_k1
        have hcancel : p.k1 * (p.k2 * p.kd1 / p.k1) = p.k2 * p.kd1 := by
          field_simp [ne_of_gt p.h_k1]
        linarith
      have h2 : p.k2 < p.k1 * d / p.kd1 := (lt_div_iff₀ p.h_kd1).mpr h1
      linarith
    refine ⟨hce_pos, ?_, ?_, ?_⟩
    · rw [hfac p d (cTdcEq p d) (by linarith [p.h_k2])]
      simp
    · intro c hc hlt
      have hden : 0 < p.k2 + c := by linarith [p.h_k2]
      rw [hfac p d c hden]
      exact div_pos (mul_pos (mul_pos p.h_kd1 (by linarith)) hc) hden
    · intro c hgt
      have hc : 0 < c := lt_trans hce_pos hgt
      have hden : 0 < p.k2 + c := by linarith [p.h_k2]
      rw [hfac p d c hden]
      have hnum_neg : p.kd1 * (cTdcEq p d - c) * c < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.h_kd1 (by linarith)) hc
      exact div_neg_of_neg_of_pos hnum_neg hden
  · intro p d1 d2 hlt
    unfold cTdcEq
    have h1 : p.k1 * d1 < p.k1 * d2 := mul_lt_mul_of_pos_left hlt p.h_k1
    have h2 : p.k1 * d1 / p.kd1 < p.k1 * d2 / p.kd1 := div_lt_div_of_pos_right h1 p.h_kd1
    linarith

theorem solution_signaling_box_invariance : TargetSignalingBoxInvariance := by
  intro p notch wSC wTA yap hno hwSC hwTA hyap
  have hnoP : 0 ≤ notch ^ p.n := pow_nonneg hno p.n
  have hwSCP : 0 ≤ wSC ^ p.n := pow_nonneg hwSC p.n
  have hwTAP : 0 ≤ wTA ^ p.n := pow_nonneg hwTA p.n
  have hyapP : 0 ≤ yap ^ p.n := pow_nonneg hyap p.n
  have hhn_nonneg : 0 ≤ hillNotch p.n wSC wTA yap := by
    unfold hillNotch
    exact div_nonneg hwSCP (by linarith)
  have hhn_le1 : hillNotch p.n wSC wTA yap ≤ 1 := by
    unfold hillNotch
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hha_nonneg : 0 ≤ hillAct p.n notch := by
    unfold hillAct
    exact div_nonneg hnoP (by linarith)
  have hha_le1 : hillAct p.n notch ≤ 1 := by
    unfold hillAct
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hhr_nonneg : 0 ≤ hillRep p.n notch := by
    unfold hillRep
    exact div_nonneg (by norm_num) (by linarith)
  have hhr_le1 : hillRep p.n notch ≤ 1 := by
    unfold hillRep
    exact (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dNotch
    have h1 : 0 ≤ p.kNotch * hillNotch p.n wSC wTA yap :=
      mul_nonneg (le_of_lt p.h_kNotch) hhn_nonneg
    linarith [p.h_kPNotch]
  · unfold dNotch maxNotch
    have hcancel : p.kdNotch * ((p.kNotch + p.kPNotch) / p.kdNotch) = p.kNotch + p.kPNotch := by
      field_simp [ne_of_gt p.h_kdNotch]
    rw [hcancel]
    nlinarith [p.h_kNotch]
  · unfold dWntSC
    have h1 : 0 ≤ p.kWntSC * hillAct p.n notch := mul_nonneg (le_of_lt p.h_kWntSC) hha_nonneg
    linarith [p.h_kPWntSC]
  · unfold dWntSC maxWntSC
    have hcancel : p.kdWntSC * ((p.kWntSC + p.kPWntSC) / p.kdWntSC) = p.kWntSC + p.kPWntSC := by
      field_simp [ne_of_gt p.h_kdWntSC]
    rw [hcancel]
    nlinarith [p.h_kWntSC]
  · unfold dWntTA
    have h1 : 0 ≤ p.kWntTA * hillRep p.n notch := mul_nonneg (le_of_lt p.h_kWntTA) hhr_nonneg
    linarith [p.h_kPWntTA]
  · unfold dWntTA maxWntTA
    have hcancel : p.kdWntTA * ((p.kWntTA + p.kPWntTA) / p.kdWntTA) = p.kWntTA + p.kPWntTA := by
      field_simp [ne_of_gt p.h_kdWntTA]
    rw [hcancel]
    nlinarith [p.h_kWntTA]
  · unfold dYAP
    have h1 : 0 ≤ p.kYAP * hillAct p.n notch := mul_nonneg (le_of_lt p.h_kYAP) hha_nonneg
    linarith [p.h_kPYAP]
  · unfold dYAP maxYAP
    have hcancel : p.kdYAP * ((p.kYAP + p.kPYAP) / p.kdYAP) = p.kYAP + p.kPYAP := by
      field_simp [ne_of_gt p.h_kdYAP]
    rw [hcancel]
    nlinarith [p.h_kYAP]

theorem solution_notch_wnt_yap_monotonicity : TargetNotchWntYAPMonotonicity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x1 x2 hn hx1 hlt
    have hn0 : n ≠ 0 := by omega
    have hpow : x1 ^ n < x2 ^ n := pow_lt_pow_left₀ hlt hx1 hn0
    have hx1p : 0 ≤ x1 ^ n := pow_nonneg hx1 n
    have hx2p : 0 ≤ x2 ^ n := pow_nonneg (le_of_lt (lt_of_le_of_lt hx1 hlt)) n
    constructor
    · unfold hillAct
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · unfold hillRep
      exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
  · intro n wSC1 wSC2 wTA yap hn hw1 hlt hwTA hyap
    unfold hillNotch
    have hn0 : n ≠ 0 := by omega
    have hpow : wSC1 ^ n < wSC2 ^ n := pow_lt_pow_left₀ hlt hw1 hn0
    have hp1 : 0 ≤ wSC1 ^ n := pow_nonneg hw1 n
    have hp2 : 0 ≤ wSC2 ^ n := pow_nonneg (le_of_lt (lt_of_le_of_lt hw1 hlt)) n
    have hta : 0 ≤ wTA ^ n := pow_nonneg hwTA n
    have hy : 0 ≤ yap ^ n := pow_nonneg hyap n
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro n wSC wTA yap1 yap2 hn hwSC hwTA hy1 hlt
    unfold hillNotch
    have hn0 : n ≠ 0 := by omega
    have hpow : yap1 ^ n < yap2 ^ n := pow_lt_pow_left₀ hlt hy1 hn0
    have hwP : 0 < wSC ^ n := pow_pos hwSC n
    have hta : 0 ≤ wTA ^ n := pow_nonneg hwTA n
    have hy1p : 0 ≤ yap1 ^ n := pow_nonneg hy1 n
    exact div_lt_div_of_pos_left hwP (by linarith) (by linarith)
  · intro n wSC wTA1 wTA2 yap hn hwSC hyap hta1 hlt
    unfold hillNotch
    have hn0 : n ≠ 0 := by omega
    have hpow : wTA1 ^ n < wTA2 ^ n := pow_lt_pow_left₀ hlt hta1 hn0
    have hwP : 0 < wSC ^ n := pow_pos hwSC n
    have hy : 0 ≤ yap ^ n := pow_nonneg hyap n
    have hta1p : 0 ≤ wTA1 ^ n := pow_nonneg hta1 n
    exact div_lt_div_of_pos_left hwP (by linarith) (by linarith)

/- PMC12485183, (8)–(11)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12485183.1/PMC12485183.1.xml -/

theorem solution_notch_projection (n : ℕ) (x d b a s t y : ℝ)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    d*x = b + a*(s/(1+x^n))^n /
      (1+(s/(1+x^n))^n+(t/(1+x^n))^n+(y/(1+x^n))^n) ↔
    reducedNotch n x d b a s t y = 0 := by
  have h : 0 < (1+x^n)^n := by positivity
  have hp : 0 < 1+(s/(1+x^n))^n+(t/(1+x^n))^n+(y/(1+x^n))^n := by positivity
  rw [← sub_eq_iff_eq_add', eq_div_iff hp.ne']
  unfold reducedNotch
  simp only [div_pow]
  field_simp
  constructor <;> intro e <;> linarith only [e]

theorem solution_quartic_imaginary (A B C D : ℝ) (ha : 0 < A) :
    (∃ z : ℝ, 0 < z ∧ z^2-B*z+D = 0 ∧ C = A*z) ↔
      0 < C ∧ hopfMinor A B C D = 0 := by
  unfold hopfMinor
  constructor
  · rintro ⟨z,hz,he,rfl⟩
    exact ⟨mul_pos ha hz, by linear_combination -A^2 * he⟩
  · rintro ⟨hc,he⟩
    refine ⟨C/A, div_pos hc ha, ?_, (mul_div_cancel₀ C ha.ne').symm⟩
    field_simp
    linarith only [he]

theorem solution_transverse_pair (A B C D z r : ℝ)
    (hz : z^2-B*z+D = 0) (hc : C = A*z) :
    r^4+A*r^3+B*r^2+C*r+D = (r^2+z)*(r^2+A*r+B-z) := by
  rw [hc]
  linear_combination hz

end BioProblems.Proofs.EpidermalStemnessNotch
