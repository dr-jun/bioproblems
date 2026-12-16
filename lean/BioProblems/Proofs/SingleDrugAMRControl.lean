import BioProblems.Statements.SingleDrugAMRControl

/-!
# Verified Proofs: Failure and Success in Single-Drug Control of Antimicrobial Resistance

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.SingleDrugAMRControl` for Anderson et al. (2025),
*IEEE Control Systems Letters* / `arXiv:2504.09616`.
-/

namespace BioProblems.Proofs.SingleDrugAMRControl

open BioProblems.Statements.SingleDrugAMRControl

private lemma qRatio_gt_one (p : Params) (hp : p.Valid) : 1 < qRatio p := by
  unfold qRatio
  rw [one_lt_div hp.2.2.1]
  exact hp.2.2.2.1

private lemma nRatio_gt_one (p : Params) (hp : p.Valid) : 1 < nRatio p := by
  unfold nRatio
  rw [one_lt_div hp.1]
  exact hp.2.1

private lemma bdot_immune_factor (p : Params) (hp : p.Valid) {b : ℝ} (hb : 0 ≤ b) :
    bdot_immune p b =
      (p.alpha * b / (p.N * (p.K + b))) *
        (-(b ^ 2) + p.K * (qRatio p - 1) * b - p.K * p.N * (nRatio p - 1)) := by
  have hα : p.alpha ≠ 0 := ne_of_gt hp.1
  have hK : p.K ≠ 0 := ne_of_gt hp.2.2.1
  have hN : p.N ≠ 0 := ne_of_gt (lt_trans hp.2.2.1 hp.2.2.2.1)
  have hKb : p.K + b ≠ 0 := ne_of_gt (by linarith [hp.2.2.1])
  unfold bdot_immune I_resp qRatio nRatio
  field_simp [hα, hK, hN, hKb]
  ring

theorem solution_periodic_impulsive_viability : TargetPeriodicImpulsiveViability := by
  intro p hp l hl hle
  have hδ : 0 < p.delta := hp.2.2.2.2.1
  have huM : 0 < p.uM := hp.2.2.2.2.2.1
  have hδne : p.delta ≠ 0 := ne_of_gt hδ
  have hl1 : 1 < l + 1 := by linarith
  have hlog_pos : 0 < Real.log (l + 1) := Real.log_pos hl1
  have hdtau_pos : 0 < Real.log (l + 1) / p.delta := div_pos hlog_pos hδ
  have hw_le : l * p.uM + p.uM ≤ p.umax := by
    have h1 : l + 1 ≤ p.umax / p.uM := by linarith
    have h2 : (l + 1) * p.uM ≤ p.umax := (le_div_iff₀ huM).mp h1
    linarith
  have hexp_dtau : Real.exp (-p.delta * (Real.log (l + 1) / p.delta)) = (l + 1)⁻¹ := by
    have harg : -p.delta * (Real.log (l + 1) / p.delta) = -Real.log (l + 1) := by
      field_simp [hδne]
    rw [harg, Real.exp_neg, Real.exp_log (by linarith)]
  have hend : (l * p.uM + p.uM) * Real.exp (-p.delta * (Real.log (l + 1) / p.delta)) = p.uM := by
    rw [hexp_dtau]
    have hne : l + 1 ≠ 0 := by linarith
    field_simp [hne]
  refine ⟨hdtau_pos, hend, ?_, ?_⟩
  · intro t ht0 htd
    have hexp_ge : Real.exp (-p.delta * (Real.log (l + 1) / p.delta)) ≤ Real.exp (-p.delta * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_le : Real.exp (-p.delta * t) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpos : 0 < l * p.uM + p.uM := by positivity
    constructor
    · calc
        p.uM = (l * p.uM + p.uM) * Real.exp (-p.delta * (Real.log (l + 1) / p.delta)) := hend.symm
        _ ≤ (l * p.uM + p.uM) * Real.exp (-p.delta * t) :=
          mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hpos)
    · calc
        (l * p.uM + p.uM) * Real.exp (-p.delta * t) ≤ (l * p.uM + p.uM) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hpos)
        _ = l * p.uM + p.uM := mul_one _
        _ ≤ p.umax := hw_le
  · intro tau0 t _htau0 htau0_le ht0 httau0
    have hge1 : 1 ≤ Real.exp (-p.delta * (t - tau0)) := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hle_exp : Real.exp (-p.delta * (t - tau0)) ≤ l + 1 := by
      have harg : -p.delta * (t - tau0) ≤ Real.log (l + 1) := by
        have h1 : tau0 - t ≤ Real.log (l + 1) / p.delta := by linarith
        have h2 : p.delta * (tau0 - t) ≤ Real.log (l + 1) := (le_div_iff₀' hδ).mp h1
        linarith
      calc
        Real.exp (-p.delta * (t - tau0)) ≤ Real.exp (Real.log (l + 1)) :=
          Real.exp_le_exp.mpr harg
        _ = l + 1 := Real.exp_log (by linarith)
    constructor
    · calc
        p.uM = p.uM * 1 := (mul_one _).symm
        _ ≤ p.uM * Real.exp (-p.delta * (t - tau0)) :=
          mul_le_mul_of_nonneg_left hge1 (le_of_lt huM)
    · calc
        p.uM * Real.exp (-p.delta * (t - tau0)) ≤ p.uM * (l + 1) :=
          mul_le_mul_of_nonneg_left hle_exp (le_of_lt huM)
        _ = l * p.uM + p.uM := by ring
        _ ≤ p.umax := hw_le

theorem solution_immune_only_equilibria_trichotomy : TargetImmuneOnlyEquilibriaTrichotomy := by
  intro p hp
  have hα : 0 < p.alpha := hp.1
  have hK : 0 < p.K := hp.2.2.1
  have hN : 0 < p.N := lt_trans hp.2.2.1 hp.2.2.2.1
  have hq : 1 < qRatio p := qRatio_gt_one p hp
  have hn : 1 < nRatio p := nRatio_gt_one p hp
  have hqK : p.K * qRatio p = p.N := by
    unfold qRatio; field_simp [ne_of_gt hK]
  have hcomp : ∀ b : ℝ,
      -(b ^ 2) + p.K * (qRatio p - 1) * b - p.K * p.N * (nRatio p - 1) =
        -((b - p.K * (qRatio p - 1) / 2) ^ 2) + (p.K ^ 2 / 4) * disc p := by
    intro b
    unfold disc
    have hKN : p.K * p.N = p.K ^ 2 * qRatio p := by
      rw [← hqK]; ring
    rw [hKN]
    ring
  refine ⟨fun b hb => bdot_immune_factor p hp hb, ?_, ?_, ?_, ?_⟩
  · intro hDneg b hb
    rw [bdot_immune_factor p hp (le_of_lt hb), hcomp b]
    have hfac : 0 < p.alpha * b / (p.N * (p.K + b)) := by positivity
    have hquad : -((b - p.K * (qRatio p - 1) / 2) ^ 2) + (p.K ^ 2 / 4) * disc p < 0 := by
      have hsq : 0 ≤ (b - p.K * (qRatio p - 1) / 2) ^ 2 := sq_nonneg _
      have hd : (p.K ^ 2 / 4) * disc p < 0 := mul_neg_of_pos_of_neg (by positivity) hDneg
      linarith
    exact mul_neg_of_pos_of_neg hfac hquad
  · intro hD0
    set bStar := p.K * (qRatio p - 1) / 2
    have hbStar_pos : 0 < bStar := by
      have : 0 < qRatio p - 1 := by linarith
      positivity
    have hbStar_ltN : bStar < p.N := by
      change p.K * (qRatio p - 1) / 2 < p.N
      have : p.K * (qRatio p - 1) = p.N - p.K := by linarith
      linarith
    refine ⟨hbStar_pos, hbStar_ltN, ?_, ?_⟩
    · rw [bdot_immune_factor p hp (le_of_lt hbStar_pos), hcomp bStar, hD0]
      ring
    · intro b hb hne
      rw [bdot_immune_factor p hp (le_of_lt hb), hcomp b, hD0]
      have hfac : 0 < p.alpha * b / (p.N * (p.K + b)) := by positivity
      have hsq : 0 < (b - bStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hquad : -((b - bStar) ^ 2) + p.K ^ 2 / 4 * 0 < 0 := by linarith
      exact mul_neg_of_pos_of_neg hfac hquad
  · unfold disc
    have h4q : 0 < 4 * qRatio p := by linarith
    constructor
    · intro h
      have h1 : 4 * qRatio p * (nRatio p - 1) < (qRatio p - 1) ^ 2 := by linarith
      have h2 : nRatio p - 1 < (qRatio p - 1) ^ 2 / (4 * qRatio p) := (lt_div_iff₀' h4q).mpr h1
      linarith
    · intro h
      have h1 : nRatio p - 1 < (qRatio p - 1) ^ 2 / (4 * qRatio p) := by linarith
      have h2 : 4 * qRatio p * (nRatio p - 1) < (qRatio p - 1) ^ 2 := (lt_div_iff₀' h4q).mp h1
      linarith
  · intro hDpos
    have hsqD : 0 < Real.sqrt (disc p) := Real.sqrt_pos.mpr hDpos
    have hsq_lt : Real.sqrt (disc p) < qRatio p - 1 := by
      have h1 : disc p < (qRatio p - 1) ^ 2 := by
        unfold disc
        have : 0 < 4 * qRatio p * (nRatio p - 1) := by nlinarith
        linarith
      rw [← Real.sqrt_sq (by linarith : 0 ≤ qRatio p - 1)]
      exact Real.sqrt_lt_sqrt (le_of_lt hDpos) h1
    have hb1_pos : 0 < b1Star p := by
      unfold b1Star
      have : 0 < (qRatio p - 1) - Real.sqrt (disc p) := by linarith
      positivity
    have hb1_lt_b2 : b1Star p < b2Star p := by
      unfold b1Star b2Star
      nlinarith
    have hb2_lt_N : b2Star p < p.N := by
      unfold b2Star
      have h1 : (qRatio p - 1) + Real.sqrt (disc p) < 2 * (qRatio p - 1) := by linarith
      have h2 : p.K / 2 * ((qRatio p - 1) + Real.sqrt (disc p)) < p.K * (qRatio p - 1) := by
        nlinarith
      linarith
    have hvieta_sum : b1Star p + b2Star p = p.K * (qRatio p - 1) := by
      unfold b1Star b2Star; ring
    have hvieta_prod : b1Star p * b2Star p = p.K * p.N * (nRatio p - 1) := by
      unfold b1Star b2Star
      have hsq : Real.sqrt (disc p) ^ 2 = disc p := Real.sq_sqrt (le_of_lt hDpos)
      calc
        p.K / 2 * (qRatio p - 1 - Real.sqrt (disc p)) *
            (p.K / 2 * (qRatio p - 1 + Real.sqrt (disc p)))
            = p.K ^ 2 / 4 * ((qRatio p - 1) ^ 2 - Real.sqrt (disc p) ^ 2) := by ring
        _ = p.K ^ 2 / 4 * ((qRatio p - 1) ^ 2 - disc p) := by rw [hsq]
        _ = p.K ^ 2 * qRatio p * (nRatio p - 1) := by unfold disc; ring
        _ = p.K * p.N * (nRatio p - 1) := by rw [← hqK]; ring
    have hquad_fac : ∀ b : ℝ,
        -(b ^ 2) + p.K * (qRatio p - 1) * b - p.K * p.N * (nRatio p - 1) =
          -(b - b1Star p) * (b - b2Star p) := by
      intro b
      rw [← hvieta_sum, ← hvieta_prod]
      ring
    refine ⟨hb1_pos, hb1_lt_b2, hb2_lt_N, hvieta_sum, hvieta_prod, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bdot_immune_factor p hp (le_of_lt hb1_pos), hquad_fac (b1Star p)]; ring
    · rw [bdot_immune_factor p hp (le_of_lt (lt_trans hb1_pos hb1_lt_b2)), hquad_fac (b2Star p)]; ring
    · intro b hb hlt
      rw [bdot_immune_factor p hp (le_of_lt hb), hquad_fac b]
      have hfac : 0 < p.alpha * b / (p.N * (p.K + b)) := by positivity
      have hneg : -(b - b1Star p) * (b - b2Star p) < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hfac hneg
    · intro b hgt hlt
      have hb : 0 < b := lt_trans hb1_pos hgt
      rw [bdot_immune_factor p hp (le_of_lt hb), hquad_fac b]
      have hfac : 0 < p.alpha * b / (p.N * (p.K + b)) := by positivity
      have hpos : 0 < -(b - b1Star p) * (b - b2Star p) := by nlinarith
      exact mul_pos hfac hpos
    · intro b hgt
      have hb : 0 < b := lt_trans (lt_trans hb1_pos hb1_lt_b2) hgt
      rw [bdot_immune_factor p hp (le_of_lt hb), hquad_fac b]
      have hfac : 0 < p.alpha * b / (p.N * (p.K + b)) := by positivity
      have hneg : -(b - b1Star p) * (b - b2Star p) < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hfac hneg

theorem solution_domain_invariance_and_success_failure_barriers :
    TargetDomainInvarianceAndSuccessFailureBarriers := by
  intro p hp
  have hα : 0 < p.alpha := hp.1
  have hβ : 0 < p.beta := lt_trans hp.1 hp.2.1
  have hK : 0 < p.K := hp.2.2.1
  have hN : 0 < p.N := lt_trans hp.2.2.1 hp.2.2.2.1
  have hEmax : 0 < p.Emax := hp.2.2.2.2.2.2.2.1
  have hEC50 : 0 < p.EC50 := hp.2.2.2.2.2.2.2.2.1
  have hμ : 0 < p.mu := hp.2.2.2.2.2.2.2.2.2.1
  have hD_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ D_hill p u := by
    intro u hu
    unfold D_hill
    have hr : 0 ≤ (u / p.EC50) ^ p.k := pow_nonneg (div_nonneg hu (le_of_lt hEC50)) p.k
    positivity
  have hD_mono : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → D_hill p u₁ ≤ D_hill p u₂ := by
    intro u₁ u₂ hu1 hle
    unfold D_hill
    have hr1 : 0 ≤ u₁ / p.EC50 := div_nonneg hu1 (le_of_lt hEC50)
    have hrle : u₁ / p.EC50 ≤ u₂ / p.EC50 := div_le_div_of_nonneg_right hle (le_of_lt hEC50)
    have hp1 : 0 ≤ (u₁ / p.EC50) ^ p.k := pow_nonneg hr1 p.k
    have hple : (u₁ / p.EC50) ^ p.k ≤ (u₂ / p.EC50) ^ p.k := pow_le_pow_left₀ hr1 hrle p.k
    have hd1 : 0 < 1 + (u₁ / p.EC50) ^ p.k := by linarith
    have hd2 : 0 < 1 + (u₂ / p.EC50) ^ p.k := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  have htrich := solution_immune_only_equilibria_trichotomy p hp
  refine ⟨⟨?_, ?_, hD_mono⟩, ?_, ?_⟩
  · unfold D_hill
    rw [div_self (ne_of_gt hEC50), one_pow]
    ring
  · intro u hu
    refine ⟨hD_nonneg u hu, ?_⟩
    unfold D_hill
    have hr : 0 ≤ (u / p.EC50) ^ p.k := pow_nonneg (div_nonneg hu (le_of_lt hEC50)) p.k
    have hd : 0 < 1 + (u / p.EC50) ^ p.k := by linarith
    rw [div_lt_iff₀ hd]
    nlinarith
  · intro u b s hu
    refine ⟨by unfold sdot; ring, ?_, ?_, ?_⟩
    · intro hs
      unfold bdot bdot_immune I_resp
      rw [div_self (ne_of_gt hN)]
      have hI : 0 < p.beta * p.K / (p.K + p.N) * p.N := by positivity
      have hDs : 0 ≤ D_hill p u * s := mul_nonneg (hD_nonneg u hu) hs
      linarith
    · intro hb
      unfold sdot bdot bdot_immune
      have : p.alpha * b * (1 - b / p.N) - I_resp p b * b - D_hill p u * b - p.mu * b =
          (p.alpha * b * (1 - b / p.N) - I_resp p b * b - D_hill p u * b) - p.mu * b := by ring
      linarith [mul_pos hμ hb]
    · intro hb hs hDge
      unfold sdot I_resp
      have hI : 0 < p.beta * p.K / (p.K + b) * s := by positivity
      have hlog : p.alpha * s * (1 - b / p.N) ≤ p.alpha * s := by
        have : 0 ≤ p.alpha * s * (b / p.N) := by positivity
        linarith
      nlinarith
  · intro hDpos
    have hpart := htrich.2.2.2.2 hDpos
    refine ⟨?_, ?_⟩
    · intro u b s hu hb hlt hs
      unfold bdot
      have himm : bdot_immune p b < 0 := hpart.2.2.2.2.2.2.2.1 b hb hlt
      have hDs : 0 ≤ D_hill p u * s := mul_nonneg (hD_nonneg u hu) hs
      linarith
    · intro u b s hu hule hgt hlt hs hspsi
      unfold bdot
      have hDumax_pos : 0 < D_hill p p.umax := by
        unfold D_hill
        have humax : 0 < p.umax := lt_trans hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
        have hr : 0 < (p.umax / p.EC50) ^ p.k := pow_pos (div_pos humax hEC50) p.k
        positivity
      have h1 : D_hill p u * s ≤ D_hill p p.umax * s :=
        mul_le_mul_of_nonneg_right (hD_mono u p.umax hu hule) hs
      have h2 : D_hill p p.umax * s < bdot_immune p b := by
        unfold psiBound at hspsi
        have := (lt_div_iff₀ hDumax_pos).mp hspsi
        linarith
      linarith

end BioProblems.Proofs.SingleDrugAMRControl
