import BioProblems.Statements.PsoriasisImmuneDelayAudit

/-!
# Verified Proofs: Psoriasis Immune-Mediated Time-Delay DDE Model & Errata Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.PsoriasisImmuneDelayAudit` for Cao et al. (2025),
*PLOS ONE* 20(10):e0334101 (`PMC12533905`).
-/

namespace BioProblems.Proofs.PsoriasisImmuneDelayAudit

open BioProblems.Statements.PsoriasisImmuneDelayAudit

private lemma sstar_pos (p : Params) (hp : p.Valid) : 0 < Sstar p := by
  unfold Sstar
  have h1 : 0 < p.rhoS := hp.2.2.2.1
  have h2 : 0 < p.etaS := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  positivity

private lemma xi1_pos (p : Params) (hp : p.Valid) : 0 < xi1 p := by
  unfold xi1
  have hmu1 : 0 < p.mu1 := hp.2.2.2.2.2.2.1
  have he1 : 0 < p.eps1 := hp.2.2.2.2.2.2.2.2.1
  have hS : 0 < Sstar p := sstar_pos p hp
  positivity

private lemma xi2_pos (p : Params) (hp : p.Valid) : 0 < xi2 p := by
  unfold xi2
  have hmu2 : 0 < p.mu2 := hp.2.2.2.2.2.2.2.1
  have he2 : 0 < p.eps2 := hp.2.2.2.2.2.2.2.2.2.1
  have hS : 0 < Sstar p := sstar_pos p hp
  positivity

theorem solution_positivity_refutation_and_boundedness :
    TargetPositivityRefutationAndBoundedness := by
  constructor
  · intro p hp
    have hρT : 0 < p.rhoT := hp.1
    have hρD : 0 < p.rhoD := hp.2.1
    have hρK : 0 < p.rhoK := hp.2.2.1
    have hρS : 0 < p.rhoS := hp.2.2.2.1
    have hπ : 0 < p.pi := hp.2.2.2.2.1
    have hTm : 0 < p.Tmax := hp.2.2.2.2.2.1
    have hμ1 : 0 < p.mu1 := hp.2.2.2.2.2.2.1
    have hμ2 : 0 < p.mu2 := hp.2.2.2.2.2.2.2.1
    have hε1 : 0 < p.eps1 := hp.2.2.2.2.2.2.2.2.1
    have hε2 : 0 < p.eps2 := hp.2.2.2.2.2.2.2.2.2.1
    have hδ : 0 < p.delta := hp.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro T D K S hT hD _hK hS
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold F1_ode F1_del; simp [hρT]
      · unfold F2_ode F2_del; simp [hρD]
      · unfold F3_ode F3_del
        have h1 : 0 ≤ p.mu1 * T * D / (1 + p.eps1 * S) := by positivity
        have h2 : 0 ≤ p.mu2 * T * D / (1 + p.eps2 * S) := by positivity
        linarith
      · unfold F4_ode F4_del; simp [hρS]
    · intro K T1 D1 S1 _hS1 hbig
      unfold F1_del
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      linarith
    · intro T2 D2 S2 _hS2 hbig
      unfold F2_del
      simp only [mul_zero, sub_zero]
      linarith
    · intro T D K T1 D1 S1 T2 D2 S2
      unfold F1_del F2_del F3_del
      ring
    · intro T D K T1 D1 S1 T2 D2 S2 hT hD hK
      have hsum :
          F1_del p T K T1 D1 S1 + F2_del p D T2 D2 S2 + F3_del p K T1 D1 S1 T2 D2 S2 =
            (p.rhoT + p.rhoD + p.rhoK) + p.pi * T * (1 - T / p.Tmax) - p.delta * T * K
            - p.etaT * T - p.etaD * D - p.etaK * K := by
        unfold F1_del F2_del F3_del; ring
      rw [hsum]
      have hlog : p.pi * T * (1 - T / p.Tmax) ≤ p.pi * p.Tmax / 4 := by
        have hsq : 0 ≤ p.pi / p.Tmax * (T - p.Tmax / 2) ^ 2 := by positivity
        have hid : p.pi * p.Tmax / 4 - p.pi * T * (1 - T / p.Tmax) =
            p.pi / p.Tmax * (T - p.Tmax / 2) ^ 2 := by
          field_simp [ne_of_gt hTm]
          ring
        linarith
      have hδTK : 0 ≤ p.delta * T * K := by positivity
      set η := min p.etaT (min p.etaD p.etaK)
      have hηT : η ≤ p.etaT := min_le_left _ _
      have hηD : η ≤ p.etaD := le_trans (min_le_right _ _) (min_le_left _ _)
      have hηK : η ≤ p.etaK := le_trans (min_le_right _ _) (min_le_right _ _)
      have hdec : η * (T + D + K) ≤ p.etaT * T + p.etaD * D + p.etaK * K := by
        nlinarith
      linarith
  · constructor
    · unfold F1_del table1Params; norm_num
    · unfold F2_del table1Params; norm_num

private lemma eqCubic_strictMono_of_pos_coeffs (p : Params) (hP1 : 0 < P1 p) (hP2 : 0 < P2 p)
    {T₁ T₂ : ℝ} (hT1 : 0 < T₁) (hlt : T₁ < T₂) :
    eqCubic p T₁ < eqCubic p T₂ := by
  unfold eqCubic
  have h1 : T₁ ^ 3 < T₂ ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hT1) (by decide)
  have h2 : T₁ ^ 2 < T₂ ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hT1) (by decide)
  nlinarith

private lemma table1_P1 : P1 table1Params = 681352 / 9 := by
  unfold P1 xi1 xi2 Sstar table1Params; norm_num

private lemma table1_P2 : P2 table1Params = 816400 / 9 := by
  unfold P2 xi1 xi2 Sstar table1Params; norm_num

private lemma table1_P3 : P3 table1Params = -130000000 / 9 := by
  unfold P3 xi2 Sstar table1Params; norm_num

theorem solution_positive_equilibrium_cubic_and_table1_sign_audit :
    TargetPositiveEquilibriumCubicAndTable1SignAudit := by
  have hmain : ∀ p : Params, p.Valid →
      (∀ T D K S : ℝ, 0 < T → 0 < D → 0 < K → 0 < S →
        ((F1_ode p T D K S = 0 ∧ F2_ode p T D S = 0 ∧ F3_ode p T D K S = 0 ∧ F4_ode p S = 0) ↔
          (S = Sstar p ∧ D = Dstar p T ∧ K = Kstar p T ∧ eqCubic p T = 0))) ∧
      P3 p < 0 ∧
      (∃ T : ℝ, 0 < T ∧ eqCubic p T = 0) ∧
      (0 < P1 p → 0 < P2 p → ∀ T₁ T₂ : ℝ, 0 < T₁ → 0 < T₂ →
        eqCubic p T₁ = 0 → eqCubic p T₂ = 0 → T₁ = T₂) := by
    intro p hp
    have hρT : 0 < p.rhoT := hp.1
    have hπ : 0 < p.pi := hp.2.2.2.2.1
    have hTm : 0 < p.Tmax := hp.2.2.2.2.2.1
    have hηD : 0 < p.etaD := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hηK : 0 < p.etaK := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hηS : 0 < p.etaS := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hξ1 : 0 < xi1 p := xi1_pos p hp
    have hξ2 : 0 < xi2 p := xi2_pos p hp
    have hP3neg : P3 p < 0 := by
      unfold P3
      have hnum : 0 < p.rhoT * p.etaD * p.Tmax := by positivity
      have hden : 0 < p.pi * xi2 p := by positivity
      have hpos : 0 < p.rhoT * p.etaD * p.Tmax / (p.pi * xi2 p) := div_pos hnum hden
      have hneg : -p.rhoT * p.etaD * p.Tmax / (p.pi * xi2 p) =
          -(p.rhoT * p.etaD * p.Tmax / (p.pi * xi2 p)) := by ring
      linarith
    have hex : ∃ T : ℝ, 0 < T ∧ eqCubic p T = 0 := by
      have hcont : Continuous (eqCubic p) := by
        unfold eqCubic
        fun_prop
      have h0 : eqCubic p 0 < 0 := by
        unfold eqCubic; simpa using hP3neg
      set R : ℝ := max 1 (|P1 p| + |P2 p| + |P3 p| + 1)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hRsum : |P1 p| + |P2 p| + |P3 p| + 1 ≤ R := le_max_right _ _
      have hR_val : 0 < eqCubic p R := by
        unfold eqCubic
        have hP1b : -|P1 p| ≤ P1 p := neg_abs_le _
        have hP2b : -|P2 p| ≤ P2 p := neg_abs_le _
        have hP3b : -|P3 p| ≤ P3 p := neg_abs_le _
        have hR2 : R ≤ R ^ 2 := by nlinarith
        have h1 : |P1 p| * R ^ 2 + |P2 p| * R + |P3 p| ≤ (|P1 p| + |P2 p| + |P3 p|) * R ^ 2 := by
          have : 0 ≤ |P2 p| := abs_nonneg _
          have : 0 ≤ |P3 p| := abs_nonneg _
          nlinarith
        have h2 : (|P1 p| + |P2 p| + |P3 p| + 1) * R ^ 2 ≤ R ^ 3 := by
          have : 0 ≤ R ^ 2 := sq_nonneg R
          nlinarith
        nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (eqCubic p 0) (eqCubic p R) := ⟨le_of_lt h0, le_of_lt hR_val⟩
      obtain ⟨T, hTmem, hTroot⟩ := intermediate_value_Icc (le_of_lt hRpos) hcont.continuousOn hmem
      have hTpos : 0 < T := by
        rcases eq_or_lt_of_le hTmem.1 with hTeq | hTgt
        · exfalso; rw [← hTeq] at hTroot; linarith
        · exact hTgt
      exact ⟨T, hTpos, hTroot⟩
    refine ⟨?_, hP3neg, hex, ?_⟩
    · intro T D K S hT _hD _hK _hS
      have hdenD : 0 < p.etaD + xi2 p * T := by positivity
      have hdenD_ne : p.etaD + xi2 p * T ≠ 0 := ne_of_gt hdenD
      have hπne : p.pi ≠ 0 := ne_of_gt hπ
      have hTmne : p.Tmax ≠ 0 := ne_of_gt hTm
      have hηKne : p.etaK ≠ 0 := ne_of_gt hηK
      have hηSne : p.etaS ≠ 0 := ne_of_gt hηS
      have hξ2ne : xi2 p ≠ 0 := ne_of_gt hξ2
      have hS_iff : F4_ode p S = 0 ↔ S = Sstar p := by
        unfold F4_ode F4_del Sstar
        constructor
        · intro h; field_simp [hηSne]; linarith
        · intro h; rw [h]; field_simp [hηSne]; ring
      have hF1_eq :
          F1_ode p T (Dstar p T) (Kstar p T) (Sstar p) =
            -(p.pi * xi2 p / (p.Tmax * (p.etaD + xi2 p * T))) * eqCubic p T := by
        unfold F1_ode F1_del Dstar Kstar eqCubic P1 P2 P3
        have h1 : p.mu1 * T * (p.rhoD / (p.etaD + xi2 p * T)) / (1 + p.eps1 * Sstar p) =
            xi1 p * T * (p.rhoD / (p.etaD + xi2 p * T)) := by
          unfold xi1; ring
        rw [h1]
        field_simp [hdenD_ne, hπne, hTmne, hηKne, hξ2ne]
        ring
      have hfac_ne : -(p.pi * xi2 p / (p.Tmax * (p.etaD + xi2 p * T))) ≠ 0 := by
        have : 0 < p.pi * xi2 p / (p.Tmax * (p.etaD + xi2 p * T)) := by positivity
        linarith
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have hSeq : S = Sstar p := hS_iff.mp h4
        rw [hSeq] at h1 h2 h3
        have hDeq : D = Dstar p T := by
          unfold F2_ode F2_del at h2
          have h2' : p.rhoD - xi2 p * T * D - p.etaD * D = 0 := by
            unfold xi2
            have : p.mu2 * T * D / (1 + p.eps2 * Sstar p) =
                p.mu2 / (1 + p.eps2 * Sstar p) * T * D := by ring
            linarith
          unfold Dstar
          field_simp [hdenD_ne]
          linarith
        rw [hDeq] at h1 h3
        have hKeq : K = Kstar p T := by
          unfold F3_ode F3_del at h3
          have h3' : p.rhoK + xi1 p * T * Dstar p T + xi2 p * T * Dstar p T - p.etaK * K = 0 := by
            unfold xi1 xi2
            have ha : p.mu1 * T * Dstar p T / (1 + p.eps1 * Sstar p) =
                p.mu1 / (1 + p.eps1 * Sstar p) * T * Dstar p T := by ring
            have hb : p.mu2 * T * Dstar p T / (1 + p.eps2 * Sstar p) =
                p.mu2 / (1 + p.eps2 * Sstar p) * T * Dstar p T := by ring
            linarith
          unfold Dstar at h3'
          unfold Kstar
          field_simp [hηKne, hdenD_ne] at h3' ⊢
          linarith
        rw [hKeq, hF1_eq] at h1
        have hcub : eqCubic p T = 0 := (mul_eq_zero.mp h1).resolve_left hfac_ne
        exact ⟨hSeq, hDeq, hKeq, hcub⟩
      · rintro ⟨hSeq, hDeq, hKeq, hcub⟩
        rw [hSeq, hDeq, hKeq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF1_eq, hcub, mul_zero]
        · unfold F2_ode F2_del Dstar
          have : p.mu2 * T * (p.rhoD / (p.etaD + xi2 p * T)) / (1 + p.eps2 * Sstar p) =
              xi2 p * T * (p.rhoD / (p.etaD + xi2 p * T)) := by
            unfold xi2; ring
          rw [this]
          field_simp [hdenD_ne]
          ring
        · unfold F3_ode F3_del Dstar Kstar
          have ha : p.mu1 * T * (p.rhoD / (p.etaD + xi2 p * T)) / (1 + p.eps1 * Sstar p) =
              xi1 p * T * (p.rhoD / (p.etaD + xi2 p * T)) := by
            unfold xi1; ring
          have hb : p.mu2 * T * (p.rhoD / (p.etaD + xi2 p * T)) / (1 + p.eps2 * Sstar p) =
              xi2 p * T * (p.rhoD / (p.etaD + xi2 p * T)) := by
            unfold xi2; ring
          rw [ha, hb]
          field_simp [hηKne, hdenD_ne]
          ring
        · unfold F4_ode F4_del Sstar
          field_simp [hηSne]
          ring
    · intro hP1 hP2 T₁ T₂ hT1 hT2 hr1 hr2
      rcases lt_trichotomy T₁ T₂ with hlt | heq | hgt
      · exfalso
        have := eqCubic_strictMono_of_pos_coeffs p hP1 hP2 hT1 hlt
        linarith
      · exact heq
      · exfalso
        have := eqCubic_strictMono_of_pos_coeffs p hP1 hP2 hT2 hgt
        linarith
  have ht1Valid : table1Params.Valid := nonvacuous.1
  have h13 : eqCubic table1Params 13 < 0 := by
    unfold eqCubic; rw [table1_P1, table1_P2, table1_P3]; norm_num
  have h14 : 0 < eqCubic table1Params 14 := by
    unfold eqCubic; rw [table1_P1, table1_P2, table1_P3]; norm_num
  have hcont : Continuous (eqCubic table1Params) := by
    unfold eqCubic; fun_prop
  obtain ⟨T0, hT0mem, hT0root⟩ :=
    intermediate_value_Icc (by norm_num : (13 : ℝ) ≤ 14) hcont.continuousOn
      ⟨le_of_lt h13, le_of_lt h14⟩
  have hT0gt13 : 13 < T0 := by
    rcases eq_or_lt_of_le hT0mem.1 with h | h
    · exfalso; rw [← h] at hT0root; linarith
    · exact h
  have hT0lt14 : T0 < 14 := by
    rcases eq_or_lt_of_le hT0mem.2 with h | h
    · exfalso; rw [h] at hT0root; linarith
    · exact h
  have huniq : ∃! T : ℝ, 0 < T ∧ eqCubic table1Params T = 0 := by
    refine ⟨T0, ⟨by linarith, hT0root⟩, ?_⟩
    intro T ⟨hTpos, hTroot⟩
    have hP1pos : 0 < P1 table1Params := by rw [table1_P1]; norm_num
    have hP2pos : 0 < P2 table1Params := by rw [table1_P2]; norm_num
    exact (hmain table1Params ht1Valid).2.2.2 hP1pos hP2pos T T0 hTpos (by linarith) hTroot hT0root
  exact ⟨hmain, ⟨table1_P1, table1_P2, table1_P3, huniq⟩, ⟨T0, hT0gt13, hT0lt14, hT0root⟩⟩

theorem solution_triple_delayed_jacobian_errata_audit :
    TargetTripleDelayedJacobianErrataAudit := by
  intro p hp T D K S hT hD _hK _hS hF1 _hF2 _hF3 hF4
  have hTne : T ≠ 0 := ne_of_gt hT
  have hTm : 0 < p.Tmax := hp.2.2.2.2.2.1
  have hTmne : p.Tmax ≠ 0 := ne_of_gt hTm
  have hμ1 : 0 < p.mu1 := hp.2.2.2.2.2.2.1
  have hμ2 : 0 < p.mu2 := hp.2.2.2.2.2.2.2.1
  have hε1 : 0 < p.eps1 := hp.2.2.2.2.2.2.2.2.1
  have hε2 : 0 < p.eps2 := hp.2.2.2.2.2.2.2.2.2.1
  have hηS : 0 < p.etaS := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSstar : 0 < Sstar p := sstar_pos p hp
  have hSeq : S = Sstar p := by
    unfold F4_ode F4_del at hF4
    unfold Sstar
    field_simp [ne_of_gt hηS]
    linarith
  rw [hSeq] at hF1
  have hξ1 : 0 < xi1 p := xi1_pos p hp
  have hdiag : p.pi - 2 * p.pi * T / p.Tmax - p.delta * K - p.etaT =
      xi1 p * D - (p.rhoT / T + p.pi * T / p.Tmax) := by
    unfold F1_ode F1_del at hF1
    have hsub : p.mu1 * T * D / (1 + p.eps1 * Sstar p) = xi1 p * T * D := by
      unfold xi1; ring
    rw [hsub] at hF1
    field_simp [hTne, hTmne] at hF1 ⊢
    linarith
  have hd1 : 0 < 1 + p.eps1 * Sstar p := by positivity
  have hd2 : 0 < 1 + p.eps2 * Sstar p := by positivity
  have hd1ne : 1 + p.eps1 * Sstar p ≠ 0 := ne_of_gt hd1
  have hd2ne : 1 + p.eps2 * Sstar p ≠ 0 := ne_of_gt hd2
  have hJ0diff : J0_true p T D K 0 0 - J0_pub p T 0 0 = xi1 p * D := by
    simp only [J0_true, J0_pub, Matrix.of_apply, Matrix.cons_val_zero]
    linarith
  have hJ1diff : Jtau1_true p T D 0 0 - Jtau1_pub p T D 0 0 =
      p.mu1 * p.eps1 * Sstar p * D / (1 + p.eps1 * Sstar p) := by
    simp only [Jtau1_true, Jtau1_pub, Matrix.of_apply, Matrix.cons_val_zero]
    unfold xi1
    field_simp [hd1ne]
    ring
  have hJ2diff : Jtau2_true p T D 1 1 - Jtau2_pub p T D 1 1 =
      p.mu2 * p.eps2 * Sstar p * T / (1 + p.eps2 * Sstar p) := by
    simp only [Jtau2_true, Jtau2_pub, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold xi2
    field_simp [hd2ne]
    ring
  have hJode00 : J_ode_true p T D K 0 0 = -(p.rhoT / T + p.pi * T / p.Tmax) := by
    simp only [J_ode_true, Matrix.add_apply, J0_true, Jtau1_true, Jtau2_true,
      Matrix.of_apply, Matrix.cons_val_zero]
    linarith
  have hJpub_ode_diff :
      (J0_pub p T + Jtau1_pub p T D + Jtau2_pub p T D) 0 0 - J_ode_true p T D K 0 0 =
        -p.mu1 * D := by
    rw [hJode00]
    simp only [Matrix.add_apply, J0_pub, Jtau1_pub, Jtau2_pub,
      Matrix.of_apply, Matrix.cons_val_zero]
    ring
  refine ⟨hJ0diff, by rw [hJ0diff]; positivity,
    hJ1diff, by rw [hJ1diff]; positivity,
    hJ2diff, by rw [hJ2diff]; positivity,
    hJode00, hJpub_ode_diff, ?_⟩
  intro lam e1 e2
  refine ⟨by simp [J0_true, Jtau1_true, Jtau2_true],
    by simp [J0_true, Jtau1_true, Jtau2_true],
    by simp [J0_true, Jtau1_true, Jtau2_true],
    by simp [J0_true, Jtau1_true, Jtau2_true]⟩

/- PMC12533905, (1)–(2), (9)–(20) and controls (21)–(24)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12533905.1/PMC12533905.1.xml -/

theorem solution_phase_circle (A B C : ℝ) (ha : 0 < A) :
    (∃ x y : ℝ, x^2+y^2=B ∧ (A-x)^2+y^2=C) ↔ 0 ≤ phaseGap A B C := by
  unfold phaseGap
  constructor
  · rintro ⟨x,y,hb,hc⟩
    rw [← hb, ← hc]
    linarith only [sq_nonneg (2*A*y)]
  · intro h
    let x := (A^2+B-C)/(2*A)
    have hx : 2*A*x = A^2+B-C := by unfold x; field_simp
    have hy : 0 ≤ B-x^2 := by
      rw [← hx] at h
      apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A^2 by positivity)
      linarith only [h]
    refine ⟨x, Real.sqrt (B-x^2), ?_, ?_⟩ <;>
      rw [Real.sq_sqrt hy] <;> linarith

theorem solution_repaired_control (L F U w z : ℝ) (hl : 0 < L)
    (hw : 0 ≤ w) (hu : w ≤ U) (hz : z = max 0 (min U (F/(2*L)))) :
    L*(w-z)^2 ≤ (L*w^2-F*w)-(L*z^2-F*z) := by
  rcases le_total (F/(2*L)) 0 with h | h
  · rw [hz, max_eq_left (le_trans (min_le_right _ _) h)]
    have he := (div_le_iff₀ (show 0 < 2*L by positivity)).mp h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show F ≤ 0 by linarith) hw]
  rcases le_total (F/(2*L)) U with hm | hm
  · rw [hz, min_eq_right hm, max_eq_right h]
    apply le_of_eq
    field_simp
    ring
  · rw [hz, min_eq_left hm, max_eq_right (hw.trans hu)]
    have he := (le_div_iff₀ (show 0 < 2*L by positivity)).mp hm
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu)]

theorem solution_printed_coefficients :
    (2 : ℝ)*3*5 ≠ 2*(3+5)*3*5 ∧
    (max 0 (min 1 ((2 : ℝ)/2))) > 1/2 ∧
    (1 : ℝ)/(1+1*1) ≠ 1/(1+2*1) := by norm_num

theorem solution_phase_normalization (b c w x y : ℝ) (he : x^2+y^2 = 1) :
    (b*x+c*w*y)^2+(b*y-c*w*x)^2 = b^2+c^2*w^2 := by
  linear_combination (b^2+c^2*w^2)*he

theorem solution_phase_errata :
    ((2:ℝ)^3 ≠ 2^2) ∧ ((1:ℝ)^2+3^2*2^2 ≠ 1^2+3) ∧
    ((1:ℝ) - 2*3*2^2 + 3^2*2^4 + 4^2*2^2 ≠ 3^2*2^4+4+1) := by
  norm_num

theorem solution_delayed_sample (g v a b : ℝ) :
    g*(1-v)*b - g*(1-v)*a = g*(1-v)*(b-a) := by ring

theorem solution_delay_time_counterexample :
    ((1:ℝ)-1/4)*2 ≠ (1-1/2)*2 := by norm_num

end BioProblems.Proofs.PsoriasisImmuneDelayAudit
