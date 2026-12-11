import BioProblems.Statements.AdaptiveDBSFeedbackControl

/-!
# Verified Proofs for Chronic Adaptive Deep Brain Stimulation (aDBS) Feedback Control

Machine-checked Lean 4 proofs for Oehrn CR et al. (2024),
*Nature Medicine* 30:3345–3356 (`PMC11826929`):
1. Three-state dual-threshold hysteresis policy (`solution_dual_threshold_hysteresis`).
2. Discrete ramp-rate clamped amplitude update safety invariant, slew bound, and finite-step
   convergence (`solution_ramp_clamped_safety_invariant`).
3. Exact aDBS vs cDBS duty-cycle TEED energy savings, break-even duty cycle, and quadratic
   variance excess (`solution_duty_cycle_energy_savings`).
-/

namespace BioProblems.Proofs.AdaptiveDBSFeedbackControl

open BioProblems.Statements.AdaptiveDBSFeedbackControl

private lemma classify_iff (θ_low θ_high x : ℝ) (hθ : θ_low < θ_high) :
    (classifyBiomarker θ_low θ_high x = DetectorRegion.lowDopamine ↔ x < θ_low) ∧
    (classifyBiomarker θ_low θ_high x = DetectorRegion.noiseBuffer ↔ θ_low ≤ x ∧ x ≤ θ_high) ∧
    (classifyBiomarker θ_low θ_high x = DetectorRegion.highDopamine ↔ θ_high < x) := by
  unfold classifyBiomarker
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · constructor
      · intro h; cases h
      · intro hx; exact (h1 hx).elim
    · constructor
      · intro h; cases h
      · intro hx; exact (h1 hx).elim
  · split_ifs with h1 h2
    · constructor
      · intro h; cases h
      · intro hx; linarith
    · constructor
      · intro h; cases h
      · intro hx; linarith
    · constructor
      · intro _; exact ⟨not_lt.mp h1, not_lt.mp h2⟩
      · intro _; rfl
  · split_ifs with h1 h2
    · constructor
      · intro h; cases h
      · intro hx; linarith
    · exact ⟨fun _ => h2, fun _ => rfl⟩
    · constructor
      · intro h; cases h
      · intro hx; exact (h2 hx).elim

private lemma hysteresisTarget_mem_window (θ_low θ_high I_low I_high I_prev x : ℝ)
    (hlo : I_low ≤ I_prev) (hhi : I_prev ≤ I_high) :
    I_low ≤ hysteresisTarget θ_low θ_high I_low I_high I_prev x ∧
    hysteresisTarget θ_low θ_high I_low I_high I_prev x ≤ I_high := by
  unfold hysteresisTarget classifyBiomarker
  split_ifs <;> exact ⟨by linarith, by linarith⟩

theorem solution_dual_threshold_hysteresis : TargetDualThresholdHysteresis := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ_low θ_high x hθ
    exact classify_iff θ_low θ_high x hθ
  · intro θ_low θ_high I_low I_high I_prev x1 x2 hθ hlo hhi hx
    unfold hysteresisTarget classifyBiomarker
    split_ifs <;> linarith
  · intro θ_low θ_high I_low I_high I_prev x _hθ hlo hhi
    have hmem := hysteresisTarget_mem_window θ_low θ_high I_low I_high I_prev x hlo hhi
    refine ⟨hmem.1, hmem.2, ?_⟩
    unfold hysteresisTarget classifyBiomarker
    split_ifs <;> rfl
  · intro θ_low θ_high I_low I_high hθ _hI
    refine ⟨?_, ?_, ?_⟩
    · intro x hxlo hxhi
      have hmid : classifyBiomarker θ_low θ_high x = DetectorRegion.noiseBuffer :=
        (classify_iff θ_low θ_high x hθ).2.1.mpr ⟨hxlo, hxhi⟩
      unfold hysteresisTarget
      rw [hmid]
      exact ⟨rfl, rfl, rfl⟩
    · intro I_prev η hη
      have hη_bounds := abs_le.mp hη
      have hxlo : θ_low ≤ (θ_low + θ_high) / 2 + η := by linarith
      have hxhi : (θ_low + θ_high) / 2 + η ≤ θ_high := by linarith
      have hmid :
          classifyBiomarker θ_low θ_high ((θ_low + θ_high) / 2 + η) =
            DetectorRegion.noiseBuffer :=
        (classify_iff θ_low θ_high ((θ_low + θ_high) / 2 + η) hθ).2.1.mpr ⟨hxlo, hxhi⟩
      unfold hysteresisTarget
      rw [hmid]
    · intro x1 x2 hx1 hx2
      have h1 : θ_high < x1 := (classify_iff θ_low θ_high x1 hθ).2.2.mp hx1
      have h2 : x2 < θ_low := (classify_iff θ_low θ_high x2 hθ).1.mp hx2
      have hpos : 0 < x1 - x2 := by linarith
      rw [abs_of_pos hpos]
      linarith

private lemma rampUpdate_slew (I_curr I_target r : ℝ) (hr : 0 ≤ r) :
    |rampUpdate I_curr I_target r - I_curr| ≤ r := by
  unfold rampUpdate slewClamp
  have hsub :
      I_curr + max (-r) (min r (I_target - I_curr)) - I_curr =
        max (-r) (min r (I_target - I_curr)) := by ring
  rw [hsub, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma rampUpdate_contraction (I_curr I_target r : ℝ) (hr : 0 ≤ r) :
    |rampUpdate I_curr I_target r - I_target| = max 0 (|I_curr - I_target| - r) := by
  unfold rampUpdate slewClamp
  by_cases h1 : r ≤ I_target - I_curr
  · rw [min_eq_left h1, max_eq_right (by linarith : -r ≤ r)]
    have hneg1 : I_curr + r - I_target ≤ 0 := by linarith
    have hneg2 : I_curr - I_target ≤ 0 := by linarith
    rw [abs_of_nonpos hneg1, abs_of_nonpos hneg2, max_eq_right (by linarith)]
    ring
  · have h1lt : I_target - I_curr < r := lt_of_not_ge h1
    rw [min_eq_right (le_of_lt h1lt)]
    by_cases h2 : I_target - I_curr ≤ -r
    · rw [max_eq_left h2]
      have hpos1 : 0 ≤ I_curr + (-r) - I_target := by linarith
      have hpos2 : 0 ≤ I_curr - I_target := by linarith
      rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2, max_eq_right (by linarith)]
      ring
    · have h2gt : -r < I_target - I_curr := lt_of_not_ge h2
      rw [max_eq_right (le_of_lt h2gt)]
      have hzero : I_curr + (I_target - I_curr) - I_target = 0 := by ring
      have habs : |I_curr - I_target| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hzero, abs_zero, max_eq_left (by linarith)]

private lemma rampUpdate_mem_window (I_low I_high I_curr I_target r : ℝ)
    (hclo : I_low ≤ I_curr) (hchi : I_curr ≤ I_high)
    (htlo : I_low ≤ I_target) (hthi : I_target ≤ I_high) (hr : 0 ≤ r) :
    I_low ≤ rampUpdate I_curr I_target r ∧ rampUpdate I_curr I_target r ≤ I_high := by
  unfold rampUpdate slewClamp
  constructor
  · have hmin : I_low - I_curr ≤ min r (I_target - I_curr) :=
      le_min (by linarith) (by linarith)
    have hmax : I_low - I_curr ≤ max (-r) (min r (I_target - I_curr)) :=
      le_trans hmin (le_max_right _ _)
    linarith
  · have hmax : max (-r) (min r (I_target - I_curr)) ≤ I_high - I_curr :=
      max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
    linarith

private lemma aDBSTrajectory_mem_window (θ_low θ_high I_low I_high r I0 : ℝ) (xs : ℕ → ℝ)
    (hIlo : I_low ≤ I0) (hIhi : I0 ≤ I_high) (hr : 0 ≤ r) :
    ∀ t : ℕ,
      I_low ≤ aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t ∧
      aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t ≤ I_high := by
  intro t
  induction t with
  | zero =>
    exact ⟨hIlo, hIhi⟩
  | succ k ih =>
    change
      I_low ≤ aDBSStep θ_low θ_high I_low I_high r
        (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs k) (xs k) ∧
      aDBSStep θ_low θ_high I_low I_high r
        (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs k) (xs k) ≤ I_high
    unfold aDBSStep
    have ht := hysteresisTarget_mem_window θ_low θ_high I_low I_high
      (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs k) (xs k) ih.1 ih.2
    exact rampUpdate_mem_window I_low I_high _ _ r ih.1 ih.2 ht.1 ht.2 hr

theorem solution_ramp_clamped_safety_invariant : TargetRampClampedSafetyInvariant := by
  refine ⟨?_, ?_, ?_⟩
  · intro I_curr I_target r hr
    exact ⟨rampUpdate_slew I_curr I_target r hr, rampUpdate_contraction I_curr I_target r hr⟩
  · intro θ_low θ_high I_low I_high r I0 xs hθ hIlo hIhi hr t
    dsimp only
    have hmem := aDBSTrajectory_mem_window θ_low θ_high I_low I_high r I0 xs hIlo hIhi hr t
    refine ⟨hmem.1, hmem.2, ?_, ?_⟩
    · change
        |aDBSStep θ_low θ_high I_low I_high r
          (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t) (xs t) -
          aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t| ≤ r
      unfold aDBSStep
      exact rampUpdate_slew _ _ r hr
    · rintro ⟨hxlo, hxhi⟩
      change
        aDBSStep θ_low θ_high I_low I_high r
          (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t) (xs t) =
        aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t
      have hmid : classifyBiomarker θ_low θ_high (xs t) = DetectorRegion.noiseBuffer :=
        (classify_iff θ_low θ_high (xs t) hθ).2.1.mpr ⟨hxlo, hxhi⟩
      unfold aDBSStep hysteresisTarget rampUpdate slewClamp
      rw [hmid, sub_self, min_eq_right hr, max_eq_right (by linarith : -r ≤ 0), add_zero]
  · intro θ_low θ_high I_low I_high r I0 xs hθ hIlo hIhi hr
    constructor
    · intro hlow n
      have hform :
          aDBSTrajectory θ_low θ_high I_low I_high r I0 xs n =
            min I_high (I0 + (n : ℝ) * r) := by
        induction n with
        | zero =>
          change I0 = min I_high (I0 + (0 : ℕ) * r)
          simp [min_eq_right hIhi]
        | succ k ih =>
          change
            aDBSStep θ_low θ_high I_low I_high r
              (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs k) (xs k) =
            min I_high (I0 + ((k + 1 : ℕ) : ℝ) * r)
          have hcls : classifyBiomarker θ_low θ_high (xs k) = DetectorRegion.lowDopamine :=
            (classify_iff θ_low θ_high (xs k) hθ).1.mpr (hlow k)
          unfold aDBSStep hysteresisTarget rampUpdate slewClamp
          rw [hcls, ih]
          set y : ℝ := min I_high (I0 + (k : ℝ) * r)
          have hy_le : y ≤ I_high := min_le_left _ _
          have hmin_nonneg : 0 ≤ min r (I_high - y) := le_min hr (by linarith)
          rw [max_eq_right (by linarith : -r ≤ min r (I_high - y))]
          have hstep : y + min r (I_high - y) = min I_high (y + r) := by
            rcases le_total r (I_high - y) with hle | hle
            · rw [min_eq_left hle, min_eq_right (by linarith)]
            · rw [min_eq_right hle, min_eq_left (by linarith)]
              ring
          rw [hstep]
          have hcast : I0 + ((k + 1 : ℕ) : ℝ) * r = (I0 + (k : ℝ) * r) + r := by
            push_cast; ring
          rw [hcast]
          dsimp only [y]
          rcases le_total I_high (I0 + (k : ℝ) * r) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (by linarith : I_high ≤ I_high + r),
                min_eq_left (by linarith : I_high ≤ I0 + (k : ℝ) * r + r)]
          · rw [min_eq_right h1]
      refine ⟨hform, ?_⟩
      rw [hform, min_eq_left_iff]
      constructor <;> intro h <;> linarith
    · intro hhigh n
      have hform :
          aDBSTrajectory θ_low θ_high I_low I_high r I0 xs n =
            max I_low (I0 - (n : ℝ) * r) := by
        induction n with
        | zero =>
          change I0 = max I_low (I0 - (0 : ℕ) * r)
          simp [max_eq_right hIlo]
        | succ k ih =>
          change
            aDBSStep θ_low θ_high I_low I_high r
              (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs k) (xs k) =
            max I_low (I0 - ((k + 1 : ℕ) : ℝ) * r)
          have hcls : classifyBiomarker θ_low θ_high (xs k) = DetectorRegion.highDopamine :=
            (classify_iff θ_low θ_high (xs k) hθ).2.2.mpr (hhigh k)
          unfold aDBSStep hysteresisTarget rampUpdate slewClamp
          rw [hcls, ih]
          set y : ℝ := max I_low (I0 - (k : ℝ) * r)
          have hy_ge : I_low ≤ y := le_max_left _ _
          have hle_r : I_low - y ≤ r := by linarith
          rw [min_eq_right hle_r]
          have hstep : y + max (-r) (I_low - y) = max I_low (y - r) := by
            rcases le_total (-r) (I_low - y) with hle | hle
            · rw [max_eq_right hle, max_eq_left (by linarith)]
              ring
            · rw [max_eq_left hle, max_eq_right (by linarith)]
              ring
          rw [hstep]
          have hcast : I0 - ((k + 1 : ℕ) : ℝ) * r = (I0 - (k : ℝ) * r) - r := by
            push_cast; ring
          rw [hcast]
          dsimp only [y]
          rcases le_total I_low (I0 - (k : ℝ) * r) with h1 | h1
          · rw [max_eq_right h1]
          · rw [max_eq_left h1, max_eq_left (by linarith : I_low - r ≤ I_low),
                max_eq_left (by linarith : I0 - (k : ℝ) * r - r ≤ I_low)]
      refine ⟨hform, ?_⟩
      rw [hform, max_eq_left_iff]
      constructor <;> intro h <;> linarith

private lemma energySavings_closed (f pw R I_c I_low I_high p : ℝ)
    (hf : 0 < f) (hpw : 0 < pw) (hR : 0 < R) (hIc : 0 < I_c) :
    energySavings f pw R I_c I_low I_high p =
      1 - (p * I_high ^ 2 + (1 - p) * I_low ^ 2) / I_c ^ 2 := by
  unfold energySavings teedADBS teedConst
  have hf0 : f ≠ 0 := ne_of_gt hf
  have hpw0 : pw ≠ 0 := ne_of_gt hpw
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hIc0 : I_c ≠ 0 := ne_of_gt hIc
  field_simp [hf0, hpw0, hR0, hIc0]

private lemma energySavings_linear_breakEven (f pw R I_c I_low I_high p : ℝ)
    (hf : 0 < f) (hpw : 0 < pw) (hR : 0 < R)
    (hlo : 0 ≤ I_low) (hloIc : I_low < I_c) (hIcHi : I_c < I_high) :
    energySavings f pw R I_c I_low I_high p =
      ((I_high ^ 2 - I_low ^ 2) / I_c ^ 2) * (breakEvenDuty I_c I_low I_high - p) := by
  rw [energySavings_closed f pw R I_c I_low I_high p hf hpw hR (by linarith)]
  unfold breakEvenDuty
  have hIc0 : I_c ≠ 0 := ne_of_gt (by linarith)
  have hdenom : I_high ^ 2 - I_low ^ 2 ≠ 0 := by nlinarith
  field_simp [hIc0, hdenom]
  ring

theorem solution_duty_cycle_energy_savings : TargetDutyCycleEnergySavings := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f pw R I_c I_low I_high p hf hpw hR hIc
    exact energySavings_closed f pw R I_c I_low I_high p hf hpw hR hIc
  · intro f pw R I_c I_low p hf hpw hR hlo hloIc hIc hp0 hp1
    have hIc0 : I_c ≠ 0 := ne_of_gt hIc
    have hclosed := energySavings_closed f pw R I_c I_low I_c p hf hpw hR hIc
    have hform : energySavings f pw R I_c I_low I_c p = (1 - p) * (1 - I_low ^ 2 / I_c ^ 2) := by
      rw [hclosed]
      field_simp [hIc0]
      ring
    refine ⟨hform, ?_, ?_⟩
    · rw [hform]
      have h1p : 0 ≤ 1 - p := by linarith
      have hsq : I_low ^ 2 ≤ I_c ^ 2 := by nlinarith
      have hrat : I_low ^ 2 / I_c ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hsq
      exact mul_nonneg h1p (by linarith)
    · rw [energySavings_closed f pw R I_c 0 I_c p hf hpw hR hIc]
      field_simp [hIc0]
      ring
  · intro f pw R I_c I_low I_high hf hpw hR hlo hloIc hIcHi
    have hIc_pos : 0 < I_c := by linarith
    have hdiff_pos : 0 < I_high - I_low := by linarith
    have hsq_num_pos : 0 < I_c ^ 2 - I_low ^ 2 := by nlinarith
    have hsq_den_pos : 0 < I_high ^ 2 - I_low ^ 2 := by nlinarith
    have hK_pos : 0 < (I_high ^ 2 - I_low ^ 2) / I_c ^ 2 := div_pos hsq_den_pos (by positivity)
    have hpstar_pos : 0 < breakEvenDuty I_c I_low I_high := by
      unfold breakEvenDuty
      exact div_pos hsq_num_pos hsq_den_pos
    have hpstar_lt_pmean : breakEvenDuty I_c I_low I_high < meanMatchDuty I_c I_low I_high := by
      unfold breakEvenDuty meanMatchDuty
      rw [div_lt_div_iff₀ hsq_den_pos hdiff_pos]
      have hgap :
          (I_c - I_low) * (I_high ^ 2 - I_low ^ 2) - (I_c ^ 2 - I_low ^ 2) * (I_high - I_low) =
            (I_c - I_low) * (I_high - I_low) * (I_high - I_c) := by ring
      have hpos : 0 < (I_c - I_low) * (I_high - I_low) * (I_high - I_c) :=
        mul_pos (mul_pos (by linarith) hdiff_pos) (by linarith)
      linarith
    have hpmean_lt_one : meanMatchDuty I_c I_low I_high < 1 := by
      unfold meanMatchDuty
      rw [div_lt_one hdiff_pos]
      linarith
    refine ⟨hpstar_pos, hpstar_lt_pmean, hpmean_lt_one, ?_, ?_, ?_⟩
    · intro p
      have hlin := energySavings_linear_breakEven f pw R I_c I_low I_high p hf hpw hR hlo hloIc hIcHi
      rw [hlin]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hpos
          have hsub : 0 < breakEvenDuty I_c I_low I_high - p :=
            pos_of_mul_pos_right hpos (le_of_lt hK_pos)
          linarith
        · intro hlt
          exact mul_pos hK_pos (by linarith)
      · constructor
        · intro h0
          rcases mul_eq_zero.mp h0 with hK0 | hsub0
          · linarith
          · linarith
        · intro heq
          rw [heq, sub_self, mul_zero]
      · constructor
        · intro hneg
          have hsub : breakEvenDuty I_c I_low I_high - p < 0 := by
            by_contra hge
            have hge' : 0 ≤ breakEvenDuty I_c I_low I_high - p := not_lt.mp hge
            have := mul_nonneg (le_of_lt hK_pos) hge'
            linarith
          linarith
        · intro hlt
          exact mul_neg_of_pos_of_neg hK_pos (by linarith)
    · intro p1 p2 hp12
      rw [energySavings_linear_breakEven f pw R I_c I_low I_high p1 hf hpw hR hlo hloIc hIcHi,
          energySavings_linear_breakEven f pw R I_c I_low I_high p2 hf hpw hR hlo hloIc hIcHi]
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hK_pos)
    · intro p hp0 hp1
      rw [energySavings_closed f pw R I_c I_low I_high p hf hpw hR hIc_pos]
      have hIc2_pos : 0 < I_c ^ 2 := by positivity
      constructor
      · have hle : p * I_high ^ 2 + (1 - p) * I_low ^ 2 ≤ I_high ^ 2 := by nlinarith
        have hdiv : (p * I_high ^ 2 + (1 - p) * I_low ^ 2) / I_c ^ 2 ≤ I_high ^ 2 / I_c ^ 2 :=
          div_le_div_of_nonneg_right hle (le_of_lt hIc2_pos)
        linarith
      · have hle : I_low ^ 2 ≤ p * I_high ^ 2 + (1 - p) * I_low ^ 2 := by nlinarith
        have hdiv : I_low ^ 2 / I_c ^ 2 ≤ (p * I_high ^ 2 + (1 - p) * I_low ^ 2) / I_c ^ 2 :=
          div_le_div_of_nonneg_right hle (le_of_lt hIc2_pos)
        linarith
  · intro f pw R I_low I_high p
    unfold teedADBS teedConst meanAmp
    ring
  · intro f pw R I_c I_low I_high p hf hpw hR hlo hloIc hIcHi hp_gt hp_lt
    have hIc_pos : 0 < I_c := by linarith
    have hdiff_pos : 0 < I_high - I_low := by linarith
    have hsq_den_pos : 0 < I_high ^ 2 - I_low ^ 2 := by nlinarith
    constructor
    · unfold meanAmp
      unfold meanMatchDuty at hp_lt
      have hmul : p * (I_high - I_low) < I_c - I_low := (lt_div_iff₀ hdiff_pos).mp hp_lt
      linarith
    · have hlin :=
        energySavings_linear_breakEven f pw R I_c I_low I_high p hf hpw hR hlo hloIc hIcHi
      have hK_pos : 0 < (I_high ^ 2 - I_low ^ 2) / I_c ^ 2 := div_pos hsq_den_pos (by positivity)
      have hsav_neg : energySavings f pw R I_c I_low I_high p < 0 := by
        rw [hlin]
        exact mul_neg_of_pos_of_neg hK_pos (by linarith)
      unfold energySavings at hsav_neg
      have hteed_pos : 0 < teedConst f pw R I_c := by
        unfold teedConst
        positivity
      have hnum_neg : teedConst f pw R I_c - teedADBS f pw R I_low I_high p < 0 := by
        by_contra hge
        have hge' : 0 ≤ teedConst f pw R I_c - teedADBS f pw R I_low I_high p := not_lt.mp hge
        have := div_nonneg hge' (le_of_lt hteed_pos)
        linarith
      linarith

end BioProblems.Proofs.AdaptiveDBSFeedbackControl
