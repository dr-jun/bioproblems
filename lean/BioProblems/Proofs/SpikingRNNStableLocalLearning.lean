import BioProblems.Statements.SpikingRNNStableLocalLearning

/-!
# Proofs for Predicting Non-Linear Dynamics by Stable Local Learning in a Recurrent Spiking Neural Network

Complete machine-checked Lean 4 proofs for Aditya Gilra and Wulfram Gerstner (2017),
*eLife* 6:e28295 (DOI:10.7554/eLife.28295), arXiv:1702.06463.
-/

namespace BioProblems.SpikingRNNStableLocalLearning

/-- Helper: 1/10 < log 2, used for the L388 concrete paper-parameter counterexample. -/
private lemma one_tenth_lt_log_two : (1 / 10 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have hpow : (Real.exp (1 / 10)) ^ (10 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h1 : (10 : ℕ) * (1 / 10 : ℝ) = 1 := by norm_num
    rw [h1]
    have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num : (0 : ℝ) ≤ 2) hpow

/-- Helper: first-principles L2 Barbalat lemma on [0, infinity).
    If f is differentiable on [0, infinity) with uniformly bounded derivative |f'(t)| <= M
    and uniformly bounded L2 integral integral_0^T f(s)^2 ds <= C, then f(t) -> 0 as t -> infinity. -/
private lemma barbalat_L2 (f f' : ℝ → ℝ) (M C : ℝ) (hM : 0 < M)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hbdd_deriv : ∀ t : ℝ, 0 ≤ t → |f' t| ≤ M)
    (hbdd_int : ∀ T : ℝ, 0 ≤ T → ∫ s in (0 : ℝ)..T, (f s) ^ 2 ≤ C) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hsq_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s => (f s) ^ 2) MeasureTheory.volume a b := by
    intro a b ha hab
    exact ((hcont.pow 2).mono (fun s hs => le_trans ha hs.1)).intervalIntegrable_of_Icc hab
  let I : ℝ → ℝ := fun x => if 0 ≤ x then ∫ s in (0 : ℝ)..x, (f s) ^ 2 else 0
  have hI_nonneg : ∀ x : ℝ, 0 ≤ I x := by
    intro x
    dsimp only [I]
    split_ifs with hx
    · exact intervalIntegral.integral_nonneg hx (fun s _ => sq_nonneg (f s))
    · exact le_rfl
  have hI_mono : Monotone I := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      dsimp only [I]
      rw [if_pos hx, if_pos hy]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hsq_int 0 x le_rfl hx) (hsq_int x y hx hxy)
      have hseg : 0 ≤ ∫ s in x..y, (f s) ^ 2 :=
        intervalIntegral.integral_nonneg hxy (fun s _ => sq_nonneg (f s))
      linarith
    · dsimp only [I]
      rw [if_neg hx]
      exact hI_nonneg y
  have hI_bdd : BddAbove (Set.range I) := by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only [I]
    split_ifs with hx
    · exact le_trans (hbdd_int x hx) (le_max_left C 0)
    · exact le_max_right C 0
  set L : ℝ := ⨆ x : ℝ, I x
  have hI_tend : Filter.Tendsto I Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hI_mono hI_bdd
  have hI_le_L : ∀ x : ℝ, I x ≤ L := fun x => le_ciSup hI_bdd x
  have hcube : ∀ t : ℝ, 0 ≤ t → |f t| ^ 3 ≤ 8 * M * (L - I t) := by
    intro t ht
    set δ : ℝ := |f t| / (2 * M)
    have hδ : 0 ≤ δ := div_nonneg (abs_nonneg _) (by linarith)
    have hlower : ∀ s ∈ Set.Icc t (t + δ), (f t) ^ 2 / 4 ≤ (f s) ^ 2 := by
      intro s hs
      have hdiff : |f s - f t| ≤ |f t| / 2 := by
        rcases eq_or_lt_of_le hs.1 with rfl | hts
        · simp only [sub_self, abs_zero]
          linarith [abs_nonneg (f t)]
        · have hsub_cc : Set.Icc t s ⊆ Set.Ici 0 := fun u hu => le_trans ht hu.1
          have hsub_oo : ∀ x ∈ Set.Ioo t s, HasDerivAt f (f' x) x :=
            fun x hx => hderiv x (le_trans ht (le_of_lt hx.1))
          obtain ⟨c, hc, hslope⟩ :=
            exists_hasDerivAt_eq_slope f f' hts (hcont.mono hsub_cc) hsub_oo
          have hst_pos : 0 < s - t := sub_pos.mpr hts
          have hfs : f s - f t = f' c * (s - t) := by
            rw [hslope, div_mul_cancel₀ _ (ne_of_gt hst_pos)]
          have hc0 : 0 ≤ c := le_trans ht (le_of_lt hc.1)
          calc |f s - f t|
              = |f' c| * |s - t| := by rw [hfs, abs_mul]
            _ = |f' c| * (s - t) := by rw [abs_of_pos hst_pos]
            _ ≤ M * δ := by
                have h1 : |f' c| ≤ M := hbdd_deriv c hc0
                have h2 : s - t ≤ δ := by linarith [hs.2]
                nlinarith [abs_nonneg (f' c)]
            _ = |f t| / 2 := by
                dsimp only [δ]
                field_simp [ne_of_gt hM]
      have habs_s : |f t| / 2 ≤ |f s| := by
        have htri := abs_sub_abs_le_abs_sub (f t) (f s)
        rw [abs_sub_comm] at htri
        linarith
      have hsq_s : (|f t| / 2) ^ 2 ≤ |f s| ^ 2 :=
        pow_le_pow_left₀ (by linarith [abs_nonneg (f t)]) habs_s 2
      rw [sq_abs] at hsq_s
      have hsq_t : (|f t| / 2) ^ 2 = (f t) ^ 2 / 4 := by
        rw [div_pow, sq_abs]; norm_num
      linarith
    have hint_le : ∫ _ in t..(t + δ), ((f t) ^ 2 / 4) ≤ ∫ s in t..(t + δ), (f s) ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hsq_int t (t + δ) ht (by linarith)) hlower
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hsq_int 0 t le_rfl ht) (hsq_int t (t + δ) ht (by linarith))
    have hIt : I t = ∫ s in (0 : ℝ)..t, (f s) ^ 2 := by
      dsimp only [I]; rw [if_pos ht]
    have hItδ : I (t + δ) = ∫ s in (0 : ℝ)..(t + δ), (f s) ^ 2 := by
      dsimp only [I]; rw [if_pos (by linarith)]
    have hseg_le : ∫ s in t..(t + δ), (f s) ^ 2 ≤ L - I t := by
      linarith [hI_le_L (t + δ)]
    have hprod : (t + δ - t) * ((f t) ^ 2 / 4) = |f t| ^ 3 / (8 * M) := by
      have hsq_ft : (f t) ^ 2 = |f t| ^ 2 := (sq_abs (f t)).symm
      dsimp only [δ]
      rw [hsq_ft]
      field_simp [ne_of_gt hM]
      ring
    have hfrac : |f t| ^ 3 / (8 * M) ≤ L - I t := by linarith
    have h8M : 0 < 8 * M := by linarith
    exact (div_le_iff₀ h8M).mp hfrac |>.trans_eq (mul_comm _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Filter.Tendsto (fun t : ℝ => 8 * M * (L - I t)) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun t : ℝ => L - I t) Filter.atTop (nhds (L - L)) :=
      tendsto_const_nhds.sub hI_tend
    have hmul := hsub.const_mul (8 * M)
    simpa only [sub_self, mul_zero] using hmul
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨T0, hT0⟩ := hlim (ε ^ 3) (pow_pos hε 3)
  refine ⟨max T0 0, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans (le_max_right T0 0) ht
  have htT0 : T0 ≤ t := le_trans (le_max_left T0 0) ht
  have hlt_pow : 8 * M * (L - I t) < ε ^ 3 := by
    have hd := hT0 t htT0
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have hft_pow : |f t| ^ 3 < ε ^ 3 := lt_of_le_of_lt (hcube t ht0) hlt_pow
  rw [Real.dist_eq, sub_zero]
  exact lt_of_pow_lt_pow_left₀ 3 (le_of_lt hε) hft_pow

theorem solution_lif_rate_synaptic_filter_and_L388_erratum :
    StatementLIFRateAndSynapticFilter := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Synaptic exponential filter ODE and normalization (L360, L561, L767)
    intro tauS htauS
    have htauS_ne : tauS ≠ 0 := ne_of_gt htauS
    have hderiv_anti : ∀ t : ℝ, HasDerivAt (fun s => -Real.exp (-s / tauS)) (synapticKernel tauS t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -s / tauS) (-1 / tauS) t := by
        simpa using (hasDerivAt_id t).neg.div_const tauS
      have h2 := (h1.exp).neg
      exact h2.congr_deriv (by unfold synapticKernel; field_simp [htauS_ne])
    have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, synapticKernel tauS t = 1 - Real.exp (-T / tauS) := by
      intro T
      have hcont : Continuous (synapticKernel tauS) := by
        unfold synapticKernel
        exact (Real.continuous_exp.comp (continuous_neg.div_const tauS)).div_const tauS
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv_anti x)
        (hcont.intervalIntegrable 0 T)]
      simp only [neg_zero, zero_div, Real.exp_zero]
      ring
    refine ⟨?_, hint, ?_⟩
    · intro t
      refine ⟨by unfold synapticKernel; exact div_pos (Real.exp_pos _) htauS, ?_⟩
      unfold synapticKernel
      have h1 : HasDerivAt (fun s : ℝ => -s / tauS) (-1 / tauS) t := by
        simpa using (hasDerivAt_id t).neg.div_const tauS
      have h2 := (h1.exp).div_const tauS
      exact h2.congr_deriv (by ring)
    · simp_rw [hint]
      have hdiv : Filter.Tendsto (fun T : ℝ => T / tauS) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_div_const htauS
      have hneg : Filter.Tendsto (fun T : ℝ => -T / tauS) Filter.atTop Filter.atBot := by
        have h := Filter.tendsto_neg_atTop_atBot.comp hdiv
        simpa only [Function.comp_def, neg_div] using h
      have hexp : Filter.Tendsto (fun T : ℝ => Real.exp (-T / tauS)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  · -- Part 2: Exact LIF voltage ODE, first-passage time, and static rate (L360)
    intro tauR tauM z htauR htauM hz
    have htauM_ne : tauM ≠ 0 := ne_of_gt htauM
    have hz_pos : 0 < z := by linarith
    have hz_ne : z ≠ 0 := ne_of_gt hz_pos
    have harg_pos : 0 < 1 - 1 / z := by
      have : 1 / z < 1 := (div_lt_one hz_pos).mpr hz
      linarith
    have harg_lt : 1 - 1 / z < 1 := by
      have : 0 < 1 / z := div_pos one_pos hz_pos
      linarith
    have hlog_neg : Real.log (1 - 1 / z) < 0 := Real.log_neg harg_pos harg_lt
    have hisi_pos : 0 < -tauM * Real.log (1 - 1 / z) := by nlinarith
    have hden_pos : 0 < tauR - tauM * Real.log (1 - 1 / z) := by nlinarith
    have hlog_inv : -Real.log (1 - 1 / z) = Real.log (z / (z - 1)) := by
      rw [← Real.log_inv]
      congr 1
      have hz1 : z - 1 ≠ 0 := by linarith
      field_simp [hz_ne, hz1]
    refine ⟨?_, ?_, ?_, hisi_pos, ?_, ?_, ?_⟩
    · intro t
      unfold lifVoltage
      have h1 : HasDerivAt (fun s : ℝ => -s / tauM) (-1 / tauM) t := by
        simpa using (hasDerivAt_id t).neg.div_const tauM
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul z
      exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp only [Pi.sub_apply])).congr_deriv (by ring)
    · unfold lifVoltage
      simp only [neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero]
    · unfold lifVoltage
      have hdiv : -(-tauM * Real.log (1 - 1 / z)) / tauM = Real.log (1 - 1 / z) := by
        field_simp [htauM_ne]
      rw [hdiv, Real.exp_log harg_pos]
      field_simp [hz_ne]
      ring
    · unfold lifRateTrue
      have : tauR - tauM * Real.log (1 - 1 / z) = tauR + tauM * Real.log (z / (z - 1)) := by
        rw [← hlog_inv]; ring
      rw [this]
    · unfold lifRateTrue
      exact div_pos one_pos hden_pos
    · unfold lifRateTrue
      have hlt : tauR < tauR - tauM * Real.log (1 - 1 / z) := by nlinarith
      exact one_div_lt_one_div_of_lt htauR hlt
  · -- Part 3: Strict monotonicity of lifRateTrue for z > 1
    intro tauR tauM z1 z2 htauR htauM hz1 hz12
    have hz1_pos : 0 < z1 := by linarith
    have hz2_pos : 0 < z2 := by linarith
    have h1_pos : 0 < 1 - 1 / z1 := by
      have : 1 / z1 < 1 := (div_lt_one hz1_pos).mpr hz1
      linarith
    have h2_lt : 1 - 1 / z2 < 1 := by
      have : 0 < 1 / z2 := div_pos one_pos hz2_pos
      linarith
    have h12 : 1 - 1 / z1 < 1 - 1 / z2 := by
      have : 1 / z2 < 1 / z1 := one_div_lt_one_div_of_lt hz1_pos hz12
      linarith
    have hlog_lt : Real.log (1 - 1 / z1) < Real.log (1 - 1 / z2) :=
      Real.log_lt_log h1_pos h12
    have hlog2_neg : Real.log (1 - 1 / z2) < 0 := Real.log_neg (lt_trans h1_pos h12) h2_lt
    have hden2_pos : 0 < tauR - tauM * Real.log (1 - 1 / z2) := by nlinarith
    have hden_lt : tauR - tauM * Real.log (1 - 1 / z2) < tauR - tauM * Real.log (1 - 1 / z1) := by
      nlinarith
    unfold lifRateTrue
    exact one_div_lt_one_div_of_lt hden2_pos hden_lt
  · -- Part 4: Formal refutation of verbatim L388 sign erratum
    intro tauR tauM htauR htauM
    have htauM_ne : tauM ≠ 0 := ne_of_gt htauM
    have hexp_pos : 0 < Real.exp (-tauR / tauM) := Real.exp_pos _
    have hexp_lt1 : Real.exp (-tauR / tauM) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr htauR) htauM)
    have hone_sub_pos : 0 < 1 - Real.exp (-tauR / tauM) := by linarith
    have hpole_gt1 : 1 < lifPrintedPole tauR tauM := by
      unfold lifPrintedPole
      exact (one_lt_div hone_sub_pos).mpr (by linarith)
    have hpole_arg : 1 - 1 / lifPrintedPole tauR tauM = Real.exp (-tauR / tauM) := by
      unfold lifPrintedPole
      have hne : 1 - Real.exp (-tauR / tauM) ≠ 0 := ne_of_gt hone_sub_pos
      field_simp [hne]
      ring
    have hpole_zero : tauR + tauM * Real.log (1 - 1 / lifPrintedPole tauR tauM) = 0 := by
      rw [hpole_arg, Real.log_exp]
      field_simp [htauM_ne]
      ring
    refine ⟨hpole_gt1, hpole_zero, ?_, ?_, ?_⟩
    · intro z hz hEq
      have hz_pos : 0 < z := by linarith
      have harg_pos : 0 < 1 - 1 / z := by
        have : 1 / z < 1 := (div_lt_one hz_pos).mpr hz
        linarith
      have harg_lt : 1 - 1 / z < 1 := by
        have : 0 < 1 / z := div_pos one_pos hz_pos
        linarith
      have hlog_neg : Real.log (1 - 1 / z) < 0 := Real.log_neg harg_pos harg_lt
      have hden_true_pos : 0 < tauR - tauM * Real.log (1 - 1 / z) := by nlinarith
      unfold lifRatePrintedL388 lifRateTrue at hEq
      by_cases hden_pr : tauR + tauM * Real.log (1 - 1 / z) = 0
      · rw [hden_pr, div_zero] at hEq
        linarith [div_pos one_pos hden_true_pos]
      · have hinv : tauR + tauM * Real.log (1 - 1 / z) = tauR - tauM * Real.log (1 - 1 / z) := by
          simpa only [one_div, inv_inj] using hEq
        nlinarith
    · intro z hz hz_lt
      have hz_pos : 0 < z := by linarith
      have harg_pos : 0 < 1 - 1 / z := by
        have : 1 / z < 1 := (div_lt_one hz_pos).mpr hz
        linarith
      have harg_lt_pole : 1 - 1 / z < 1 - 1 / lifPrintedPole tauR tauM := by
        have : 1 / lifPrintedPole tauR tauM < 1 / z := one_div_lt_one_div_of_lt hz_pos hz_lt
        linarith
      have hlog_lt : Real.log (1 - 1 / z) < Real.log (1 - 1 / lifPrintedPole tauR tauM) :=
        Real.log_lt_log harg_pos harg_lt_pole
      have hden_neg : tauR + tauM * Real.log (1 - 1 / z) < 0 := by nlinarith [hpole_zero]
      unfold lifRatePrintedL388
      exact div_neg_of_pos_of_neg one_pos hden_neg
    · intro z hz_gt
      have hz_pos : 0 < z := lt_trans (by linarith) hz_gt
      have hpole_pos : 0 < lifPrintedPole tauR tauM := by linarith
      have harg_gt_pole : 1 - 1 / lifPrintedPole tauR tauM < 1 - 1 / z := by
        have : 1 / z < 1 / lifPrintedPole tauR tauM := one_div_lt_one_div_of_lt hpole_pos hz_gt
        linarith
      have harg_lt1 : 1 - 1 / z < 1 := by
        have : 0 < 1 / z := div_pos one_pos hz_pos
        linarith
      have hpole_arg_pos : 0 < 1 - 1 / lifPrintedPole tauR tauM := by
        rw [hpole_arg]; exact hexp_pos
      have hlog_gt : Real.log (1 - 1 / lifPrintedPole tauR tauM) < Real.log (1 - 1 / z) :=
        Real.log_lt_log hpole_arg_pos harg_gt_pole
      have hlog_neg : Real.log (1 - 1 / z) < 0 :=
        Real.log_neg (lt_trans hpole_arg_pos harg_gt_pole) harg_lt1
      have hden_pos : 0 < tauR + tauM * Real.log (1 - 1 / z) := by nlinarith [hpole_zero]
      have hden_lt : tauR + tauM * Real.log (1 - 1 / z) < tauR := by nlinarith
      unfold lifRatePrintedL388
      exact one_div_lt_one_div_of_lt hden_pos hden_lt
  · -- Part 5: Concrete paper-parameter witness (tau_r = 2 ms, tau_m = 20 ms, z = 2)
    have hlog_half : Real.log (1 - 1 / (2 : ℝ)) = -Real.log 2 := by
      have h : (1 - 1 / (2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
      rw [h, Real.log_inv]
    have hlog2 : (1 / 10 : ℝ) < Real.log 2 := one_tenth_lt_log_two
    constructor
    · unfold lifRatePrintedL388
      rw [hlog_half]
      exact div_neg_of_pos_of_neg one_pos (by linarith)
    · unfold lifRateTrue
      rw [hlog_half]
      exact div_pos one_pos (by linarith)

theorem solution_autoencoder_equivalence_and_fast_fixed_point :
    StatementAutoencoderEquivalenceAndFastFixedPoint := by
  have hdecomp : ∀ (P N Nd : ℕ) (E : Fin N → Fin Nd → ℝ) (r : Fin P → Fin Nd → ℝ),
      compressiveLoss E r =
        (∑ p : Fin P, ∑ β : Fin Nd, (∑ j : Fin N, (E j β) ^ 2) * (r p β) ^ 2) +
        (∑ p : Fin P, ∑ β : Fin Nd, ∑ γ ∈ Finset.univ.erase β,
          (∑ j : Fin N, E j β * E j γ) * r p β * r p γ) := by
    intro P N Nd E r
    unfold compressiveLoss
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hinner : ∀ j : Fin N,
        (∑ β : Fin Nd, E j β * r p β) ^ 2 =
          (∑ β : Fin Nd, (E j β) ^ 2 * (r p β) ^ 2) +
          (∑ β : Fin Nd, ∑ γ ∈ Finset.univ.erase β, E j β * E j γ * r p β * r p γ) := by
      intro j
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ β)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun γ _ => ?_; ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
  refine ⟨hdecomp, ?_, ?_, ?_, ?_⟩
  · -- Scaled-orthogonal encoder equivalence L' = c * L (L404-L410)
    intro P N Nd c E r horth
    rw [hdecomp P N Nd E r]
    have hdiag : ∀ β : Fin Nd, ∑ j : Fin N, (E j β) ^ 2 = c := by
      intro β
      have h := horth β β
      simp only [ite_true] at h
      simpa only [sq] using h
    have hoff : ∀ (β : Fin Nd) (γ : Fin Nd), γ ∈ Finset.univ.erase β →
        ∑ j : Fin N, E j β * E j γ = 0 := by
      intro β γ hγ
      have hne : β ≠ γ := (Finset.ne_of_mem_erase hγ).symm
      simpa only [hne, ite_false] using horth β γ
    have hzero :
        (∑ p : Fin P, ∑ β : Fin Nd, ∑ γ ∈ Finset.univ.erase β,
          (∑ j : Fin N, E j β * E j γ) * r p β * r p γ) = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun β _ =>
        Finset.sum_eq_zero fun γ hγ => ?_
      rw [hoff β γ hγ, zero_mul, zero_mul]
    rw [hzero, add_zero]
    unfold expansiveLoss
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hdiag β]
  · -- Momentary fixed point equivalence (L624-L627)
    intro k yStar drive yDag hk
    have hk1 : k + 1 ≠ 0 := by linarith
    unfold fastFixedPoint
    constructor
    · intro h
      have h1 : (k + 1) * yDag = k * yStar + drive := by linarith
      field_simp [hk1]
      linarith
    · intro h
      rw [h]
      field_simp [hk1]
      ring
  · -- Tracking error identity and uniform bound including noisy decoder gain k(1+xi) (L297, L629)
    intro k xi yStar drive B1 Mx hk hxi hdrive hyStar
    set kEff := k * (1 + xi)
    have hkEff_pos : 0 < kEff := mul_pos hk (by linarith)
    have hk1_pos : 0 < kEff + 1 := by linarith
    have hk1_ne : kEff + 1 ≠ 0 := ne_of_gt hk1_pos
    have hdiff : fastFixedPoint kEff yStar drive - yStar = (drive - yStar) / (kEff + 1) := by
      unfold fastFixedPoint
      field_simp [hk1_ne]
      ring
    have habs : |fastFixedPoint kEff yStar drive - yStar| = |drive - yStar| / (kEff + 1) := by
      rw [hdiff, abs_div, abs_of_pos hk1_pos]
    refine ⟨habs, ?_⟩
    rw [habs]
    have htri : |drive - yStar| ≤ B1 + Mx := by
      calc |drive - yStar| ≤ |drive| + |yStar| := abs_sub drive yStar
        _ ≤ B1 + Mx := add_le_add hdrive hyStar
    exact div_le_div_of_nonneg_right htri (le_of_lt hk1_pos)
  · -- Fast-timescale Jacobian negative definiteness via diagonal dominance (L632-L637)
    intro N k B2 A hB2 hkdom hA
    have hquad : ∀ v : Fin N → ℝ,
        dotProduct v ((fastJacobian k A).mulVec v) ≤
          -((k + 1) - (N : ℝ) * B2) * (∑ i : Fin N, (v i) ^ 2) := by
      intro v
      have hexpand : dotProduct v ((fastJacobian k A).mulVec v) =
          -(k + 1) * (∑ i : Fin N, (v i) ^ 2) + ∑ i : Fin N, ∑ l : Fin N, v i * A i l * v l := by
        unfold dotProduct Matrix.mulVec fastJacobian
        simp only [Matrix.of_apply, dotProduct]
        have hrow : ∀ i : Fin N,
            v i * (∑ l : Fin N, (-(k + 1) * (if i = l then (1 : ℝ) else 0) + A i l) * v l) =
              -(k + 1) * (v i) ^ 2 + ∑ l : Fin N, v i * A i l * v l := by
          intro i
          simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          congr 1
          · rw [show (∑ l : Fin N, v i * ((-(k + 1) * (if i = l then (1 : ℝ) else 0)) * v l)) =
                ∑ l : Fin N, if l = i then -(k + 1) * (v i) ^ 2 else 0 from
              Finset.sum_congr rfl fun l _ => by
                by_cases h : i = l
                · subst h; simp only [ite_true]; ring
                · have h' : l ≠ i := Ne.symm h
                  simp only [h, h', ite_false, mul_zero, zero_mul]]
            rw [Finset.sum_ite_eq' Finset.univ i]
            simp only [Finset.mem_univ, ite_true]
          · refine Finset.sum_congr rfl fun l _ => ?_; ring
        simp_rw [hrow]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hterm_le : ∀ i l : Fin N,
          v i * A i l * v l ≤ B2 * (((v i) ^ 2 + (v l) ^ 2) / 2) := by
        intro i l
        have h1 : v i * A i l * v l ≤ |v i * A i l * v l| := le_abs_self _
        have h2 : |v i * A i l * v l| = |A i l| * (|v i| * |v l|) := by
          rw [abs_mul, abs_mul]; ring
        have h3 : |v i| * |v l| ≤ ((v i) ^ 2 + (v l) ^ 2) / 2 := by
          have hsq := sq_nonneg (|v i| - |v l|)
          have hvi : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
          have hvl : |v l| ^ 2 = (v l) ^ 2 := sq_abs (v l)
          nlinarith
        have h4 : |A i l| * (|v i| * |v l|) ≤ B2 * (((v i) ^ 2 + (v l) ^ 2) / 2) :=
          mul_le_mul (hA i l) h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB2
        linarith
      have hsum_le :
          (∑ i : Fin N, ∑ l : Fin N, v i * A i l * v l) ≤
            (N : ℝ) * B2 * (∑ i : Fin N, (v i) ^ 2) := by
        calc (∑ i : Fin N, ∑ l : Fin N, v i * A i l * v l)
            ≤ ∑ i : Fin N, ∑ l : Fin N, B2 * (((v i) ^ 2 + (v l) ^ 2) / 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hterm_le i l
          _ = (B2 / 2) * ((∑ i : Fin N, ∑ _l : Fin N, (v i) ^ 2) +
                (∑ _i : Fin N, ∑ l : Fin N, (v l) ^ 2)) := by
              have hsplit : ∀ i : Fin N,
                  (∑ l : Fin N, B2 * (((v i) ^ 2 + (v l) ^ 2) / 2)) =
                    (B2 / 2) * (∑ _l : Fin N, (v i) ^ 2) +
                    (B2 / 2) * (∑ l : Fin N, (v l) ^ 2) := by
                intro i
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun l _ => ?_; ring
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              ring
          _ = (N : ℝ) * B2 * (∑ i : Fin N, (v i) ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← Finset.mul_sum]
              ring
      rw [hexpand]
      linarith
    refine ⟨hquad, ?_⟩
    intro lam v hv heig
    have hv_pos : 0 < ∑ i : Fin N, (v i) ^ 2 := by
      have ⟨i0, hi0⟩ : ∃ i : Fin N, v i ≠ 0 := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
        ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
    have hdot : dotProduct v ((fastJacobian k A).mulVec v) = lam * (∑ i : Fin N, (v i) ^ 2) := by
      rw [heig]
      unfold dotProduct
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    have hle := hquad v
    rw [hdot] at hle
    have hlam_le : lam ≤ -((k + 1) - (N : ℝ) * B2) := le_of_mul_le_mul_right hle hv_pos
    exact ⟨hlam_le, by linarith⟩

/-- Helper lemma: algebraic sandwich bounds and nonnegativity for `lyapunovV`. -/
private lemma lyapunovV_properties {N M : ℕ} (eta1 eta2 : ℝ) (h1 : 0 < eta1) (h2 : 0 < eta2)
    (eTilde : Fin N → ℝ) (psi : Fin N → Fin N → ℝ) (phi : Fin N → Fin M → ℝ) :
    let cMax := max 1 (max eta1 eta2)
    let cMin := min 1 (min eta1 eta2)
    0 ≤ lyapunovV eta1 eta2 eTilde psi phi ∧
    (lyapunovV eta1 eta2 eTilde psi phi = 0 ↔ eTilde = 0 ∧ psi = 0 ∧ phi = 0) ∧
    stateNormSq eTilde psi phi / (2 * cMax) ≤ lyapunovV eta1 eta2 eTilde psi phi ∧
    lyapunovV eta1 eta2 eTilde psi phi ≤ stateNormSq eTilde psi phi / (2 * cMin) ∧
    (¬ (eTilde = 0 ∧ psi = 0 ∧ phi = 0) →
      stateNormSq eTilde psi phi / (4 * cMax) < lyapunovV eta1 eta2 eTilde psi phi ∧
      lyapunovV eta1 eta2 eTilde psi phi < stateNormSq eTilde psi phi / cMin) := by
  dsimp only
  set S_e := ∑ i : Fin N, (eTilde i) ^ 2
  set S_p := ∑ i : Fin N, ∑ j : Fin N, (psi i j) ^ 2
  set S_f := ∑ i : Fin N, ∑ l : Fin M, (phi i l) ^ 2
  set cMax := max (1 : ℝ) (max eta1 eta2)
  set cMin := min (1 : ℝ) (min eta1 eta2)
  have hSe : 0 ≤ S_e := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSp : 0 ≤ S_p := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSf : 0 ≤ S_f := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le one_pos (le_max_left 1 _)
  have hcMin_pos : 0 < cMin := lt_min one_pos (lt_min h1 h2)
  have h1_le_max : 1 ≤ cMax := le_max_left 1 _
  have he1_le_max : eta1 ≤ cMax := le_trans (le_max_left eta1 eta2) (le_max_right 1 _)
  have he2_le_max : eta2 ≤ cMax := le_trans (le_max_right eta1 eta2) (le_max_right 1 _)
  have hmin_le_1 : cMin ≤ 1 := min_le_left 1 _
  have hmin_le_e1 : cMin ≤ eta1 := le_trans (min_le_right 1 _) (min_le_left eta1 eta2)
  have hmin_le_e2 : cMin ≤ eta2 := le_trans (min_le_right 1 _) (min_le_right eta1 eta2)
  have hV_nonneg : 0 ≤ lyapunovV eta1 eta2 eTilde psi phi := by
    unfold lyapunovV
    positivity
  have hV_zero : lyapunovV eta1 eta2 eTilde psi phi = 0 ↔ eTilde = 0 ∧ psi = 0 ∧ phi = 0 := by
    constructor
    · intro hV0
      unfold lyapunovV at hV0
      have ht1 : 0 ≤ (1 / 2 : ℝ) * S_e := by positivity
      have ht2 : 0 ≤ (1 / (2 * eta1)) * S_p := by positivity
      have ht3 : 0 ≤ (1 / (2 * eta2)) * S_f := by positivity
      have hSe0 : S_e = 0 := by nlinarith
      have hSp0 : S_p = 0 := by
        have : (1 / (2 * eta1)) * S_p = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exfalso; linarith [div_pos one_pos (by linarith : 0 < 2 * eta1)]
        · exact h
      have hSf0 : S_f = 0 := by
        have : (1 / (2 * eta2)) * S_f = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exfalso; linarith [div_pos one_pos (by linarith : 0 < 2 * eta2)]
        · exact h
      refine ⟨?_, ?_, ?_⟩
      · funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (eTilde j))).mp hSe0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp this
      · funext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg (psi p q))).mp hSp0 i (Finset.mem_univ i)
        have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (psi i q))).mp hi j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hij
      · funext i l
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg (phi p q))).mp hSf0 i (Finset.mem_univ i)
        have hil := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (phi i q))).mp hi l (Finset.mem_univ l)
        exact sq_eq_zero_iff.mp hil
    · rintro ⟨rfl, rfl, rfl⟩
      unfold lyapunovV
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, add_zero]
  have hlow : stateNormSq eTilde psi phi / (2 * cMax) ≤ lyapunovV eta1 eta2 eTilde psi phi := by
    unfold stateNormSq lyapunovV
    have hc1 : 1 / (2 * cMax) ≤ 1 / 2 := by
      have h : (1 / (2 * cMax)) ≤ 1 / (2 * 1) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      simpa only [mul_one] using h
    have hc2 : 1 / (2 * cMax) ≤ 1 / (2 * eta1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hc3 : 1 / (2 * cMax) ≤ 1 / (2 * eta2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hsum : (S_e + S_p + S_f) / (2 * cMax) =
        (1 / (2 * cMax)) * S_e + (1 / (2 * cMax)) * S_p + (1 / (2 * cMax)) * S_f := by ring
    change (S_e + S_p + S_f) / (2 * cMax) ≤
      (1 / 2) * S_e + (1 / (2 * eta1)) * S_p + (1 / (2 * eta2)) * S_f
    rw [hsum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 hSe)
      (mul_le_mul_of_nonneg_right hc2 hSp)) (mul_le_mul_of_nonneg_right hc3 hSf)
  have hhigh : lyapunovV eta1 eta2 eTilde psi phi ≤ stateNormSq eTilde psi phi / (2 * cMin) := by
    unfold stateNormSq lyapunovV
    have hc1 : (1 / 2 : ℝ) ≤ 1 / (2 * cMin) := by
      have h : (1 / (2 * 1 : ℝ)) ≤ 1 / (2 * cMin) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      simpa only [mul_one] using h
    have hc2 : 1 / (2 * eta1) ≤ 1 / (2 * cMin) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hc3 : 1 / (2 * eta2) ≤ 1 / (2 * cMin) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hsum : (S_e + S_p + S_f) / (2 * cMin) =
        (1 / (2 * cMin)) * S_e + (1 / (2 * cMin)) * S_p + (1 / (2 * cMin)) * S_f := by ring
    change (1 / 2) * S_e + (1 / (2 * eta1)) * S_p + (1 / (2 * eta2)) * S_f ≤
      (S_e + S_p + S_f) / (2 * cMin)
    rw [hsum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 hSe)
      (mul_le_mul_of_nonneg_right hc2 hSp)) (mul_le_mul_of_nonneg_right hc3 hSf)
  refine ⟨hV_nonneg, hV_zero, hlow, hhigh, ?_⟩
  intro hne
  have hV_pos : 0 < lyapunovV eta1 eta2 eTilde psi phi :=
    lt_of_le_of_ne hV_nonneg (Ne.symm (mt hV_zero.mp hne))
  have hnorm_pos : 0 < stateNormSq eTilde psi phi := by
    by_contra hle
    push Not at hle
    have hle0 : stateNormSq eTilde psi phi / (2 * cMin) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle (by linarith)
    linarith
  have h1_lt : stateNormSq eTilde psi phi / (4 * cMax) < stateNormSq eTilde psi phi / (2 * cMax) := by
    have h : 1 / (4 * cMax) < 1 / (2 * cMax) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hmul := mul_lt_mul_of_pos_left h hnorm_pos
    simpa only [mul_one_div] using hmul
  have h2_lt : stateNormSq eTilde psi phi / (2 * cMin) < stateNormSq eTilde psi phi / cMin := by
    have h : 1 / (2 * cMin) < 1 / cMin :=
      one_div_lt_one_div_of_lt hcMin_pos (by linarith)
    have hmul := mul_lt_mul_of_pos_left h hnorm_pos
    simpa only [mul_one_div] using hmul
  exact ⟨lt_of_lt_of_le h1_lt hlow, lt_of_le_of_lt hhigh h2_lt⟩

/-- Helper lemma: exact time-derivative of `lyapunovV` along FOLLOW trajectories. -/
private lemma lyapunovV_hasDerivAt {N M : ℕ} (tauS eta1 eta2 k : ℝ)
    (htauS : 0 < tauS) (heta1 : 0 < eta1) (heta2 : 0 < eta2)
    (eTilde : Fin N → ℝ → ℝ) (psi : Fin N → Fin N → ℝ → ℝ) (phi : Fin N → Fin M → ℝ → ℝ)
    (r : Fin N → ℝ → ℝ) (rff : Fin M → ℝ → ℝ) (t : ℝ)
    (he : ∀ i : Fin N,
      HasDerivAt (eTilde i)
        (-(∑ j : Fin N, psi i j t * r j t) -
          (∑ l : Fin M, phi i l t * rff l t) -
          ((k + 1) / tauS) * eTilde i t) t)
    (hpsi : ∀ i j : Fin N, HasDerivAt (psi i j) (eta1 * eTilde i t * r j t) t)
    (hphi : ∀ (i : Fin N) (l : Fin M), HasDerivAt (phi i l) (eta2 * eTilde i t * rff l t) t) :
    HasDerivAt
      (fun s => lyapunovV eta1 eta2 (fun i => eTilde i s)
        (fun i j => psi i j s) (fun i l => phi i l s))
      (-((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2)) t := by
  have heta1_ne : eta1 ≠ 0 := ne_of_gt heta1
  have heta2_ne : eta2 ≠ 0 := ne_of_gt heta2
  have hd_e : HasDerivAt (fun s => ∑ i : Fin N, (eTilde i s) ^ 2)
      (∑ i : Fin N, 2 * eTilde i t *
        (-(∑ j : Fin N, psi i j t * r j t) -
          (∑ l : Fin M, phi i l t * rff l t) -
          ((k + 1) / tauS) * eTilde i t)) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (he i).pow 2
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [Pi.pow_apply])).congr_deriv (by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hd_psi : HasDerivAt (fun s => ∑ i : Fin N, ∑ j : Fin N, (psi i j s) ^ 2)
      (∑ i : Fin N, ∑ j : Fin N, 2 * psi i j t * (eta1 * eTilde i t * r j t)) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hpsi i j).pow 2
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [Pi.pow_apply])).congr_deriv (by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hd_phi : HasDerivAt (fun s => ∑ i : Fin N, ∑ l : Fin M, (phi i l s) ^ 2)
      (∑ i : Fin N, ∑ l : Fin M, 2 * phi i l t * (eta2 * eTilde i t * rff l t)) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hphi i l).pow 2
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [Pi.pow_apply])).congr_deriv (by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hcomb := ((hd_e.const_mul (1 / 2 : ℝ)).add (hd_psi.const_mul (1 / (2 * eta1)))).add
    (hd_phi.const_mul (1 / (2 * eta2)))
  have hcomb' : HasDerivAt
      (fun s => lyapunovV eta1 eta2 (fun i => eTilde i s)
        (fun i j => psi i j s) (fun i l => phi i l s))
      ((1 / 2) * (∑ i : Fin N, 2 * eTilde i t *
          (-(∑ j : Fin N, psi i j t * r j t) -
            (∑ l : Fin M, phi i l t * rff l t) -
            ((k + 1) / tauS) * eTilde i t)) +
        (1 / (2 * eta1)) *
          (∑ i : Fin N, ∑ j : Fin N, 2 * psi i j t * (eta1 * eTilde i t * r j t)) +
        (1 / (2 * eta2)) *
          (∑ i : Fin N, ∑ l : Fin M, 2 * phi i l t * (eta2 * eTilde i t * rff l t))) t :=
    hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      unfold lyapunovV; simp only [Pi.add_apply])
  have h1 : (1 / 2 : ℝ) * (∑ i : Fin N, 2 * eTilde i t *
      (-(∑ j : Fin N, psi i j t * r j t) -
        (∑ l : Fin M, phi i l t * rff l t) -
        ((k + 1) / tauS) * eTilde i t)) =
      -(∑ i : Fin N, ∑ j : Fin N, eTilde i t * psi i j t * r j t) -
      (∑ i : Fin N, ∑ l : Fin M, eTilde i t * phi i l t * rff l t) -
      ((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin N,
        (1 / 2 : ℝ) * (2 * eTilde i t *
          (-(∑ j : Fin N, psi i j t * r j t) -
            (∑ l : Fin M, phi i l t * rff l t) -
            ((k + 1) / tauS) * eTilde i t)) =
        -(∑ j : Fin N, eTilde i t * psi i j t * r j t) -
        (∑ l : Fin M, eTilde i t * phi i l t * rff l t) -
        ((k + 1) / tauS) * (eTilde i t) ^ 2 := by
      intro i
      have hA : eTilde i t * (∑ j : Fin N, psi i j t * r j t) =
          ∑ j : Fin N, eTilde i t * psi i j t * r j t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      have hB : eTilde i t * (∑ l : Fin M, phi i l t * rff l t) =
          ∑ l : Fin M, eTilde i t * phi i l t * rff l t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      linarith [show (1 / 2 : ℝ) * (2 * eTilde i t *
          (-(∑ j : Fin N, psi i j t * r j t) -
            (∑ l : Fin M, phi i l t * rff l t) -
            ((k + 1) / tauS) * eTilde i t)) =
          -(eTilde i t * (∑ j : Fin N, psi i j t * r j t)) -
          (eTilde i t * (∑ l : Fin M, phi i l t * rff l t)) -
          ((k + 1) / tauS) * (eTilde i t) ^ 2 by ring]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h2 : (1 / (2 * eta1)) *
      (∑ i : Fin N, ∑ j : Fin N, 2 * psi i j t * (eta1 * eTilde i t * r j t)) =
      ∑ i : Fin N, ∑ j : Fin N, eTilde i t * psi i j t * r j t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [heta1_ne]
  have h3 : (1 / (2 * eta2)) *
      (∑ i : Fin N, ∑ l : Fin M, 2 * phi i l t * (eta2 * eTilde i t * rff l t)) =
      ∑ i : Fin N, ∑ l : Fin M, eTilde i t * phi i l t * rff l t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp [heta2_ne]
  have _ := htauS
  exact hcomb'.congr_deriv (by linarith)

theorem solution_lyapunov_stability_and_follow_derivation :
    StatementLyapunovStabilityAndFOLLOWDerivation := by
  refine ⟨?_, ?_⟩
  · intro N M eta1 eta2 eTilde psi phi h1 h2
    exact lyapunovV_properties eta1 eta2 h1 h2 eTilde psi phi
  · intro N M tauS eta1 eta2 k eTilde psi phi r rff htauS heta1 heta2 hk he hpsi hphi
    dsimp only
    set Vt : ℝ → ℝ := fun t => lyapunovV eta1 eta2 (fun i => eTilde i t)
      (fun i j => psi i j t) (fun i l => phi i l t)
    set cMax := max (1 : ℝ) (max eta1 eta2)
    set cMin := min (1 : ℝ) (min eta1 eta2)
    have hVderiv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt Vt (-((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2)) t ∧
        -((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2) ≤ 0 := by
      intro t ht
      refine ⟨lyapunovV_hasDerivAt tauS eta1 eta2 k htauS heta1 heta2
        eTilde psi phi r rff t (fun i => he i t ht) (fun i j => hpsi i j t ht)
        (fun i l => hphi i l t ht), ?_⟩
      have hpos : 0 < (k + 1) / tauS := div_pos (by linarith) htauS
      have hsum : 0 ≤ ∑ i : Fin N, (eTilde i t) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    have hanti : AntitoneOn Vt (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) ?_ ?_ ?_
      · exact fun t ht => (hVderiv t ht).1.continuousAt.continuousWithinAt
      · exact fun t ht => (hVderiv t (interior_subset ht)).1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hVderiv t (interior_subset ht)).1.deriv]
        exact (hVderiv t (interior_subset ht)).2
    refine ⟨hVderiv, fun s t hs hst => hanti hs (le_trans hs hst) hst, ?_⟩
    intro t ht
    have hVt_le : Vt t ≤ Vt 0 := hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht
    have hpt := lyapunovV_properties eta1 eta2 heta1 heta2
      (fun i => eTilde i t) (fun i j => psi i j t) (fun i l => phi i l t)
    have hp0 := lyapunovV_properties eta1 eta2 heta1 heta2
      (fun i => eTilde i 0) (fun i j => psi i j 0) (fun i l => phi i l 0)
    have hcMax_pos : 0 < cMax := lt_of_lt_of_le one_pos (le_max_left 1 _)
    have hcMin_pos : 0 < cMin := lt_min one_pos (lt_min heta1 heta2)
    have hstep : stateNormSq (fun i => eTilde i t) (fun i j => psi i j t) (fun i l => phi i l t) /
        (2 * cMax) ≤
        stateNormSq (fun i => eTilde i 0) (fun i j => psi i j 0) (fun i l => phi i l 0) /
        (2 * cMin) :=
      le_trans hpt.2.2.1 (le_trans hVt_le hp0.2.2.2.1)
    have hmul := mul_le_mul_of_nonneg_right hstep (show (0 : ℝ) ≤ 2 * cMax by linarith)
    have h2max_ne : 2 * cMax ≠ 0 := by linarith
    have h2min_ne : 2 * cMin ≠ 0 := by linarith
    have hcMin_ne : cMin ≠ 0 := ne_of_gt hcMin_pos
    have hL : stateNormSq (fun i => eTilde i t) (fun i j => psi i j t) (fun i l => phi i l t) /
        (2 * cMax) * (2 * cMax) =
        stateNormSq (fun i => eTilde i t) (fun i j => psi i j t) (fun i l => phi i l t) :=
      div_mul_cancel₀ _ h2max_ne
    have hR : stateNormSq (fun i => eTilde i 0) (fun i j => psi i j 0) (fun i l => phi i l 0) /
        (2 * cMin) * (2 * cMax) =
        (cMax / cMin) *
          stateNormSq (fun i => eTilde i 0) (fun i j => psi i j 0) (fun i l => phi i l 0) := by
      field_simp [h2min_ne, hcMin_ne]
    linarith

theorem solution_barbalat_convergence_and_L731_erratum :
    StatementBarbalatConvergenceAndL731Erratum := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact L2 integral and Barbalat convergence eTilde_i(t) -> 0
    intro N M tauS eta1 eta2 k Mpsi Mphi Rmax eTilde psi phi r rff
      htauS heta1 heta2 hk hMpsi hMphi hRmax he hpsi hphi hbpsi hbphi hbr hbrff
    dsimp only
    set Vt : ℝ → ℝ := fun t => lyapunovV eta1 eta2 (fun i => eTilde i t)
      (fun i j => psi i j t) (fun i l => phi i l t)
    have hk1_pos : 0 < k + 1 := by linarith
    have hk1_ne : k + 1 ≠ 0 := ne_of_gt hk1_pos
    have htauS_ne : tauS ≠ 0 := ne_of_gt htauS
    have hVderiv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt Vt (-((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2)) t :=
      fun t ht => lyapunovV_hasDerivAt tauS eta1 eta2 k htauS heta1 heta2
        eTilde psi phi r rff t (fun i => he i t ht) (fun i j => hpsi i j t ht)
        (fun i l => hphi i l t ht)
    have hVnonneg : ∀ t : ℝ, 0 ≤ Vt t := fun t =>
      (lyapunovV_properties eta1 eta2 heta1 heta2
        (fun i => eTilde i t) (fun i j => psi i j t) (fun i l => phi i l t)).1
    have hanti : AntitoneOn Vt (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) ?_ ?_ ?_
      · exact fun t ht => (hVderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hVderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hVderiv t (interior_subset ht)).deriv]
        have hpos : 0 < (k + 1) / tauS := div_pos hk1_pos htauS
        have hsum : 0 ≤ ∑ i : Fin N, (eTilde i t) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith
    let Vext : ℝ → ℝ := fun t => if 0 ≤ t then Vt t else Vt 0
    have hVext_anti : Antitone Vext := by
      intro x y hxy
      dsimp only [Vext]
      by_cases hx : 0 ≤ x
      · rw [if_pos hx, if_pos (le_trans hx hxy)]
        exact hanti hx (le_trans hx hxy) hxy
      · rw [if_neg hx]
        split_ifs with hy
        · exact hanti (le_rfl : (0 : ℝ) ≤ 0) hy hy
        · exact le_rfl
    have hVext_bdd : BddBelow (Set.range Vext) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only [Vext]
      split_ifs <;> exact hVnonneg _
    set Vinf : ℝ := ⨅ t : ℝ, Vext t
    have hVinf_nonneg : 0 ≤ Vinf := by
      refine le_ciInf fun t => ?_
      dsimp only [Vext]
      split_ifs <;> exact hVnonneg _
    have hVinf_le_V0 : Vinf ≤ Vt 0 := by
      have h := ciInf_le hVext_bdd (0 : ℝ)
      simpa only [Vext, le_refl, ite_true] using h
    have hVt_tend : Filter.Tendsto Vt Filter.atTop (nhds Vinf) := by
      have h := tendsto_atTop_ciInf hVext_anti hVext_bdd
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Vext]
      rw [if_pos ht]
    have he_cont : ∀ i : Fin N, ContinuousOn (eTilde i) (Set.Ici 0) :=
      fun i t ht => (he i t ht).continuousAt.continuousWithinAt
    have hsum_int : ∀ T : ℝ, 0 ≤ T →
        (∑ i : Fin N, ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2) =
          l2IntegralTrue tauS k (Vt 0) (Vt T) := by
      intro T hT
      have hterm_int : ∀ i : Fin N,
          IntervalIntegrable (fun s => (eTilde i s) ^ 2) MeasureTheory.volume 0 T :=
        fun i => (((he_cont i).pow 2).mono (fun s hs => hs.1)).intervalIntegrable_of_Icc hT
      have hsum_eq : (∑ i : Fin N, ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2) =
          ∫ s in (0 : ℝ)..T, (∑ i : Fin N, (eTilde i s) ^ 2) :=
        (intervalIntegral.integral_finsetSum fun i _ => hterm_int i).symm
      have hVderiv_int : IntervalIntegrable
          (fun s => -((k + 1) / tauS) * (∑ i : Fin N, (eTilde i s) ^ 2))
          MeasureTheory.volume 0 T :=
        ((continuousOn_finsetSum Finset.univ fun i _ => (he_cont i).pow 2).const_mul _).mono
          (fun s hs => hs.1) |>.intervalIntegrable_of_Icc hT
      have hftc : ∫ s in (0 : ℝ)..T,
          (-((k + 1) / tauS) * (∑ i : Fin N, (eTilde i s) ^ 2)) = Vt T - Vt 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hVderiv_int
        intro s hs
        rw [Set.uIcc_of_le hT] at hs
        exact hVderiv s hs.1
      rw [intervalIntegral.integral_const_mul] at hftc
      rw [hsum_eq]
      unfold l2IntegralTrue
      have hsolve : ∫ s in (0 : ℝ)..T, (∑ i : Fin N, (eTilde i s) ^ 2) =
          (tauS / (k + 1)) * (Vt 0 - Vt T) := by
        have := congrArg (fun x => -(tauS / (k + 1)) * x) hftc
        have hL : -(tauS / (k + 1)) * (-((k + 1) / tauS) *
            ∫ s in (0 : ℝ)..T, (∑ i : Fin N, (eTilde i s) ^ 2)) =
            ∫ s in (0 : ℝ)..T, (∑ i : Fin N, (eTilde i s) ^ 2) := by
          field_simp [hk1_ne, htauS_ne]
        linarith
      exact hsolve
    have hint_tend :
        Filter.Tendsto (fun T : ℝ => ∑ i : Fin N, ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2)
          Filter.atTop (nhds (l2IntegralTrue tauS k (Vt 0) Vinf)) := by
      have hlim : Filter.Tendsto (fun T : ℝ => l2IntegralTrue tauS k (Vt 0) (Vt T))
          Filter.atTop (nhds (l2IntegralTrue tauS k (Vt 0) Vinf)) := by
        unfold l2IntegralTrue
        exact (tendsto_const_nhds.sub hVt_tend).const_mul (tauS / (k + 1))
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
      exact (hsum_int T hT).symm
    refine ⟨Vinf, hVinf_nonneg, hVinf_le_V0, hVt_tend, hsum_int, hint_tend, ?_⟩
    intro i
    set M_e : ℝ := Real.sqrt (2 * Vt 0)
    have hMe_bound : ∀ t : ℝ, 0 ≤ t → |eTilde i t| ≤ M_e := by
      intro t ht
      have hVt_le : Vt t ≤ Vt 0 := hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht
      have hsq_le_sum : (eTilde i t) ^ 2 ≤ ∑ j : Fin N, (eTilde j t) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (eTilde j t)) (Finset.mem_univ i)
      have hsum_le_V : (1 / 2 : ℝ) * (∑ j : Fin N, (eTilde j t) ^ 2) ≤ Vt t := by
        dsimp only [Vt]
        unfold lyapunovV
        have h1 : 0 ≤ (1 / (2 * eta1)) * ∑ p : Fin N, ∑ q : Fin N, (psi p q t) ^ 2 := by
          refine mul_nonneg (by positivity) ?_
          exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
        have h2 : 0 ≤ (1 / (2 * eta2)) * ∑ p : Fin N, ∑ q : Fin M, (phi p q t) ^ 2 := by
          refine mul_nonneg (by positivity) ?_
          exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
        linarith
      have hsq_le : (eTilde i t) ^ 2 ≤ 2 * Vt 0 := by linarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    set Mderiv : ℝ := (N : ℝ) * Mpsi * Rmax + (M : ℝ) * Mphi * Rmax + ((k + 1) / tauS) * M_e + 1
    have hMderiv_pos : 0 < Mderiv := by
      have h1 : 0 ≤ (N : ℝ) * Mpsi * Rmax := by positivity
      have h2 : 0 ≤ (M : ℝ) * Mphi * Rmax := by positivity
      have h3 : 0 ≤ ((k + 1) / tauS) * M_e :=
        mul_nonneg (le_of_lt (div_pos hk1_pos htauS)) (Real.sqrt_nonneg _)
      linarith
    have hbdd_deriv : ∀ t : ℝ, 0 ≤ t →
        |-(∑ j : Fin N, psi i j t * r j t) -
          (∑ l : Fin M, phi i l t * rff l t) -
          ((k + 1) / tauS) * eTilde i t| ≤ Mderiv := by
      intro t ht
      have hA : |∑ j : Fin N, psi i j t * r j t| ≤ (N : ℝ) * Mpsi * Rmax := by
        calc |∑ j : Fin N, psi i j t * r j t|
            ≤ ∑ j : Fin N, |psi i j t * r j t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin N, (Mpsi * Rmax) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hbpsi i j t ht) (hbr j t ht) (abs_nonneg _) hMpsi
          _ = (N : ℝ) * Mpsi * Rmax := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hB : |∑ l : Fin M, phi i l t * rff l t| ≤ (M : ℝ) * Mphi * Rmax := by
        calc |∑ l : Fin M, phi i l t * rff l t|
            ≤ ∑ l : Fin M, |phi i l t * rff l t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin M, (Mphi * Rmax) := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hbphi i l t ht) (hbrff l t ht) (abs_nonneg _) hMphi
          _ = (M : ℝ) * Mphi * Rmax := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hC : |((k + 1) / tauS) * eTilde i t| ≤ ((k + 1) / tauS) * M_e := by
        rw [abs_mul, abs_of_pos (div_pos hk1_pos htauS)]
        exact mul_le_mul_of_nonneg_left (hMe_bound t ht) (le_of_lt (div_pos hk1_pos htauS))
      have htri1 := abs_sub (-(∑ j : Fin N, psi i j t * r j t) - (∑ l : Fin M, phi i l t * rff l t))
        (((k + 1) / tauS) * eTilde i t)
      have htri2 := abs_sub (-(∑ j : Fin N, psi i j t * r j t)) (∑ l : Fin M, phi i l t * rff l t)
      rw [abs_neg] at htri2
      linarith
    have hbdd_int : ∀ T : ℝ, 0 ≤ T →
        ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2 ≤ (tauS / (k + 1)) * Vt 0 := by
      intro T hT
      have hsingle : ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2 ≤
          ∑ j : Fin N, ∫ s in (0 : ℝ)..T, (eTilde j s) ^ 2 :=
        Finset.single_le_sum
          (fun j _ => intervalIntegral.integral_nonneg hT (fun s _ => sq_nonneg (eTilde j s)))
          (Finset.mem_univ i)
      rw [hsum_int T hT] at hsingle
      unfold l2IntegralTrue at hsingle
      have hsub : Vt 0 - Vt T ≤ Vt 0 := by linarith [hVnonneg T]
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt (div_pos htauS hk1_pos))
      linarith
    exact barbalat_L2 (eTilde i)
      (fun t => -(∑ j : Fin N, psi i j t * r j t) -
        (∑ l : Fin M, phi i l t * rff l t) - ((k + 1) / tauS) * eTilde i t)
      Mderiv ((tauS / (k + 1)) * Vt 0) hMderiv_pos (he i) hbdd_deriv hbdd_int
  · -- Part 2: Formal refutation of verbatim L731 missing-tau_s erratum
    intro tauS k V0 Vinf htauS hk hV
    have hk1 : k + 1 ≠ 0 := by linarith
    unfold l2IntegralPrintedL731 l2IntegralTrue
    refine ⟨by field_simp [hk1], ?_, by field_simp [hk1]; ring⟩
    intro hne hEq
    have hdiff : ((1 - tauS) / (k + 1)) * (V0 - Vinf) = 0 := by
      have : (1 / (k + 1)) * (V0 - Vinf) - (tauS / (k + 1)) * (V0 - Vinf) = 0 := sub_eq_zero.mpr hEq
      linarith [show (1 / (k + 1)) * (V0 - Vinf) - (tauS / (k + 1)) * (V0 - Vinf) =
        ((1 - tauS) / (k + 1)) * (V0 - Vinf) by field_simp [hk1]]
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · have : 1 - tauS = 0 := (div_eq_zero_iff.mp h1).resolve_right hk1
      exact hne (by linarith)
    · linarith
  · -- Part 3: Formal refutation of verbatim L722 missing-1/tau_s erratum in dV/dt
    intro tauS k S htauS hne hk hS hEq
    have htauS_ne : tauS ≠ 0 := ne_of_gt htauS
    have h1 : (-(k + 1) * S) * tauS = (-((k + 1) / tauS) * S) * tauS :=
      congrArg (fun x => x * tauS) hEq
    have hR : (-((k + 1) / tauS) * S) * tauS = -(k + 1) * S := by
      field_simp [htauS_ne]
    rw [hR] at h1
    have hfac : (k + 1) * S * (tauS - 1) = 0 := by linarith
    have hpos : 0 < (k + 1) * S := mul_pos (by linarith) hS
    have hts : tauS - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos)
    exact hne (by linarith)

theorem solution_sgd_L833_erratum_and_benchmark_systems :
    StatementSGDSignErratumAndBenchmarkSystems := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Supplementary SGD loss derivative — L825 descent vs L833 ascent erratum
    intro N eta target a w t heta
    have hderiv_gen : ∀ (sign : ℝ),
        (∀ j i : Fin N,
          HasDerivAt (w j i) (sign * eta * sgdRecError target a (fun p q => w p q t) j * a i) t) →
        HasDerivAt (fun s => sgdRecLoss target a (fun p q => w p q s))
          (-2 * sign * eta * ∑ j : Fin N, ∑ i : Fin N,
            (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2) t := by
      intro sign hw
      have herr_deriv : ∀ j : Fin N,
          HasDerivAt (fun s => sgdRecError target a (fun p q => w p q s) j)
            (-(∑ i : Fin N,
              (sign * eta * sgdRecError target a (fun p q => w p q t) j * a i) * a i)) t := by
        intro j
        unfold sgdRecError
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (hw j i).mul_const (a i)
        have hsub := (hasDerivAt_const t (target j)).sub hsum
        exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          simp only [Pi.sub_apply])).congr_deriv (by simp only [zero_sub, sgdRecError])
      have hloss := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (herr_deriv j).pow 2
      unfold sgdRecLoss
      exact (hloss.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp only [Pi.pow_apply])).congr_deriv (by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring)
    constructor
    · intro hw
      have h1 : ∀ j i : Fin N,
          HasDerivAt (w j i) (1 * eta * sgdRecError target a (fun p q => w p q t) j * a i) t := by
        intro j i; simpa only [one_mul] using hw j i
      have hd := hderiv_gen 1 h1
      have hd' : HasDerivAt (fun s => sgdRecLoss target a (fun p q => w p q s))
          (-2 * eta * ∑ j : Fin N, ∑ i : Fin N,
            (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2) t :=
        hd.congr_deriv (by ring)
      have hsum_nn : 0 ≤ ∑ j : Fin N, ∑ i : Fin N,
          (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2 :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
      exact ⟨hd', by nlinarith⟩
    · intro hw
      have h1 : ∀ j i : Fin N,
          HasDerivAt (w j i) ((-1) * eta * sgdRecError target a (fun p q => w p q t) j * a i) t := by
        intro j i; exact (hw j i).congr_deriv (by ring)
      have hd := hderiv_gen (-1) h1
      have hd' : HasDerivAt (fun s => sgdRecLoss target a (fun p q => w p q s))
          (2 * eta * ∑ j : Fin N, ∑ i : Fin N,
            (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2) t :=
        hd.congr_deriv (by ring)
      have hsum_nn : 0 ≤ ∑ j : Fin N, ∑ i : Fin N,
          (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2 :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
      refine ⟨hd', by nlinarith, ?_⟩
      rintro ⟨j0, i0, hne⟩
      have hsum_pos : 0 < ∑ j : Fin N, ∑ i : Fin N,
          (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2 := by
        refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
          ⟨j0, Finset.mem_univ j0, ?_⟩
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hne⟩
      nlinarith
  · -- Part 2: Shifted Lorenz exact conjugacy (L448-L454)
    intro x1 x2 x3
    unfold lorenzShiftedL448 lorenzClassic
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
  · -- Part 3: Two-link arm inertia matrix determinant and global positive definiteness (L488-L509)
    intro m1 m2 l1 s1 s2 I1 I2 theta2 hm1 hm2 hl1 hs1 hs2 hI1 hI2
    have hdet : (armInertia m1 m2 l1 s1 s2 I1 I2 theta2).det =
        (I1 + m1 * s1 ^ 2 + m2 * l1 ^ 2) * (I2 + m2 * s2 ^ 2) -
          (m2 * l1 * s2 * Real.cos theta2) ^ 2 := by
      unfold armInertia
      simp only [Matrix.det_fin_two_of]
      ring
    have hcs : Real.cos theta2 ^ 2 + Real.sin theta2 ^ 2 = 1 := Real.cos_sq_add_sin_sq theta2
    have hdet_pos : 0 < (armInertia m1 m2 l1 s1 s2 I1 I2 theta2).det := by
      rw [hdet]
      have hident :
          (I1 + m1 * s1 ^ 2 + m2 * l1 ^ 2) * (I2 + m2 * s2 ^ 2) -
            (m2 * l1 * s2 * Real.cos theta2) ^ 2 =
          (I1 + m1 * s1 ^ 2) * (I2 + m2 * s2 ^ 2) +
            m2 * l1 ^ 2 * I2 +
            (m2 * l1 * s2 * Real.sin theta2) ^ 2 := by
        linear_combination -(m2 * l1 * s2) ^ 2 * hcs
      rw [hident]
      have h1 : 0 < (I1 + m1 * s1 ^ 2) * (I2 + m2 * s2 ^ 2) := by positivity
      have h2 : 0 < m2 * l1 ^ 2 * I2 := by positivity
      have h3 : 0 ≤ (m2 * l1 * s2 * Real.sin theta2) ^ 2 := sq_nonneg _
      linarith
    refine ⟨hdet, hdet_pos, ?_⟩
    intro w1 w2 hw
    have hquad : dotProduct ![w1, w2] ((armInertia m1 m2 l1 s1 s2 I1 I2 theta2).mulVec ![w1, w2]) =
        (I1 + m1 * s1 ^ 2) * w1 ^ 2 + I2 * (w1 + w2) ^ 2 +
        m2 * (l1 * w1 + s2 * (w1 + w2) * Real.cos theta2) ^ 2 +
        m2 * (s2 * (w1 + w2) * Real.sin theta2) ^ 2 := by
      unfold armInertia dotProduct Matrix.mulVec
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, dotProduct]
      linear_combination -(m2 * s2 ^ 2 * (w1 + w2) ^ 2) * hcs
    rw [hquad]
    have ht1 : 0 ≤ (I1 + m1 * s1 ^ 2) * w1 ^ 2 := by positivity
    have ht2 : 0 ≤ I2 * (w1 + w2) ^ 2 := by positivity
    have ht3 : 0 ≤ m2 * (l1 * w1 + s2 * (w1 + w2) * Real.cos theta2) ^ 2 := by positivity
    have ht4 : 0 ≤ m2 * (s2 * (w1 + w2) * Real.sin theta2) ^ 2 := by positivity
    rcases hw with hw1 | hw2
    · have h1p : 0 < (I1 + m1 * s1 ^ 2) * w1 ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero hw1)
      linarith
    · by_cases hw1 : w1 = 0
      · subst hw1
        have h2p : 0 < I2 * (0 + w2) ^ 2 :=
          mul_pos hI2 (by simpa only [zero_add] using sq_pos_of_ne_zero hw2)
        linarith
      · have h1p : 0 < (I1 + m1 * s1 ^ 2) * w1 ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_ne_zero hw1)
        linarith
  · -- Part 4: Two-link arm exact mechanical energy balance and passive damping (L483-L532)
    intro m1 m2 l1 s1 s2 I1 I2 g theta1 theta2 omega1 omega2 tau1 tau2 t hth1 hth2 hode
    obtain ⟨a1, a2, ha1, ha2, hvec⟩ := hode
    have h0 :
        (I1 + I2 + m2 * l1 ^ 2 + 2 * (m2 * l1 * s2) * Real.cos (theta2 t) +
            m1 * s1 ^ 2 + m2 * s2 ^ 2) * a1 +
          (I2 + (m2 * l1 * s2) * Real.cos (theta2 t) + m2 * s2 ^ 2) * a2 =
        tau1 t - (-(omega2 t) * (2 * omega1 t + omega2 t) * (m2 * l1 * s2 * Real.sin (theta2 t))) -
          ((1 / 20 : ℝ) * omega1 t + (1 / 40 : ℝ) * omega2 t) -
          g * ((m1 * s1 + m2 * l1) * Real.sin (theta1 t) +
            m2 * s2 * Real.sin (theta1 t + theta2 t)) := by
      have h := congrFun hvec 0
      simp only [armInertia, armCoriolis, armDampingLi, armGravity, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact h
    have h1 :
        (I2 + (m2 * l1 * s2) * Real.cos (theta2 t) + m2 * s2 ^ 2) * a1 +
          (I2 + m2 * s2 ^ 2) * a2 =
        tau2 t - (omega1 t ^ 2 * (m2 * l1 * s2 * Real.sin (theta2 t))) -
          ((1 / 40 : ℝ) * omega1 t + (1 / 20 : ℝ) * omega2 t) -
          g * (m2 * s2 * Real.sin (theta1 t + theta2 t)) := by
      have h := congrFun hvec 1
      simp only [armInertia, armCoriolis, armDampingLi, armGravity, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact h
    have hd_cos2 : HasDerivAt (fun s => Real.cos (theta2 s)) (-Real.sin (theta2 t) * omega2 t) t :=
      (Real.hasDerivAt_cos (theta2 t)).comp t hth2
    have hd_cos1 : HasDerivAt (fun s => Real.cos (theta1 s)) (-Real.sin (theta1 t) * omega1 t) t :=
      (Real.hasDerivAt_cos (theta1 t)).comp t hth1
    have hd_cos12 : HasDerivAt (fun s => Real.cos (theta1 s + theta2 s))
        (-Real.sin (theta1 t + theta2 t) * (omega1 t + omega2 t)) t :=
      ((Real.hasDerivAt_cos (theta1 t + theta2 t)).comp t (hth1.add hth2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp only [Function.comp_apply, Pi.add_apply])
    have hT_eq : (fun s => (1 / 2) * dotProduct ![omega1 s, omega2 s]
          ((armInertia m1 m2 l1 s1 s2 I1 I2 (theta2 s)).mulVec ![omega1 s, omega2 s]) +
        armPotential m1 m2 l1 s1 s2 g (theta1 s) (theta2 s)) =
        (fun s =>
          (1 / 2) * ((I1 + I2 + m2 * l1 ^ 2 + m1 * s1 ^ 2 + m2 * s2 ^ 2) * (omega1 s) ^ 2 +
            2 * (m2 * l1 * s2) * Real.cos (theta2 s) * (omega1 s) ^ 2 +
            2 * (I2 + m2 * s2 ^ 2) * (omega1 s * omega2 s) +
            2 * (m2 * l1 * s2) * Real.cos (theta2 s) * (omega1 s * omega2 s) +
            (I2 + m2 * s2 ^ 2) * (omega2 s) ^ 2) +
          (-g * ((m1 * s1 + m2 * l1) * Real.cos (theta1 s) +
            m2 * s2 * Real.cos (theta1 s + theta2 s)))) := by
      funext s
      unfold armInertia armPotential dotProduct Matrix.mulVec
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, dotProduct]
      ring
    have hd_w1sq := ha1.pow 2
    have hd_w2sq := ha2.pow 2
    have hd_w1w2 := ha1.mul ha2
    have hd_all :=
      (((((hd_w1sq.const_mul (I1 + I2 + m2 * l1 ^ 2 + m1 * s1 ^ 2 + m2 * s2 ^ 2)).add
        ((hd_cos2.const_mul (2 * (m2 * l1 * s2))).mul hd_w1sq)).add
        (hd_w1w2.const_mul (2 * (I2 + m2 * s2 ^ 2)))).add
        ((hd_cos2.const_mul (2 * (m2 * l1 * s2))).mul hd_w1w2)).add
        (hd_w2sq.const_mul (I2 + m2 * s2 ^ 2))).const_mul (1 / 2 : ℝ) |>.add
      (((hd_cos1.const_mul (m1 * s1 + m2 * l1)).add
        (hd_cos12.const_mul (m2 * s2))).const_mul (-g))
    constructor
    · rw [hT_eq]
      exact (hd_all.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv (by
          unfold armDampingLi dotProduct Matrix.mulVec
          simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, dotProduct, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
            Pi.pow_apply, Pi.mul_apply]
          linear_combination (omega1 t) * h0 + (omega2 t) * h1)
    · unfold armDampingLi dotProduct Matrix.mulVec
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, dotProduct]
      nlinarith [sq_nonneg (omega1 t + omega2 t), sq_nonneg (omega1 t), sq_nonneg (omega2 t)]
  · -- Part 5: Piecewise-linear torque limiter bounds (L515-L529)
    intro u theta
    have hsig_bounds : ∀ x : ℝ, 0 ≤ armSigmaTilde x ∧ armSigmaTilde x ≤ 1 := by
      intro x
      unfold armSigmaTilde
      have hpi : 0 < Real.pi := Real.pi_pos
      split_ifs with h1 h2
      · exact ⟨le_rfl, zero_le_one⟩
      · constructor
        · exact div_nonneg (by linarith) (by linarith)
        · exact (div_le_one (by linarith)).mpr (by linarith)
      · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨hs0, hs1⟩ := hsig_bounds theta
    obtain ⟨hsm0, hsm1⟩ := hsig_bounds (-theta)
    refine ⟨hs0, hs1, ?_, ?_⟩
    · unfold armEffectiveTorque
      split_ifs with hu1 hu2
      · rw [abs_of_pos hu1, abs_of_nonneg (by nlinarith)]
        nlinarith
      · subst hu2; simp
      · have hu_neg : u < 0 := lt_of_le_of_ne (le_of_not_gt hu1) hu2
        rw [abs_of_neg hu_neg, abs_of_nonpos (by nlinarith)]
        nlinarith
    · unfold armEffectiveTorque
      split_ifs with hu1 hu2
      · have hfac : u * (u - u * armSigmaTilde theta) = u ^ 2 * (1 - armSigmaTilde theta) := by ring
        rw [hfac]
        exact mul_nonneg (sq_nonneg u) (by linarith)
      · subst hu2; simp
      · have hfac : u * (u - u * armSigmaTilde (-theta)) = u ^ 2 * (1 - armSigmaTilde (-theta)) := by ring
        rw [hfac]
        exact mul_nonneg (sq_nonneg u) (by linarith)

end BioProblems.SpikingRNNStableLocalLearning
