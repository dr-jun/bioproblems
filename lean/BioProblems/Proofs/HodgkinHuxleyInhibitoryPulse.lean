import BioProblems.Statements.HodgkinHuxleyInhibitoryPulse

/-!
# Proofs for The Response of a Classical Hodgkin-Huxley Neuron to an Inhibitory Input Pulse

Complete machine-checked Lean 4 proofs for Christoph Börgers, Martin Krupa, and Stan Gielen (2010),
*Journal of Computational Neuroscience* 28(3): 509-526
(DOI:10.1007/s10827-010-0233-8, PMC2880705, PMID:20387110).
-/

namespace BioProblems.HodgkinHuxleyInhibitoryPulse

/-! ## Shared Elementary Analytic Lemmas -/

private lemma log_one_add_gt_div {u : ℝ} (hu : 0 < u) :
    u / (1 + u) < Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr h1u
  have hinv_ne : (1 + u)⁻¹ ≠ 1 := by
    intro h
    have : 1 + u = 1 := inv_eq_one.mp h
    linarith
  have hlog_ne : Real.log (1 + u)⁻¹ ≠ 0 := by
    rw [Real.log_ne_zero]
    exact ⟨ne_of_gt hinv_pos, hinv_ne, ne_of_gt (by linarith)⟩
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hinv_pos, Real.log_inv] at hlt
  have hdiff : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp [ne_of_gt h1u]; ring
  linarith

private lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x < x := by
  have hcont : ContinuousOn (fun t : ℝ => t - Real.arctan t) (Set.Icc 0 x) :=
    (continuous_id.sub Real.continuous_arctan).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t := fun t _ =>
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => s - Real.arctan s)
    (fun s => 1 - 1 / (1 + s ^ 2)) hx hcont hderiv
  have hc_pos : 0 < c := hc.1
  have hden : 1 < 1 + c ^ 2 := by nlinarith
  have hinv_lt : 1 / (1 + c ^ 2) < 1 := (div_lt_one (by positivity)).mpr hden
  have hpos : 0 < 1 - 1 / (1 + c ^ 2) := by linarith
  rw [Real.arctan_zero, sub_zero, sub_zero, sub_zero] at hslope
  have hdiv_pos : 0 < (x - Real.arctan x) / x := by linarith
  have hmul : 0 < x - Real.arctan x := (div_pos_iff_of_pos_right hx).mp hdiv_pos
  linarith

private lemma three_sub_arctan_lt_mul_log {x : ℝ} (hx : 0 < x) :
    3 * (x - Real.arctan x) < x * Real.log (1 + x ^ 2) := by
  let k : ℝ → ℝ := fun t => t * Real.log (1 + t ^ 2) - 3 * t + 3 * Real.arctan t
  let k' : ℝ → ℝ := fun t => Real.log (1 + t ^ 2) - t ^ 2 / (1 + t ^ 2)
  have hderiv_all : ∀ t : ℝ, HasDerivAt k (k' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      have h0 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + (2 : ℕ) * t ^ (2 - 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
      have hval : (0 : ℝ) + (2 : ℕ) * t ^ (2 - 1) = 2 * t := by norm_num
      rwa [hval] at h0
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t :=
      h1.log (by positivity)
    have hmul : HasDerivAt (fun s : ℝ => s * Real.log (1 + s ^ 2))
        (1 * Real.log (1 + t ^ 2) + t * (2 * t / (1 + t ^ 2))) t :=
      (hasDerivAt_id t).mul hlog
    have hsub : HasDerivAt (fun s : ℝ => s * Real.log (1 + s ^ 2) - 3 * s)
        (1 * Real.log (1 + t ^ 2) + t * (2 * t / (1 + t ^ 2)) - 3 * 1) t :=
      hmul.sub ((hasDerivAt_id t).const_mul 3)
    have hall : HasDerivAt k
        (1 * Real.log (1 + t ^ 2) + t * (2 * t / (1 + t ^ 2)) - 3 * 1 + 3 * (1 / (1 + t ^ 2))) t :=
      hsub.add ((Real.hasDerivAt_arctan t).const_mul 3)
    have hval : 1 * Real.log (1 + t ^ 2) + t * (2 * t / (1 + t ^ 2)) - 3 * 1 +
        3 * (1 / (1 + t ^ 2)) = k' t := by
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      dsimp only [k']
      field_simp [hpos]
      ring
    rwa [hval] at hall
  have hcont : ContinuousOn k (Set.Icc 0 x) :=
    fun t _ => (hderiv_all t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope k k' hx hcont (fun t _ => hderiv_all t)
  have hk0 : k 0 = 0 := by simp [k]
  have hk'_pos : 0 < k' c := by
    dsimp only [k']
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc.1
    linarith [log_one_add_gt_div hc2]
  rw [hk0, sub_zero, sub_zero] at hslope
  have hkx : 0 < k x := (div_pos_iff_of_pos_right hx).mp (by linarith)
  dsimp only [k] at hkx
  linarith

/-! ## Theorem 1: Type I Theta Neuron, Saddle-Node & Exact Contraction -/

private lemma thetaFlow_two_arctan (I u : ℝ) :
    thetaFlow I (2 * Real.arctan u) = 2 * (u ^ 2 + I) / (1 + u ^ 2) := by
  unfold thetaFlow
  have hcos : Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
    field_simp [ne_of_gt hpos]
    ring
  rw [hcos]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  field_simp [ne_of_gt hpos]
  ring

private lemma tendsto_tan_pi_div_two_left :
    Filter.Tendsto Real.tan (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop := by
  have hsin : Filter.Tendsto Real.sin (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 1) := by
    have h := (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left
      (nhdsWithin_le_nhds : nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) ≤ nhds (Real.pi / 2))
    rwa [Real.sin_pi_div_two] at h
  have hcos_zero : Filter.Tendsto Real.cos (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
    have h := (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left
      (nhdsWithin_le_nhds : nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) ≤ nhds (Real.pi / 2))
    rwa [Real.cos_pi_div_two] at h
  have hcos_pos : ∀ᶠ x in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)), 0 < Real.cos x := by
    have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈
        nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) := by
      have h1 : Set.Ioi (-(Real.pi / 2)) ∈ nhds (Real.pi / 2) :=
        Ioi_mem_nhds (by linarith [Real.pi_pos])
      exact Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds h1) self_mem_nhdsWithin)
        (fun x hx => ⟨hx.1, hx.2⟩)
    exact Filter.mem_of_superset hmem fun x hx => Real.cos_pos_of_mem_Ioo hx
  have hcos_gt : Filter.Tendsto Real.cos (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcos_zero hcos_pos
  have hinv : Filter.Tendsto (fun x => (Real.cos x)⁻¹)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_gt
  have hmul : Filter.Tendsto (fun x => Real.sin x * (Real.cos x)⁻¹)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsin hinv
  have htan_eq : Real.tan = fun x => Real.sin x * (Real.cos x)⁻¹ :=
    funext fun x => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  rw [htan_eq]
  exact hmul

private lemma tendsto_tan_neg_pi_div_two_right :
    Filter.Tendsto Real.tan (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) Filter.atBot := by
  have hsin : Filter.Tendsto Real.sin
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) (nhds (-1)) := by
    have h := (Real.continuous_sin.tendsto (-(Real.pi / 2))).mono_left
      (nhdsWithin_le_nhds : nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))) ≤ nhds (-(Real.pi / 2)))
    rwa [Real.sin_neg, Real.sin_pi_div_two] at h
  have hcos_zero : Filter.Tendsto Real.cos
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) (nhds 0) := by
    have h := (Real.continuous_cos.tendsto (-(Real.pi / 2))).mono_left
      (nhdsWithin_le_nhds : nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))) ≤ nhds (-(Real.pi / 2)))
    rwa [Real.cos_neg, Real.cos_pi_div_two] at h
  have hcos_pos : ∀ᶠ x in nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))), 0 < Real.cos x := by
    have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈
        nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))) := by
      have h1 : Set.Iio (Real.pi / 2) ∈ nhds (-(Real.pi / 2)) :=
        Iio_mem_nhds (by linarith [Real.pi_pos])
      exact Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds h1))
        (fun x hx => ⟨hx.1, hx.2⟩)
    exact Filter.mem_of_superset hmem fun x hx => Real.cos_pos_of_mem_Ioo hx
  have hcos_gt : Filter.Tendsto Real.cos
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcos_zero hcos_pos
  have hinv : Filter.Tendsto (fun x => (Real.cos x)⁻¹)
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_gt
  have hmul : Filter.Tendsto (fun x => Real.sin x * (Real.cos x)⁻¹)
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) Filter.atBot :=
    Filter.Tendsto.neg_mul_atTop (by norm_num : (-1 : ℝ) < 0) hsin hinv
  have htan_eq : Real.tan = fun x => Real.sin x * (Real.cos x)⁻¹ :=
    funext fun x => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  rw [htan_eq]
  exact hmul

theorem solution_theta_neuron_saddle_node_and_exact_contraction :
    StatementThetaNeuronSaddleNodeAndExactContraction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I hI
    have h1mI : 0 < 1 - I := by linarith
    set c := (1 + I) / (1 - I)
    have hc_ge : -1 ≤ c := by
      dsimp only [c]; rw [le_div_iff₀ h1mI]; linarith
    have hc_le : c ≤ 1 := by
      dsimp only [c]; rw [div_le_iff₀ h1mI]; linarith
    have hcos_fp : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_ge hc_le
    have hsin_fp : Real.sin (Real.arccos c) = 2 * Real.sqrt (-I) / (1 - I) := by
      rw [Real.sin_arccos]
      have h1 : 1 - c ^ 2 = (2 * Real.sqrt (-I) / (1 - I)) ^ 2 := by
        dsimp only [c]
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        field_simp [ne_of_gt h1mI]
        ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have hfp_pos : thetaFlow I (thetaFPPos I) = 0 := by
      unfold thetaFlow thetaFPPos
      rw [hcos_fp]; dsimp only [c]; field_simp [ne_of_gt h1mI]; ring
    have hfp_neg : thetaFlow I (thetaFPNeg I) = 0 := by
      unfold thetaFlow thetaFPNeg
      rw [Real.cos_neg, hcos_fp]; dsimp only [c]; field_simp [ne_of_gt h1mI]; ring
    have hdbl : thetaFPPos I = 2 * Real.arccos (1 / Real.sqrt (1 - I)) := by
      unfold thetaFPPos
      set s := 1 / Real.sqrt (1 - I)
      have hs_pos : 0 < s := by positivity
      have hs_le1 : s ≤ 1 := by
        dsimp only [s]
        rw [div_le_one (Real.sqrt_pos.mpr h1mI)]
        have : (1 : ℝ) ≤ Real.sqrt (1 - I) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 - I) := Real.sqrt_le_sqrt (by linarith)
        exact this
      set u := Real.arccos s
      have hu_nonneg : 0 ≤ u := Real.arccos_nonneg s
      have hu_le : u ≤ Real.pi / 2 := by
        have h0 : Real.arccos 0 = Real.pi / 2 := Real.arccos_zero
        rw [← h0]
        exact Real.arccos_le_arccos (le_of_lt hs_pos)
      have hcos2u : Real.cos (2 * u) = c := by
        rw [Real.cos_two_mul, Real.cos_arccos (by linarith) hs_le1]
        dsimp only [s, c]
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h1mI)]
        field_simp [ne_of_gt h1mI]
        ring
      have harc := Real.arccos_cos (by linarith : 0 ≤ 2 * u) (by linarith : 2 * u ≤ Real.pi)
      rw [hcos2u] at harc
      exact harc
    have hd_pos : thetaFlowDeriv I (thetaFPPos I) = 2 * Real.sqrt (-I) := by
      unfold thetaFlowDeriv thetaFPPos
      rw [hsin_fp]
      field_simp [ne_of_gt h1mI]
    have hd_neg : thetaFlowDeriv I (thetaFPNeg I) = -2 * Real.sqrt (-I) := by
      unfold thetaFlowDeriv thetaFPNeg
      rw [Real.sin_neg, hsin_fp]
      field_simp [ne_of_gt h1mI]
    have hsqrt_pos : 0 < Real.sqrt (-I) := Real.sqrt_pos.mpr (by linarith)
    exact ⟨hfp_neg, hfp_pos, hdbl, hd_neg, hd_pos, by linarith, by linarith⟩
  · refine ⟨fun theta => ?_, ?_, ?_⟩
    · unfold thetaFlow; linarith [Real.cos_le_one theta]
    · unfold thetaFlow; simp
    · unfold thetaFlowDeriv; simp
  · intro I hI
    have hsqI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
    have hsqI_sq : Real.sqrt I ^ 2 = I := Real.sq_sqrt (le_of_lt hI)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro theta
      unfold thetaFlow
      have hle := Real.cos_le_one theta
      have hge := Real.neg_one_le_cos theta
      by_cases h1 : Real.cos theta = 1
      · rw [h1]; linarith
      · have : Real.cos theta < 1 := lt_of_le_of_ne hle h1
        nlinarith
    · intro t ht1 ht2
      have harg_lo : -(Real.pi / 2) < Real.sqrt I * t := by
        unfold thetaPeriod at ht1
        have hmul := mul_lt_mul_of_pos_left ht1 hsqI
        have hrhs : Real.sqrt I * -(Real.pi / Real.sqrt I / 2) = -(Real.pi / 2) := by
          field_simp [ne_of_gt hsqI]
        linarith
      have harg_hi : Real.sqrt I * t < Real.pi / 2 := by
        unfold thetaPeriod at ht2
        have hmul := mul_lt_mul_of_pos_left ht2 hsqI
        have hrhs : Real.sqrt I * (Real.pi / Real.sqrt I / 2) = Real.pi / 2 := by
          field_simp [ne_of_gt hsqI]
        linarith
      have hcos_pos : 0 < Real.cos (Real.sqrt I * t) :=
        Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩
      have hcos_ne : Real.cos (Real.sqrt I * t) ≠ 0 := ne_of_gt hcos_pos
      have hlin : HasDerivAt (fun s : ℝ => Real.sqrt I * s) (Real.sqrt I) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sqrt I)
      have htan : HasDerivAt (fun s : ℝ => Real.tan (Real.sqrt I * s))
          (Real.sqrt I / Real.cos (Real.sqrt I * t) ^ 2) t := by
        have h : HasDerivAt (fun s : ℝ => Real.tan (Real.sqrt I * s))
            (1 / Real.cos (Real.sqrt I * t) ^ 2 * Real.sqrt I) t :=
          (Real.hasDerivAt_tan hcos_ne).comp t hlin
        have hval : 1 / Real.cos (Real.sqrt I * t) ^ 2 * Real.sqrt I =
            Real.sqrt I / Real.cos (Real.sqrt I * t) ^ 2 := by ring
        rwa [hval] at h
      have hu : HasDerivAt (fun s : ℝ => Real.sqrt I * Real.tan (Real.sqrt I * s))
          (Real.sqrt I * (Real.sqrt I / Real.cos (Real.sqrt I * t) ^ 2)) t :=
        htan.const_mul (Real.sqrt I)
      have hatan : HasDerivAt (thetaSol I)
          (2 * (1 / (1 + (Real.sqrt I * Real.tan (Real.sqrt I * t)) ^ 2) *
            (Real.sqrt I * (Real.sqrt I / Real.cos (Real.sqrt I * t) ^ 2)))) t := by
        have h := ((Real.hasDerivAt_arctan _).comp t hu).const_mul 2
        have hfun : (fun s : ℝ => 2 * (Real.arctan ∘ fun r => Real.sqrt I * Real.tan (Real.sqrt I * r)) s) =
            thetaSol I := rfl
        rwa [hfun] at h
      convert hatan using 1
      unfold thetaSol
      rw [thetaFlow_two_arctan]
      set a := Real.sqrt I * t
      have htan_sq : 1 + Real.tan a ^ 2 = (Real.cos a ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        have hsc := Real.sin_sq_add_cos_sq a
        field_simp [hcos_ne]
        linarith
      have hden_pos : (1 + (Real.sqrt I * Real.tan a) ^ 2) ≠ 0 := by positivity
      have hnum : (Real.sqrt I * Real.tan a) ^ 2 + I = I * (1 + Real.tan a ^ 2) := by
        rw [mul_pow, hsqI_sq]; ring
      rw [hnum, htan_sq]
      field_simp [hden_pos, hcos_ne]
      exact hsqI_sq.symm
    · have hlin_t : Filter.Tendsto (fun t : ℝ => Real.sqrt I * t)
          (nhdsWithin (thetaPeriod I / 2) (Set.Iio (thetaPeriod I / 2)))
          (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have heq : Real.sqrt I * (thetaPeriod I / 2) = Real.pi / 2 := by
            unfold thetaPeriod; field_simp [ne_of_gt hsqI]
          rw [← heq]
          exact ((continuous_const.mul continuous_id).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        · refine Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_
          change Real.sqrt I * t < Real.pi / 2
          have hmul := mul_lt_mul_of_pos_left ht hsqI
          have heq : Real.sqrt I * (thetaPeriod I / 2) = Real.pi / 2 := by
            unfold thetaPeriod; field_simp [ne_of_gt hsqI]
          linarith
      have htan_t := tendsto_tan_pi_div_two_left.comp hlin_t
      have hmul_t := Filter.Tendsto.const_mul_atTop hsqI htan_t
      have hatan_t := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul_t
      have h2 := hatan_t.const_mul 2
      have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
      rw [h2pi] at h2
      exact h2
    · have hlin_t : Filter.Tendsto (fun t : ℝ => Real.sqrt I * t)
          (nhdsWithin (-(thetaPeriod I / 2)) (Set.Ioi (-(thetaPeriod I / 2))))
          (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have heq : Real.sqrt I * -(thetaPeriod I / 2) = -(Real.pi / 2) := by
            unfold thetaPeriod; field_simp [ne_of_gt hsqI]
          rw [← heq]
          exact ((continuous_const.mul continuous_id).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        · refine Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_
          change -(Real.pi / 2) < Real.sqrt I * t
          have hmul := mul_lt_mul_of_pos_left ht hsqI
          have heq : Real.sqrt I * -(thetaPeriod I / 2) = -(Real.pi / 2) := by
            unfold thetaPeriod; field_simp [ne_of_gt hsqI]
          linarith
      have htan_t := tendsto_tan_neg_pi_div_two_right.comp hlin_t
      have hmul_t := Filter.Tendsto.const_mul_atBot hsqI htan_t
      have hatan_t := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hmul_t
      have h2 := hatan_t.const_mul 2
      have h2pi : (2 : ℝ) * -(Real.pi / 2) = -Real.pi := by ring
      rw [h2pi] at h2
      exact h2
  · intro I g tau_i t_star t hI hIg htau
    have hg : 0 < g := by linarith
    constructor
    · unfold thetaQSSLifetime
      constructor
      · intro hlt
        have h1 : I / g < Real.exp (-(t - t_star) / tau_i) := (div_lt_iff₀ hg).mpr (by linarith)
        have hlog := Real.log_lt_log (div_pos hI hg) h1
        rw [Real.log_exp, Real.log_div (ne_of_gt hI) (ne_of_gt hg)] at hlog
        rw [Real.log_div (ne_of_gt hg) (ne_of_gt hI)]
        have hmul := mul_lt_mul_of_pos_left hlog htau
        have hrhs : tau_i * (-(t - t_star) / tau_i) = -(t - t_star) := by
          field_simp [ne_of_gt htau]
        linarith
      · intro hlt
        have hdiv : (t - t_star) / tau_i < Real.log (g / I) := (div_lt_iff₀ htau).mpr (by linarith)
        have hneg : Real.log (I / g) < -(t - t_star) / tau_i := by
          rw [Real.log_div (ne_of_gt hg) (ne_of_gt hI)] at hdiv
          rw [Real.log_div (ne_of_gt hI) (ne_of_gt hg), neg_div]
          linarith
        have hexp := Real.exp_lt_exp.mpr hneg
        rw [Real.exp_log (div_pos hI hg)] at hexp
        have := (div_lt_iff₀ hg).mp hexp
        linarith
    · have h1m : 0 < 1 - (I - g) := by linarith
      set c := (1 + (I - g)) / (1 - (I - g))
      have hsin_fp : Real.sin (Real.arccos c) = 2 * Real.sqrt (g - I) / (1 - (I - g)) := by
        rw [Real.sin_arccos]
        have h1 : 1 - c ^ 2 = (2 * Real.sqrt (g - I) / (1 - (I - g))) ^ 2 := by
          dsimp only [c]
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
          field_simp [ne_of_gt h1m]
          ring
        rw [h1, Real.sqrt_sq (by positivity)]
      unfold thetaFlowDeriv thetaFPNeg
      rw [Real.sin_neg, hsin_fp]
      field_simp [ne_of_gt h1m]
  · intro I g tau_i hI hIg htau
    have hg : 0 < g := by linarith
    have hsqI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s _ hs_lt
      have hw_pos : 0 < g * Real.exp (-s / tau_i) - I := by
        unfold thetaQSSLifetime at hs_lt
        have hdiv : s / tau_i < Real.log (g / I) := (div_lt_iff₀ htau).mpr (by linarith)
        have hneg : Real.log (I / g) < -s / tau_i := by
          rw [Real.log_div (ne_of_gt hg) (ne_of_gt hI)] at hdiv
          rw [Real.log_div (ne_of_gt hI) (ne_of_gt hg), neg_div]
          linarith
        have hexp := Real.exp_lt_exp.mpr hneg
        rw [Real.exp_log (div_pos hI hg)] at hexp
        have := (div_lt_iff₀ hg).mp hexp
        linarith
      set w := g * Real.exp (-s / tau_i) - I
      have hu_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
      have hlin : HasDerivAt (fun r : ℝ => -r / tau_i) (-1 / tau_i) s :=
        ((hasDerivAt_id s).neg).div_const tau_i
      have hexp : HasDerivAt (fun r : ℝ => g * Real.exp (-r / tau_i) - I)
          (g * (Real.exp (-s / tau_i) * (-1 / tau_i))) s := by
        have h := ((Real.hasDerivAt_exp _).comp s hlin).const_mul g |>.sub_const I
        have hfun : (fun r : ℝ => g * (Real.exp ∘ fun u => -u / tau_i) r - I) =
            (fun r : ℝ => g * Real.exp (-r / tau_i) - I) := rfl
        rwa [hfun] at h
      have hsqrt_w : HasDerivAt (fun r : ℝ => Real.sqrt (g * Real.exp (-r / tau_i) - I))
          ((g * (Real.exp (-s / tau_i) * (-1 / tau_i))) / (2 * Real.sqrt w)) s :=
        hexp.sqrt (ne_of_gt hw_pos)
      have hsqrt_div : HasDerivAt (fun r : ℝ => Real.sqrt ((g * Real.exp (-r / tau_i) - I) / I))
          ((g * (Real.exp (-s / tau_i) * (-1 / tau_i)) / I) / (2 * Real.sqrt (w / I))) s :=
        (hexp.div_const I).sqrt (ne_of_gt (div_pos hw_pos hI))
      have hatan : HasDerivAt
          (fun r : ℝ => Real.arctan (Real.sqrt ((g * Real.exp (-r / tau_i) - I) / I)))
          ((1 / (1 + Real.sqrt (w / I) ^ 2)) *
            ((g * (Real.exp (-s / tau_i) * (-1 / tau_i)) / I) / (2 * Real.sqrt (w / I)))) s := by
        have h := (Real.hasDerivAt_arctan _).comp s hsqrt_div
        have hfun : (Real.arctan ∘ fun r => Real.sqrt ((g * Real.exp (-r / tau_i) - I) / I)) =
            (fun r => Real.arctan (Real.sqrt ((g * Real.exp (-r / tau_i) - I) / I))) := rfl
        rwa [hfun] at h
      have hcomb : HasDerivAt (thetaContractionAntideriv I g tau_i)
          (-4 * tau_i * ((g * (Real.exp (-s / tau_i) * (-1 / tau_i))) / (2 * Real.sqrt w) -
            Real.sqrt I * ((1 / (1 + Real.sqrt (w / I) ^ 2)) *
              ((g * (Real.exp (-s / tau_i) * (-1 / tau_i)) / I) / (2 * Real.sqrt (w / I)))))) s := by
        unfold thetaContractionAntideriv
        exact (hsqrt_w.sub (hatan.const_mul (Real.sqrt I))).const_mul (-4 * tau_i)
      convert hcomb using 1
      have hsq_wi : Real.sqrt (w / I) = Real.sqrt w / Real.sqrt I := Real.sqrt_div (le_of_lt hw_pos) I
      have hsq_wi_sq : Real.sqrt (w / I) ^ 2 = w / I := Real.sq_sqrt (le_of_lt (div_pos hw_pos hI))
      have hsq_w_sq : Real.sqrt w ^ 2 = w := Real.sq_sqrt (le_of_lt hw_pos)
      have hsq_I_sq : Real.sqrt I ^ 2 = I := Real.sq_sqrt (le_of_lt hI)
      have hge_eq : g * (Real.exp (-s / tau_i) * (-1 / tau_i)) = -(w + I) / tau_i := by
        dsimp only [w]; ring
      rw [hsq_wi_sq, hsq_wi, hge_eq]
      have hden1 : (1 + w / I) ≠ 0 := by positivity
      field_simp [ne_of_gt htau, ne_of_gt hI, ne_of_gt hsqI, ne_of_gt hu_pos, hden1]
      rw [hsq_w_sq, hsq_I_sq]
      ring
    · unfold thetaContractionAntideriv thetaQSSLifetime thetaExactContraction
      have hdiv_cancel : -(tau_i * Real.log (g / I)) / tau_i = -Real.log (g / I) := by
        field_simp [ne_of_gt htau]
      rw [hdiv_cancel, Real.exp_neg, Real.exp_log (div_pos hg hI)]
      have hzero : g * (g / I)⁻¹ - I = 0 := by
        field_simp [ne_of_gt hg, ne_of_gt hI]; ring
      rw [hzero, zero_div, Real.sqrt_zero, Real.arctan_zero]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, sub_zero, zero_sub,
        neg_mul, neg_neg]
    · unfold thetaExactContraction
      set x := Real.sqrt ((g - I) / I)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos (by linarith) hI)
      have hsq_eq : Real.sqrt (g - I) = Real.sqrt I * x := by
        dsimp only [x]; rw [Real.sqrt_div (by linarith), mul_div_cancel₀ _ (ne_of_gt hsqI)]
      rw [hsq_eq]
      have hatan_lt := arctan_lt_self_of_pos hx_pos
      have hsub_pos : 0 < Real.sqrt I * x - Real.sqrt I * Real.arctan x := by nlinarith
      nlinarith
    · unfold thetaExactContraction
      set x := Real.sqrt ((g - I) / I)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos (by linarith) hI)
      have hatan_pos : 0 < Real.arctan x := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hx_pos
      have hpos : 0 < 4 * tau_i * (Real.sqrt I * Real.arctan x) := by positivity
      linarith
    · unfold thetaExactContraction thetaProxyContraction thetaTau0
      set x := Real.sqrt ((g - I) / I)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos (by linarith) hI)
      have hsq_eq : Real.sqrt (g - I) = Real.sqrt I * x := by
        dsimp only [x]; rw [Real.sqrt_div (by linarith), mul_div_cancel₀ _ (ne_of_gt hsqI)]
      have hratio : g / I = 1 + x ^ 2 := by
        dsimp only [x]; rw [Real.sq_sqrt (le_of_lt (div_pos (by linarith) hI))]
        field_simp [ne_of_gt hI]; ring
      rw [one_div, div_inv_eq_mul, hsq_eq, hratio]
      have hkey := three_sub_arctan_lt_mul_log hx_pos
      have hfactor : 0 < 2 * tau_i * Real.sqrt I := by positivity
      have hmul := mul_lt_mul_of_pos_left hkey hfactor
      linarith
  · unfold thetaTau0
    have hlog_gt : (4 / 5 : ℝ) < Real.log ((1 / 4 : ℝ) / (1 / 10 : ℝ)) := by
      have hr : (1 / 4 : ℝ) / (1 / 10 : ℝ) = 5 / 2 := by norm_num
      rw [hr]
      have he_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have he4 : Real.exp 1 ^ 4 < (5 / 2 : ℝ) ^ 5 := by
        have h1 : Real.exp 1 ^ 4 < (272 / 100 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
        have h2 : (272 / 100 : ℝ) ^ 4 < (5 / 2 : ℝ) ^ 5 := by norm_num
        linarith
      have hexp4 : Real.exp 4 < (5 / 2 : ℝ) ^ 5 := by
        simpa [← Real.exp_nat_mul] using he4
      have hlog5 := Real.log_lt_log (Real.exp_pos 4) hexp4
      rw [Real.log_exp, Real.log_pow] at hlog5
      push_cast at hlog5
      linarith
    have hsq_pos : 0 < Real.sqrt ((1 / 4 : ℝ) - 1 / 10) := Real.sqrt_pos.mpr (by norm_num)
    have hlog_pos : 0 < Real.log ((1 / 4 : ℝ) / (1 / 10 : ℝ)) := by linarith
    have hsq_gt : (3 / 8 : ℝ) < Real.sqrt ((1 / 4 : ℝ) - 1 / 10) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hden_pos : 0 < 2 * Real.sqrt ((1 / 4 : ℝ) - 1 / 10) *
        Real.log ((1 / 4 : ℝ) / (1 / 10 : ℝ)) := by positivity
    rw [mul_one_div, div_le_iff₀ hden_pos]
    nlinarith

/-! ## Theorem 2: Classical Hodgkin-Huxley Well-Posedness & Trapping Region -/

private lemma phiExpm1_pos (x : ℝ) : 0 < phiExpm1 x := by
  unfold phiExpm1
  split_ifs with h0
  · norm_num
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hexp : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hgt (by linarith)

private lemma tendsto_phiExpm1_zero : Filter.Tendsto phiExpm1 (nhds 0) (nhds 1) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id 0).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-0) * (-1)) 0 := by
      have h := (Real.hasDerivAt_exp _).comp 0 hneg
      have hfun : (Real.exp ∘ fun x : ℝ => -x) = (fun x : ℝ => Real.exp (-x)) := rfl
      rwa [hfun] at h
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (0 - Real.exp (-0) * (-1)) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).sub hexp
    have hval : 0 - Real.exp (-0) * (-1) = 1 := by simp
    rwa [hval] at hsub
  have hslope : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine h.congr fun x => ?_
    simp [zero_add, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  have hinv : Filter.Tendsto (fun x : ℝ => ((1 - Real.exp (-x)) / x)⁻¹)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    simpa using hslope.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hwithin : Filter.Tendsto phiExpm1 (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 0 := hx
    simp only [phiExpm1, if_neg hne, inv_div]
  have h0 : phiExpm1 0 = 1 := by simp [phiExpm1]
  rw [Metric.tendsto_nhds]
  intro eps heps
  have hmem := (Metric.tendsto_nhds.mp hwithin) eps heps
  rw [eventually_nhdsWithin_iff] at hmem
  filter_upwards [hmem] with x hx
  by_cases h0x : x = 0
  · subst h0x; rw [h0, dist_self]; exact heps
  · exact hx h0x

private lemma phiExpm1_hasDerivAt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt phiExpm1
      ((1 - Real.exp (-x) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x := by
  have hden_ne : 1 - Real.exp (-x) ≠ 0 := by
    intro h
    have h1 : Real.exp (-x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have : -x = 0 := Real.exp_injective h1
    exact hx (by linarith)
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) x := (hasDerivAt_id x).neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-x) * (-1)) x := by
    have h := (Real.hasDerivAt_exp _).comp x hneg
    have hfun : (Real.exp ∘ fun s : ℝ => -s) = (fun s : ℝ => Real.exp (-s)) := rfl
    rwa [hfun] at h
  have hden : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-x)) x := by
    have h : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (0 - Real.exp (-x) * (-1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hexp
    have hval : 0 - Real.exp (-x) * (-1) = Real.exp (-x) := by ring
    rwa [hval] at h
  have hdiv : HasDerivAt (fun s : ℝ => s / (1 - Real.exp (-s)))
      ((1 * (1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x :=
    (hasDerivAt_id x).div hden hden_ne
  have heq : phiExpm1 =ᶠ[nhds x] (fun s : ℝ => s / (1 - Real.exp (-s))) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with s hs
    simp [phiExpm1, hs]
  have hfinal := hdiv.congr_of_eventuallyEq heq
  have hval : (1 * (1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 =
      (1 - Real.exp (-x) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by ring
  rwa [hval] at hfinal

private lemma phiExpm1_deriv_pos {x : ℝ} (hx : x ≠ 0) :
    0 < (1 - Real.exp (-x) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by
  have hden_ne : 1 - Real.exp (-x) ≠ 0 := by
    intro h
    have h1 : Real.exp (-x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have : -x = 0 := Real.exp_injective h1
    exact hx (by linarith)
  have hnum : 1 - Real.exp (-x) - x * Real.exp (-x) =
      Real.exp (-x) * (Real.exp x - 1 - x) := by
    rw [mul_sub, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  rw [hnum]
  have hgt : 0 < Real.exp x - 1 - x := by linarith [Real.add_one_lt_exp hx]
  have hpos_num : 0 < Real.exp (-x) * (Real.exp x - 1 - x) := mul_pos (Real.exp_pos _) hgt
  exact div_pos hpos_num (sq_pos_of_ne_zero hden_ne)

private lemma phiExpm1_strictMono : StrictMono phiExpm1 := by
  have hcont : Continuous phiExpm1 := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, show phiExpm1 0 = 1 by simp [phiExpm1]]
      exact tendsto_phiExpm1_zero
    · exact (phiExpm1_hasDerivAt_of_ne_zero hx).continuousAt
  have hpos_side : ∀ a b : ℝ, 0 ≤ a → a < b → phiExpm1 a < phiExpm1 b := fun a b ha hab => by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope phiExpm1
      (fun t => (1 - Real.exp (-t) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2)
      hab hcont.continuousOn (fun t ht => phiExpm1_hasDerivAt_of_ne_zero (ne_of_gt (by linarith [ht.1])))
    have hc_pos : 0 < c := by linarith [hc.1]
    have hd := phiExpm1_deriv_pos (ne_of_gt hc_pos)
    have hdiv : 0 < (phiExpm1 b - phiExpm1 a) / (b - a) := by linarith
    have := (div_pos_iff_of_pos_right (by linarith : 0 < b - a)).mp hdiv
    linarith
  have hneg_side : ∀ a b : ℝ, a < b → b ≤ 0 → phiExpm1 a < phiExpm1 b := fun a b hab hb => by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope phiExpm1
      (fun t => (1 - Real.exp (-t) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2)
      hab hcont.continuousOn (fun t ht => phiExpm1_hasDerivAt_of_ne_zero (ne_of_lt (by linarith [ht.2])))
    have hc_neg : c < 0 := by linarith [hc.2]
    have hd := phiExpm1_deriv_pos (ne_of_lt hc_neg)
    have hdiv : 0 < (phiExpm1 b - phiExpm1 a) / (b - a) := by linarith
    have := (div_pos_iff_of_pos_right (by linarith : 0 < b - a)).mp hdiv
    linarith
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact hpos_side a b ha hab
  · by_cases hb : b ≤ 0
    · exact hneg_side a b hab hb
    · exact lt_trans (hneg_side a 0 (by linarith) le_rfl) (hpos_side 0 b le_rfl (by linarith))

private lemma gateInf_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < gateInf a b ∧ gateInf a b < 1 := by
  unfold gateInf
  exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma gateInf_strictMono_of {a b : ℝ → ℝ}
    (ha_pos : ∀ x, 0 < a x) (hb_pos : ∀ x, 0 < b x)
    (ha_mono : StrictMono a) (hb_anti : StrictAnti b) :
    StrictMono (fun x => gateInf (a x) (b x)) := by
  intro x y hxy
  unfold gateInf
  rw [div_lt_div_iff₀ (add_pos (ha_pos x) (hb_pos x)) (add_pos (ha_pos y) (hb_pos y))]
  have ha_lt := ha_mono hxy
  have hb_lt := hb_anti hxy
  nlinarith [ha_pos x, hb_pos y]

private lemma gateInf_strictAnti_of {a b : ℝ → ℝ}
    (ha_pos : ∀ x, 0 < a x) (hb_pos : ∀ x, 0 < b x)
    (ha_anti : StrictAnti a) (hb_mono : StrictMono b) :
    StrictAnti (fun x => gateInf (a x) (b x)) := by
  intro x y hxy
  unfold gateInf
  rw [div_lt_div_iff₀ (add_pos (ha_pos y) (hb_pos y)) (add_pos (ha_pos x) (hb_pos x))]
  have ha_lt := ha_anti hxy
  have hb_lt := hb_mono hxy
  nlinarith [ha_pos y, hb_pos x]

theorem solution_hodgkin_huxley_well_posedness_and_trapping_region :
    StatementHodgkinHuxleyWellPosednessAndTrappingRegion := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨phiExpm1_pos, by simp [phiExpm1], tendsto_phiExpm1_zero, phiExpm1_strictMono⟩
  · intro V
    have ham : 0 < hhAlphaM V := phiExpm1_pos _
    have hbm : 0 < hhBetaM V := by unfold hhBetaM; positivity
    have hah : 0 < hhAlphaH V := by unfold hhAlphaH; positivity
    have hbh : 0 < hhBetaH V := by unfold hhBetaH; positivity
    have han : 0 < hhAlphaN V := by unfold hhAlphaN; exact mul_pos (by norm_num) (phiExpm1_pos _)
    have hbn : 0 < hhBetaN V := by unfold hhBetaN; positivity
    have hm := gateInf_mem_Ioo ham hbm
    have hh := gateInf_mem_Ioo hah hbh
    have hn := gateInf_mem_Ioo han hbn
    refine ⟨ham, hbm, hah, hbh, han, hbn, hm.1, hm.2, hh.1, hh.2, hn.1, hn.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold gateDot; linarith
    · unfold gateDot; linarith
    · unfold gateDot; linarith
    · unfold gateDot; linarith
    · unfold gateDot; linarith
    · unfold gateDot; linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold hhAlphaM phiExpm1; norm_num
    · unfold hhAlphaN phiExpm1; norm_num
    · refine gateInf_strictMono_of (fun _ => phiExpm1_pos _)
        (fun _ => by unfold hhBetaM; positivity) ?_ ?_
      · intro x y hxy; exact phiExpm1_strictMono (by linarith)
      · intro x y hxy
        unfold hhBetaM
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
    · refine gateInf_strictAnti_of (fun _ => by unfold hhAlphaH; positivity)
        (fun _ => by unfold hhBetaH; positivity) ?_ ?_
      · intro x y hxy
        unfold hhAlphaH
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
      · intro x y hxy
        unfold hhBetaH
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        linarith [Real.exp_lt_exp.mpr (show -(y + 40) / 10 < -(x + 40) / 10 by linarith)]
    · refine gateInf_strictMono_of
        (fun _ => by unfold hhAlphaN; exact mul_pos (by norm_num) (phiExpm1_pos _))
        (fun _ => by unfold hhBetaN; positivity) ?_ ?_
      · intro x y hxy
        unfold hhAlphaN
        exact mul_lt_mul_of_pos_left (phiExpm1_strictMono (by linarith)) (by norm_num)
      · intro x y hxy
        unfold hhBetaN
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
  · have hrho_eq : ∀ V : ℝ, rhoSmooth V = 1 / (1 + Real.exp (-(V / 2))) := fun V => by
      unfold rhoSmooth
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hp : 0 < Real.exp (V / 4) := Real.exp_pos _
      have hm : 0 < Real.exp (-(V / 4)) := Real.exp_pos _
      have hden : Real.exp (V / 4) + Real.exp (-(V / 4)) ≠ 0 := by positivity
      have hden2 : 1 + Real.exp (-(V / 2)) ≠ 0 := by positivity
      have hstep : Real.exp (V / 4) * Real.exp (-(V / 2)) = Real.exp (-(V / 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      field_simp [hden, hden2]
      calc (Real.exp (V / 4) + Real.exp (-(V / 4)) + (Real.exp (V / 4) - Real.exp (-(V / 4)))) *
            (1 + Real.exp (-(V / 2)))
          = 2 * Real.exp (V / 4) + 2 * (Real.exp (V / 4) * Real.exp (-(V / 2))) := by ring
        _ = 2 * Real.exp (V / 4) + 2 * Real.exp (-(V / 4)) := by rw [hstep]
        _ = 2 * (Real.exp (V / 4) + Real.exp (-(V / 4))) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V
      refine ⟨hrho_eq V, ?_, ?_, ?_⟩
      · rw [hrho_eq]; positivity
      · rw [hrho_eq, div_lt_one (by positivity)]; linarith [Real.exp_pos (-(V / 2))]
      · rw [hrho_eq (-V), hrho_eq V]
        have h1 : 1 + Real.exp (-(-V / 2)) ≠ 0 := by positivity
        have h2 : 1 + Real.exp (-(V / 2)) ≠ 0 := by positivity
        have hneg : -(-V / 2) = V / 2 := by ring
        have hprod : Real.exp (V / 2) * Real.exp (-(V / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [hneg] at h1 ⊢
        field_simp [h1, h2]
        nlinarith
    · unfold rhoSmooth; norm_num
    · intro x y hxy
      rw [hrho_eq x, hrho_eq y, one_div_lt_one_div (by positivity) (by positivity)]
      linarith [Real.exp_lt_exp.mpr (show -(y / 2) < -(x / 2) by linarith)]
    · intro tauR tauD V s htauR htauD
      have hrho_pos : 0 < rhoSmooth V := by rw [hrho_eq]; positivity
      have hrho_lt1 : rhoSmooth V < 1 := by
        rw [hrho_eq, div_lt_one (by positivity)]; linarith [Real.exp_pos (-(V / 2))]
      have hden_pos : 0 < rhoSmooth V / tauR + 1 / tauD := by positivity
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold synGateDot; rw [sub_zero, mul_one, zero_div, sub_zero]; positivity
      · unfold synGateDot; rw [sub_self, mul_zero, zero_div, zero_sub]; exact neg_lt_zero.mpr (div_pos one_pos htauD)
      · unfold synGateInf; positivity
      · unfold synGateInf
        rw [div_lt_div_iff₀ hden_pos (by positivity)]
        field_simp [ne_of_gt htauR, ne_of_gt htauD]
        nlinarith
      · unfold synGateDot synGateInf
        field_simp [ne_of_gt htauR, ne_of_gt htauD, ne_of_gt hden_pos]
        ring
  · intro p I g s Vsyn V m h n hC hgNa hgK hgL hg hs0 hs1 hm0 hm1 hh0 hh1 hn0 hn1
    dsimp only
    set Vlo := min (min p.VNa p.VK) (min p.VL Vsyn)
    set Vhi := max (max p.VNa p.VK) (max p.VL Vsyn)
    have hVlo_Na : Vlo ≤ p.VNa := le_trans (min_le_left _ _) (min_le_left _ _)
    have hVlo_K : Vlo ≤ p.VK := le_trans (min_le_left _ _) (min_le_right _ _)
    have hVlo_L : Vlo ≤ p.VL := le_trans (min_le_right _ _) (min_le_left _ _)
    have hVlo_syn : Vlo ≤ Vsyn := le_trans (min_le_right _ _) (min_le_right _ _)
    have hVhi_Na : p.VNa ≤ Vhi := le_trans (le_max_left _ _) (le_max_left _ _)
    have hVhi_K : p.VK ≤ Vhi := le_trans (le_max_right _ _) (le_max_left _ _)
    have hVhi_L : p.VL ≤ Vhi := le_trans (le_max_left _ _) (le_max_right _ _)
    have hVhi_syn : Vsyn ≤ Vhi := le_trans (le_max_right _ _) (le_max_right _ _)
    constructor
    · intro hlt
      unfold hhVDot hhIonicCurrent
      apply div_pos _ hC
      have hmin_nonpos : min I 0 / p.gL ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right I 0) (le_of_lt hgL)
      have hV_le_Vlo : V < Vlo := by linarith
      have hNa_nn : 0 ≤ p.gNa * m ^ 3 * h * (p.VNa - V) := by
        have : 0 ≤ p.VNa - V := by linarith
        positivity
      have hK_nn : 0 ≤ p.gK * n ^ 4 * (p.VK - V) := by
        have : 0 ≤ p.VK - V := by linarith
        positivity
      have hsyn_nn : 0 ≤ g * s * (Vsyn - V) := by
        have : 0 ≤ Vsyn - V := by linarith
        positivity
      have hL_I : 0 < p.gL * (p.VL - V) + I := by
        have h1 : p.gL * (Vlo - V) + min I 0 > 0 := by
          have := mul_lt_mul_of_pos_left hlt hgL
          have hmul : p.gL * (Vlo + min I 0 / p.gL) = p.gL * Vlo + min I 0 := by
            field_simp [ne_of_gt hgL]
          linarith
        have h2 : p.gL * (Vlo - V) ≤ p.gL * (p.VL - V) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hgL)
        have h3 : min I 0 ≤ I := min_le_left I 0
        linarith
      linarith
    · intro hgt
      unfold hhVDot hhIonicCurrent
      apply div_neg_of_neg_of_pos _ hC
      have hmax_nn : 0 ≤ max I 0 / p.gL := div_nonneg (le_max_right I 0) (le_of_lt hgL)
      have hVhi_lt_V : Vhi < V := by linarith
      have hNa_np : p.gNa * m ^ 3 * h * (p.VNa - V) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hK_np : p.gK * n ^ 4 * (p.VK - V) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hsyn_np : g * s * (Vsyn - V) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hL_I : p.gL * (p.VL - V) + I < 0 := by
        have h1 : p.gL * (Vhi - V) + max I 0 < 0 := by
          have := mul_lt_mul_of_pos_left hgt hgL
          have hmul : p.gL * (Vhi + max I 0 / p.gL) = p.gL * Vhi + max I 0 := by
            field_simp [ne_of_gt hgL]
          linarith
        have h2 : p.gL * (p.VL - V) ≤ p.gL * (Vhi - V) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hgL)
        have h3 : I ≤ max I 0 := le_max_left I 0
        linarith
      linarith
  · intro g s V m h n hg hs0 hs1 hm0 hm1 hh0 hh1 hn0 hn1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hV
      unfold hhVDot hhIonicCurrent classicalHHParams; dsimp only
      have h1 : 0 ≤ 120 * m ^ 3 * h * (45 - V) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ 36 * n ^ 4 * (-82 - V) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ g * s * (-80 - V) := mul_nonneg (by positivity) (by linarith)
      linarith
    · intro hV
      unfold hhVDot hhIonicCurrent classicalHHParams; dsimp only
      have h1 : 120 * m ^ 3 * h * (45 - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h2 : 36 * n ^ 4 * (-82 - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h3 : g * s * (-80 - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    · intro hV
      unfold hhVDot hhIonicCurrent classicalHHParams; dsimp only
      have h1 : 0 ≤ 120 * m ^ 3 * h * (45 - V) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ 36 * n ^ 4 * (-82 - V) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ g * s * (-65 - V) := mul_nonneg (by positivity) (by linarith)
      linarith
    · intro hV
      unfold hhVDot hhIonicCurrent classicalHHParams; dsimp only
      have h1 : 120 * m ^ 3 * h * (45 - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h2 : 36 * n ^ 4 * (-82 - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h3 : g * s * (-65 - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith

/-! ## Theorem 3: 4x4 Arrowhead Jacobian, Routh-Hurwitz Hopf & Shunting Stabilization -/

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have ha00 : (0 : Fin 4).succAbove (0 : Fin 3) = (1 : Fin 4) := rfl
  have ha01 : (0 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := rfl
  have ha02 : (0 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha10 : (1 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := rfl
  have ha11 : (1 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := rfl
  have ha12 : (1 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha20 : (2 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := rfl
  have ha21 : (2 : Fin 4).succAbove (1 : Fin 3) = (1 : Fin 4) := rfl
  have ha22 : (2 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha30 : (3 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := rfl
  have ha31 : (3 : Fin 4).succAbove (1 : Fin 3) = (1 : Fin 4) := rfl
  have ha32 : (3 : Fin 4).succAbove (2 : Fin 3) = (2 : Fin 4) := rfl
  simp only [hs0, hs1, hs2, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num
  ring

private lemma arrowhead4_charpoly (a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 lam : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - arrowhead4 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3).det =
      (lam + a0) * (lam + r1) * (lam + r2) * (lam + r3) -
        b1 * c1 * (lam + r2) * (lam + r3) -
        b2 * c2 * (lam + r1) * (lam + r3) -
        b3 * c3 * (lam + r1) * (lam + r2) := by
  rw [det_fin_four]
  simp only [arrowhead4, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.ext_iff,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma arrowhead4_det_eq_charC0 (a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 : ℝ) :
    (arrowhead4 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3).det =
      charC0 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 := by
  rw [det_fin_four]
  unfold arrowhead4 charC0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem solution_arrowhead_jacobian_hopf_and_shunting_stabilization :
    StatementArrowheadJacobianHopfAndShuntingStabilization := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 lam
    dsimp only
    have htr : (arrowhead4 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3).trace = -(a0 + r1 + r2 + r3) := by
      simp only [arrowhead4, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcp := arrowhead4_charpoly a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 lam
    refine ⟨htr, hcp, ?_, arrowhead4_det_eq_charC0 a0 b1 b2 b3 c1 c2 c3 r1 r2 r3⟩
    rw [hcp]
    unfold charC3 charC2 charC1 charC0
    ring
  · intro a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 C g hr1 hr2 hr3 hC hg
    dsimp only
    have hdet : (arrowhead4 (a0 + g / C) b1 b2 b3 c1 c2 c3 r1 r2 r3).det =
        (r1 * r2 * r3 / C) * (C * (a0 - b1 * c1 / r1 - b2 * c2 / r2 - b3 * c3 / r3) + g) := by
      rw [arrowhead4_det_eq_charC0]
      unfold charC0
      field_simp [ne_of_gt hr1, ne_of_gt hr2, ne_of_gt hr3, ne_of_gt hC]
      ring
    refine ⟨hdet, ?_⟩
    intro hIslope
    rw [hdet]
    exact mul_pos (by positivity) (by linarith)
  · intro c3 c2 c1 c0 hc3 hc1 hH3
    dsimp only
    refine ⟨div_pos hc1 hc3, fun lam => ?_⟩
    unfold hurwitzH3 at hH3
    have hc0 : c0 = (c1 / c3) * (c2 - c1 / c3) := by
      field_simp [ne_of_gt hc3]
      linarith
    rw [hc0]
    field_simp [ne_of_gt hc3]
    ring
  · intro u om p q hp hq hom
    dsimp only
    have hH3_eq : hurwitzH3 (2 * u + p + q) (u ^ 2 + om ^ 2 + 2 * u * (p + q) + p * q)
        ((u ^ 2 + om ^ 2) * (p + q) + 2 * u * p * q) ((u ^ 2 + om ^ 2) * p * q) =
        2 * u * (p + q) * ((p + u) ^ 2 + om ^ 2) * ((q + u) ^ 2 + om ^ 2) := by
      unfold hurwitzH3; ring
    have hpos_fac : 0 < 2 * (p + q) * ((p + u) ^ 2 + om ^ 2) * ((q + u) ^ 2 + om ^ 2) := by
      have hom2 : 0 < om ^ 2 := sq_pos_of_ne_zero hom
      have h1 : 0 < p + q := by linarith
      have h2 : 0 < (p + u) ^ 2 + om ^ 2 := by nlinarith [sq_nonneg (p + u)]
      have h3 : 0 < (q + u) ^ 2 + om ^ 2 := by nlinarith [sq_nonneg (q + u)]
      positivity
    have hrew : 2 * u * (p + q) * ((p + u) ^ 2 + om ^ 2) * ((q + u) ^ 2 + om ^ 2) =
        u * (2 * (p + q) * ((p + u) ^ 2 + om ^ 2) * ((q + u) ^ 2 + om ^ 2)) := by ring
    refine ⟨fun lam => by ring, hH3_eq, ?_, ?_, ?_⟩
    · rw [hH3_eq, hrew]; exact mul_pos_iff_of_pos_right hpos_fac
    · rw [hH3_eq, hrew]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_right (ne_of_gt hpos_fac), fun h => by rw [h, zero_mul]⟩
    · rw [hH3_eq, hrew]
      exact ⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos h hpos_fac⟩
  · intro p I Veq m h n Vsyn g heq
    constructor
    · intro hshunt; rw [hshunt, sub_self, mul_zero, add_zero]; exact heq
    · intro hhyp hg; rw [heq, zero_add]; exact mul_neg_of_pos_of_neg hg (by linarith)
  · intro a0 b1 b2 b3 c1 c2 c3 r1 r2 r3 C hr1 hr2 hr3 hC
    set s1 := r1 + r2 + r3
    set s2 := r1 * r2 + r1 * r3 + r2 * r3
    set s3 := r1 * r2 * r3
    set d2 := b1 * c1 + b2 * c2 + b3 * c3
    set d1 := b1 * c1 * (r2 + r3) + b2 * c2 * (r1 + r3) + b3 * c3 * (r1 + r2)
    set d0 := b1 * c1 * r2 * r3 + b2 * c2 * r1 * r3 + b3 * c3 * r1 * r2
    have hs1 : 0 < s1 := by positivity
    have hs2 : 0 < s2 := by positivity
    have hs3 : 0 < s3 := by positivity
    set L3 := (r1 + r2) * (r1 + r3) * (r2 + r3)
    have hL3 : 0 < L3 := by positivity
    set K2 := s2 - d2
    set K1 := s3 - d1
    set K0 := -d0
    set Q2 := s1 * K1 + s2 * K2 + s1 ^ 2 * s2 - s2 ^ 2 - K0 - 2 * s1 * s3
    set Q1 := K2 * K1 + s1 ^ 2 * K1 + s1 * s2 * K2 - 2 * s2 * K1 - 2 * s1 * K0 - s1 ^ 2 * s3
    set Q0 := s1 * K2 * K1 - K1 ^ 2 - s1 ^ 2 * K0
    have hH3_cubic : ∀ a : ℝ,
        hurwitzH3 (charC3 a r1 r2 r3) (charC2 a b1 b2 b3 c1 c2 c3 r1 r2 r3)
          (charC1 a b1 b2 b3 c1 c2 c3 r1 r2 r3) (charC0 a b1 b2 b3 c1 c2 c3 r1 r2 r3) =
        L3 * a ^ 3 + Q2 * a ^ 2 + Q1 * a + Q0 := fun a => by
      unfold hurwitzH3 charC3 charC2 charC1 charC0
      dsimp only [L3, Q2, Q1, Q0, K2, K1, K0, s1, s2, s3, d2, d1, d0]
      ring
    set A := max (max (max 1 ((|d2| + 1) / s1)) (max ((|d1| + 1) / s2) ((|d0| + 1) / s3)))
      ((|Q2| + |Q1| + |Q0| + 1) / L3)
    have hA_ge1 : 1 ≤ A :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    set gCrit := max 1 (C * (A - a0))
    refine ⟨gCrit, lt_of_lt_of_le one_pos (le_max_left _ _), fun g hg => ?_⟩
    dsimp only
    set a := a0 + g / C
    have ha_ge_A : A ≤ a := by
      have h1 : C * (A - a0) ≤ g := le_trans (le_max_right _ _) hg
      have h2 : A - a0 ≤ g / C := (le_div_iff₀ hC).mpr (by linarith)
      linarith
    have ha_ge1 : 1 ≤ a := le_trans hA_ge1 ha_ge_A
    have ha_pos : 0 < a := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold charC3; linarith
    · unfold charC2
      have hA_d2 : (|d2| + 1) / s1 ≤ a :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ha_ge_A))
      have hmul : |d2| + 1 ≤ a * s1 := by
        have := (div_le_iff₀ hs1).mp hA_d2; linarith
      have hd2_le : d2 ≤ |d2| := le_abs_self d2
      change 0 < a * s1 + s2 - d2
      linarith
    · unfold charC1
      have hA_d1 : (|d1| + 1) / s2 ≤ a :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_ge_A))
      have hmul : |d1| + 1 ≤ a * s2 := by
        have := (div_le_iff₀ hs2).mp hA_d1; linarith
      have hd1_le : d1 ≤ |d1| := le_abs_self d1
      change 0 < a * s2 + s3 - d1
      linarith
    · unfold charC0
      have hA_d0 : (|d0| + 1) / s3 ≤ a :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_ge_A))
      have hmul : |d0| + 1 ≤ a * s3 := by
        have := (div_le_iff₀ hs3).mp hA_d0; linarith
      have hd0_le : d0 ≤ |d0| := le_abs_self d0
      have hrew : a * r1 * r2 * r3 - (b1 * c1 * r2 * r3 + b2 * c2 * r1 * r3 + b3 * c3 * r1 * r2) =
          a * s3 - d0 := by dsimp only [s3, d0]; ring
      rw [hrew]
      linarith
    · rw [hH3_cubic a]
      have hA_Q : (|Q2| + |Q1| + |Q0| + 1) / L3 ≤ a := le_trans (le_max_right _ _) ha_ge_A
      have hmul : |Q2| + |Q1| + |Q0| + 1 ≤ L3 * a := by
        have := (div_le_iff₀ hL3).mp hA_Q; linarith
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have ha_le_a2 : a ≤ a ^ 2 := by
        calc a = a * 1 := (mul_one a).symm
          _ ≤ a * a := mul_le_mul_of_nonneg_left ha_ge1 (le_of_lt ha_pos)
          _ = a ^ 2 := (sq a).symm
      have h1_le_a2 : 1 ≤ a ^ 2 := le_trans ha_ge1 ha_le_a2
      have hq2 : -(|Q2| * a ^ 2) ≤ Q2 * a ^ 2 := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le Q2) (le_of_lt ha2)
      have hq1 : -(|Q1| * a ^ 2) ≤ Q1 * a := by
        have hstep1 : -(|Q1| * a) ≤ Q1 * a := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_abs_le Q1) (le_of_lt ha_pos)
        have hstep2 : |Q1| * a ≤ |Q1| * a ^ 2 := mul_le_mul_of_nonneg_left ha_le_a2 (abs_nonneg Q1)
        linarith
      have hq0 : -(|Q0| * a ^ 2) ≤ Q0 := by
        have hstep1 : -|Q0| ≤ Q0 := neg_abs_le Q0
        have hstep2 : |Q0| ≤ |Q0| * a ^ 2 := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left h1_le_a2 (abs_nonneg Q0)
        linarith
      have hlead : (|Q2| + |Q1| + |Q0| + 1) * a ^ 2 ≤ L3 * a ^ 3 := by
        calc (|Q2| + |Q1| + |Q0| + 1) * a ^ 2
            ≤ (L3 * a) * a ^ 2 := mul_le_mul_of_nonneg_right hmul (le_of_lt ha2)
          _ = L3 * a ^ 3 := by ring
      have hsum_low : -(|Q2| + |Q1| + |Q0|) * a ^ 2 ≤ Q2 * a ^ 2 + Q1 * a + Q0 := by linarith
      have hdist : (|Q2| + |Q1| + |Q0| + 1) * a ^ 2 = (|Q2| + |Q1| + |Q0|) * a ^ 2 + a ^ 2 := by ring
      linarith

/-! ## Theorem 4: Slow Passage Through a Hopf Bifurcation & Desynchronization -/

private lemma hopfLogAmp_at_tH {mu0 kappa g tau_i : ℝ}
    (hmu : 0 < mu0) (hkap : 0 < kappa) (hgt : mu0 < kappa * g) (htau : 0 < tau_i) :
    hopfLogAmp mu0 kappa g tau_i (hopfCrossTime mu0 kappa g tau_i) =
      -hopfTrapDepth mu0 kappa g tau_i := by
  have hg : 0 < g := pos_of_mul_pos_right (lt_trans hmu hgt) (le_of_lt hkap)
  have hrho_pos : 0 < kappa * g / mu0 := div_pos (lt_trans hmu hgt) hmu
  unfold hopfLogAmp hopfCrossTime hopfTrapDepth
  have h1 : -(tau_i * Real.log (kappa * g / mu0)) / tau_i = -Real.log (kappa * g / mu0) := by
    field_simp [ne_of_gt htau]
  rw [h1, Real.exp_neg, Real.exp_log hrho_pos, inv_div]
  field_simp [ne_of_gt hmu, ne_of_gt hkap, ne_of_gt hg]
  ring

private lemma hopfLogAmp_sub_min {mu0 kappa g tau_i t : ℝ}
    (hmu : 0 < mu0) (hkap : 0 < kappa) (hgt : mu0 < kappa * g) (htau : 0 < tau_i) :
    let tH := hopfCrossTime mu0 kappa g tau_i
    let y := (t - tH) / tau_i
    hopfLogAmp mu0 kappa g tau_i t - hopfLogAmp mu0 kappa g tau_i tH =
      mu0 * tau_i * (y + Real.exp (-y) - 1) := by
  dsimp only
  have hg : 0 < g := pos_of_mul_pos_right (lt_trans hmu hgt) (le_of_lt hkap)
  have hrho_pos : 0 < kappa * g / mu0 := div_pos (lt_trans hmu hgt) hmu
  rw [hopfLogAmp_at_tH hmu hkap hgt htau]
  unfold hopfLogAmp hopfCrossTime hopfTrapDepth
  have hexp_y : Real.exp (-((t - tau_i * Real.log (kappa * g / mu0)) / tau_i)) =
      (kappa * g / mu0) * Real.exp (-t / tau_i) := by
    have h1 : -((t - tau_i * Real.log (kappa * g / mu0)) / tau_i) =
        Real.log (kappa * g / mu0) + (-t / tau_i) := by
      field_simp [ne_of_gt htau]; ring
    rw [h1, Real.exp_add, Real.exp_log hrho_pos]
  rw [hexp_y]
  field_simp [ne_of_gt hmu, ne_of_gt htau, ne_of_gt hkap, ne_of_gt hg]
  ring

private lemma hopfLogAmp_strictMonoOn_Ici {mu0 kappa g tau_i : ℝ}
    (hmu : 0 < mu0) (hkap : 0 < kappa) (hgt : mu0 < kappa * g) (htau : 0 < tau_i) :
    StrictMonoOn (hopfLogAmp mu0 kappa g tau_i) (Set.Ici (hopfCrossTime mu0 kappa g tau_i)) := by
  intro t1 ht1 t2 ht2 hlt
  have h1 := hopfLogAmp_sub_min (t := t1) hmu hkap hgt htau
  have h2 := hopfLogAmp_sub_min (t := t2) hmu hkap hgt htau
  dsimp only at h1 h2
  set y1 := (t1 - hopfCrossTime mu0 kappa g tau_i) / tau_i
  set y2 := (t2 - hopfCrossTime mu0 kappa g tau_i) / tau_i
  have hy1 : 0 ≤ y1 := div_nonneg (by linarith [Set.mem_Ici.mp ht1]) (le_of_lt htau)
  have hy_lt : y1 < y2 := div_lt_div_of_pos_right (by linarith) htau
  have hstep : 0 < (y2 - y1) + Real.exp (-y2) - Real.exp (-y1) := by
    have hdiff_ne : -(y2 - y1) ≠ 0 := by linarith
    have hexp_gt : 1 - (y2 - y1) < Real.exp (-(y2 - y1)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp hdiff_ne
    have h1_sub : 1 - Real.exp (-(y2 - y1)) < y2 - y1 := by linarith
    have he1_le1 : Real.exp (-y1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpos_rhs : 0 < 1 - Real.exp (-(y2 - y1)) := by
      have : Real.exp (-(y2 - y1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hmul : Real.exp (-y1) * (1 - Real.exp (-(y2 - y1))) < y2 - y1 := by nlinarith
    have hexp_eq : Real.exp (-y1) * (1 - Real.exp (-(y2 - y1))) = Real.exp (-y1) - Real.exp (-y2) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    linarith
  have hpos_mt : 0 < mu0 * tau_i := mul_pos hmu htau
  nlinarith

private lemma hopfLogAmp_hasDerivAt (mu0 kappa g tau_i t : ℝ) (htau : 0 < tau_i) :
    HasDerivAt (hopfLogAmp mu0 kappa g tau_i) (mu0 - kappa * g * Real.exp (-t / tau_i)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -s / tau_i) (-1 / tau_i) t :=
    ((hasDerivAt_id t).neg).div_const tau_i
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / tau_i))
      (Real.exp (-t / tau_i) * (-1 / tau_i)) t := by
    have h := (Real.hasDerivAt_exp _).comp t hlin
    have hfun : (Real.exp ∘ fun s : ℝ => -s / tau_i) = (fun s : ℝ => Real.exp (-s / tau_i)) := rfl
    rwa [hfun] at h
  have hsub1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s / tau_i))
      (0 - Real.exp (-t / tau_i) * (-1 / tau_i)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub hexp
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun s : ℝ => Real.exp (-s / tau_i)) =
        (fun s : ℝ => 1 - Real.exp (-s / tau_i)) := rfl
    rwa [hfun] at h
  have hsub : HasDerivAt (hopfLogAmp mu0 kappa g tau_i)
      (mu0 * 1 - kappa * g * tau_i * (0 - Real.exp (-t / tau_i) * (-1 / tau_i))) t :=
    ((hasDerivAt_id t).const_mul mu0).sub (hsub1.const_mul (kappa * g * tau_i))
  have hval : mu0 * 1 - kappa * g * tau_i * (0 - Real.exp (-t / tau_i) * (-1 / tau_i)) =
      mu0 - kappa * g * Real.exp (-t / tau_i) := by
    field_simp [ne_of_gt htau]
    ring
  rwa [hval] at hsub

private lemma trap_fn_strictMono {r1 r2 : ℝ} (hr1 : 1 < r1) (hlt : r1 < r2) :
    r1 - 1 - Real.log r1 < r2 - 1 - Real.log r2 := by
  have hr2 : 0 < r2 := by linarith
  have hratio_gt1 : 1 < r2 / r1 := (one_lt_div (by linarith)).mpr hlt
  have hlog_ne : Real.log (r2 / r1) ≠ 0 := ne_of_gt (Real.log_pos hratio_gt1)
  have hlog_lt : Real.log (r2 / r1) < r2 / r1 - 1 := by
    have := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (div_pos hr2 (by linarith))] at this
    linarith
  have hdiv_lt : r2 / r1 - 1 < r2 - r1 := by
    have h1 : r2 / r1 - 1 = (r2 - r1) / r1 := by field_simp [ne_of_gt (by linarith : 0 < r1)]
    rw [h1, div_lt_iff₀ (by linarith)]
    nlinarith
  rw [Real.log_div (ne_of_gt hr2) (ne_of_gt (by linarith : 0 < r1))] at hlog_lt
  linarith

theorem solution_slow_passage_hopf_delay_and_desynchronization :
    StatementSlowPassageHopfDelayAndDesynchronization := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mu0 kappa g tau_i r0 t htau
    have h1 := hopfLogAmp_hasDerivAt mu0 kappa g tau_i t htau
    have h2 : HasDerivAt (fun s : ℝ => r0 * Real.exp (hopfLogAmp mu0 kappa g tau_i s))
        (r0 * (Real.exp (hopfLogAmp mu0 kappa g tau_i t) *
          (mu0 - kappa * g * Real.exp (-t / tau_i)))) t :=
      ((Real.hasDerivAt_exp _).comp t h1).const_mul r0
    have hval : r0 * (Real.exp (hopfLogAmp mu0 kappa g tau_i t) *
        (mu0 - kappa * g * Real.exp (-t / tau_i))) =
        (mu0 - kappa * g * Real.exp (-t / tau_i)) *
          (r0 * Real.exp (hopfLogAmp mu0 kappa g tau_i t)) := by ring
    rwa [hval] at h2
  · intro mu0 kappa g tau_i hmu hkap hgt htau
    dsimp only
    have hrho_gt1 : 1 < kappa * g / mu0 := (one_lt_div hmu).mpr hgt
    have hlog_pos : 0 < Real.log (kappa * g / mu0) := Real.log_pos hrho_gt1
    have htH_pos : 0 < hopfCrossTime mu0 kappa g tau_i := mul_pos htau hlog_pos
    have hmin_eq := hopfLogAmp_at_tH hmu hkap hgt htau
    have hdepth_pos : 0 < hopfTrapDepth mu0 kappa g tau_i := by
      unfold hopfTrapDepth
      have hlog_lt : Real.log (kappa * g / mu0) < kappa * g / mu0 - 1 := by
        have := Real.add_one_lt_exp (ne_of_gt hlog_pos)
        rw [Real.exp_log (by linarith)] at this
        linarith
      exact mul_pos (mul_pos hmu htau) (by linarith)
    refine ⟨htH_pos, hmin_eq, hdepth_pos, fun t hne => ?_⟩
    have hsub := hopfLogAmp_sub_min (t := t) hmu hkap hgt htau
    dsimp only at hsub
    set y := (t - hopfCrossTime mu0 kappa g tau_i) / tau_i
    have hy_ne : -y ≠ 0 := by
      intro h0
      have : y = 0 := by linarith
      have : t - hopfCrossTime mu0 kappa g tau_i = 0 :=
        (div_eq_zero_iff.mp this).resolve_right (ne_of_gt htau)
      exact hne (by linarith)
    have hexp_gt : 0 < y + Real.exp (-y) - 1 := by linarith [Real.add_one_lt_exp hy_ne]
    have hpos_mt : 0 < mu0 * tau_i := mul_pos hmu htau
    nlinarith
  · intro mu0 kappa g1 g2 tau1 tau2 hmu hkap hgt1 hltg htau1 hlttau
    have hr1 : 1 < kappa * g1 / mu0 := (one_lt_div hmu).mpr hgt1
    have hr_lt : kappa * g1 / mu0 < kappa * g2 / mu0 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hltg hkap) hmu
    constructor
    · unfold hopfTrapDepth
      exact mul_lt_mul_of_pos_left (trap_fn_strictMono hr1 hr_lt) (mul_pos hmu htau1)
    · unfold hopfTrapDepth
      have hlog1_lt : Real.log (kappa * g1 / mu0) < kappa * g1 / mu0 - 1 := by
        have := Real.add_one_lt_exp (ne_of_gt (Real.log_pos hr1))
        rw [Real.exp_log (by linarith)] at this
        linarith
      have hfac : 0 < kappa * g1 / mu0 - 1 - Real.log (kappa * g1 / mu0) := by linarith
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlttau hmu) hfac
  · intro mu0 kappa g tau_i hmu hkap hgt htau
    dsimp only
    set rho := kappa * g / mu0
    set tH := hopfCrossTime mu0 kappa g tau_i
    have hrho_gt1 : 1 < rho := (one_lt_div hmu).mpr hgt
    have hlog_pos : 0 < Real.log rho := Real.log_pos hrho_gt1
    have hlog_lt : Real.log rho < rho - 1 := by
      have := Real.add_one_lt_exp (ne_of_gt hlog_pos)
      rw [Real.exp_log (by linarith)] at this
      linarith
    set a := tau_i * (rho - 1)
    set b := tau_i * rho
    have htH_lt_a : tH < a := mul_lt_mul_of_pos_left hlog_lt htau
    have ha_lt_b : a < b := mul_lt_mul_of_pos_left (by linarith) htau
    have hPhi_a : hopfLogAmp mu0 kappa g tau_i a < 0 := by
      unfold hopfLogAmp
      have hdiv : -a / tau_i = -(rho - 1) := by dsimp only [a]; field_simp [ne_of_gt htau]
      rw [hdiv]
      have hkg : kappa * g = mu0 * rho := by dsimp only [rho]; field_simp [ne_of_gt hmu]
      rw [hkg]
      have hrew : mu0 * a - mu0 * rho * tau_i * (1 - Real.exp (-(rho - 1))) =
          mu0 * tau_i * (rho * Real.exp (-(rho - 1)) - 1) := by dsimp only [a]; ring
      rw [hrew]
      have hexp_lt : rho * Real.exp (-(rho - 1)) < 1 := by
        have h1 := Real.add_one_lt_exp (ne_of_gt (by linarith : 0 < rho - 1))
        have h2 : rho < Real.exp (rho - 1) := by linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        exact h2
      exact mul_neg_of_pos_of_neg (mul_pos hmu htau) (by linarith)
    have hPhi_b : 0 < hopfLogAmp mu0 kappa g tau_i b := by
      unfold hopfLogAmp
      have hdiv : -b / tau_i = -rho := by dsimp only [b]; field_simp [ne_of_gt htau]
      rw [hdiv]
      have hkg : kappa * g = mu0 * rho := by dsimp only [rho]; field_simp [ne_of_gt hmu]
      rw [hkg]
      have hrew : mu0 * b - mu0 * rho * tau_i * (1 - Real.exp (-rho)) =
          mu0 * tau_i * rho * Real.exp (-rho) := by dsimp only [b]; ring
      rw [hrew]
      have : 0 < rho := by linarith
      positivity
    have hcont : ContinuousOn (hopfLogAmp mu0 kappa g tau_i) (Set.Icc a b) := by
      unfold hopfLogAmp
      exact ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_const.sub
          (Real.continuous_exp.comp (continuous_id.neg.div_const tau_i))))).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (hopfLogAmp mu0 kappa g tau_i a) (hopfLogAmp mu0 kappa g tau_i b) :=
      ⟨hPhi_a, hPhi_b⟩
    obtain ⟨tBuf, htBuf_mem, htBuf_zero⟩ := intermediate_value_Ioo (le_of_lt ha_lt_b) hcont h0_mem
    have htBuf_lo : tau_i * (rho - 1) < tBuf := htBuf_mem.1
    have htBuf_hi : tBuf < tau_i * rho := htBuf_mem.2
    have hstrict := hopfLogAmp_strictMonoOn_Ici hmu hkap hgt htau
    refine ⟨tBuf, ⟨lt_trans htH_lt_a htBuf_lo, htBuf_zero, htBuf_lo, htBuf_hi, ?_, ?_, ?_⟩, ?_⟩
    · change tau_i * (rho - 1 - Real.log rho) < tBuf - tau_i * Real.log rho; linarith
    · change tBuf - tau_i * Real.log rho < tau_i * (rho - Real.log rho); linarith
    · have hg_pos : 0 < g := pos_of_mul_pos_right (lt_trans hmu hgt) (le_of_lt hkap)
      have hneg : -tBuf / tau_i < -(rho - 1) := by
        rw [div_lt_iff₀ htau]; linarith
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hneg) hg_pos
    · intro t' ht'
      rcases lt_trichotomy t' tBuf with hlt | rfl | hgt'
      · have := hstrict (le_of_lt ht'.1) (le_of_lt (lt_trans htH_lt_a htBuf_lo)) hlt
        linarith [ht'.2.1, htBuf_zero]
      · rfl
      · have := hstrict (le_of_lt (lt_trans htH_lt_a htBuf_lo)) (le_of_lt ht'.1) hgt'
        linarith [ht'.2.1, htBuf_zero]
  · intro mu0 kappa g1 g2 tau1 tau2 tB1 tB2 hmu hkap hgt1 hltg htau1 hlttau htB1 hPhi1
    have hgt2 : mu0 < kappa * g2 := by nlinarith
    have hr1 : 1 < kappa * g1 / mu0 := (one_lt_div hmu).mpr hgt1
    have hr_lt : kappa * g1 / mu0 < kappa * g2 / mu0 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hltg hkap) hmu
    constructor
    · intro htB2 hPhi2
      set w1 := (tB1 - hopfCrossTime mu0 kappa g1 tau1) / tau1
      set w2 := (tB2 - hopfCrossTime mu0 kappa g2 tau1) / tau1
      have hw1_pos : 0 < w1 := div_pos (by linarith) htau1
      have hw2_pos : 0 < w2 := div_pos (by linarith) htau1
      have hrel1 : w1 + Real.exp (-w1) - 1 = kappa * g1 / mu0 - 1 - Real.log (kappa * g1 / mu0) := by
        have hsub := hopfLogAmp_sub_min (t := tB1) hmu hkap hgt1 htau1
        dsimp only at hsub
        rw [hPhi1, hopfLogAmp_at_tH hmu hkap hgt1 htau1] at hsub
        unfold hopfTrapDepth at hsub
        have hmt : mu0 * tau1 ≠ 0 := ne_of_gt (mul_pos hmu htau1)
        exact mul_left_cancel₀ hmt (by linarith)
      have hrel2 : w2 + Real.exp (-w2) - 1 = kappa * g2 / mu0 - 1 - Real.log (kappa * g2 / mu0) := by
        have hsub := hopfLogAmp_sub_min (t := tB2) hmu hkap hgt2 htau1
        dsimp only at hsub
        rw [hPhi2, hopfLogAmp_at_tH hmu hkap hgt2 htau1] at hsub
        unfold hopfTrapDepth at hsub
        have hmt : mu0 * tau1 ≠ 0 := ne_of_gt (mul_pos hmu htau1)
        exact mul_left_cancel₀ hmt (by linarith)
      have hlt_val : w1 + Real.exp (-w1) - 1 < w2 + Real.exp (-w2) - 1 := by
        rw [hrel1, hrel2]; exact trap_fn_strictMono hr1 hr_lt
      have hw_lt : w1 < w2 := by
        by_contra hge
        push Not at hge
        have hmono : w2 + Real.exp (-w2) - 1 ≤ w1 + Real.exp (-w1) - 1 := by
          by_cases heq : w2 = w1
          · rw [heq]
          · have hlt' : w2 < w1 := lt_of_le_of_ne hge heq
            have hdiff_ne : -(w1 - w2) ≠ 0 := by linarith
            have h1_sub : 1 - Real.exp (-(w1 - w2)) < w1 - w2 := by
              have := Real.add_one_lt_exp hdiff_ne; linarith
            have he2_le1 : Real.exp (-w2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hpos_r : 0 < 1 - Real.exp (-(w1 - w2)) := by
              linarith [Real.exp_lt_one_iff.mpr (show -(w1 - w2) < 0 by linarith)]
            have hmul : Real.exp (-w2) * (1 - Real.exp (-(w1 - w2))) < w1 - w2 := by nlinarith
            have hexp_eq : Real.exp (-w2) * (1 - Real.exp (-(w1 - w2))) =
                Real.exp (-w2) - Real.exp (-w1) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
            linarith
        linarith
      have hdelay_lt : tB1 - hopfCrossTime mu0 kappa g1 tau1 <
          tB2 - hopfCrossTime mu0 kappa g2 tau1 := by
        have := mul_lt_mul_of_pos_right hw_lt htau1
        dsimp only [w1, w2] at this
        rwa [div_mul_cancel₀ _ (ne_of_gt htau1), div_mul_cancel₀ _ (ne_of_gt htau1)] at this
      have htH_lt : hopfCrossTime mu0 kappa g1 tau1 < hopfCrossTime mu0 kappa g2 tau1 := by
        unfold hopfCrossTime
        exact mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) hr_lt) htau1
      exact ⟨by linarith, hdelay_lt⟩
    · intro htB2 hPhi2
      have htau2 : 0 < tau2 := lt_trans htau1 hlttau
      set tScaled := (tau2 / tau1) * tB1
      have htS_gt : hopfCrossTime mu0 kappa g1 tau2 < tScaled := by
        unfold hopfCrossTime
        dsimp only [tScaled]
        have h1 : tau2 * Real.log (kappa * g1 / mu0) =
            (tau2 / tau1) * (tau1 * Real.log (kappa * g1 / mu0)) := by
          field_simp [ne_of_gt htau1]
        rw [h1]
        exact mul_lt_mul_of_pos_left htB1 (div_pos htau2 htau1)
      have hPhi_scaled : hopfLogAmp mu0 kappa g1 tau2 tScaled = 0 := by
        unfold hopfLogAmp at hPhi1 ⊢
        dsimp only [tScaled]
        have hdiv : -((tau2 / tau1) * tB1) / tau2 = -tB1 / tau1 := by
          field_simp [ne_of_gt htau1, ne_of_gt htau2]
        rw [hdiv]
        have hfac : mu0 * (tau2 / tau1 * tB1) - kappa * g1 * tau2 * (1 - Real.exp (-tB1 / tau1)) =
            (tau2 / tau1) * (mu0 * tB1 - kappa * g1 * tau1 * (1 - Real.exp (-tB1 / tau1))) := by
          field_simp [ne_of_gt htau1]
        rw [hfac, hPhi1, mul_zero]
      have hstrict := hopfLogAmp_strictMonoOn_Ici hmu hkap hgt1 htau2
      have htB2_eq : tB2 = tScaled := by
        rcases lt_trichotomy tB2 tScaled with hlt | heq | hgt'
        · have := hstrict (le_of_lt htB2) (le_of_lt htS_gt) hlt; linarith
        · exact heq
        · have := hstrict (le_of_lt htS_gt) (le_of_lt htB2) hgt'; linarith
      have htB1_pos : 0 < tB1 := by
        have htH1_pos : 0 < hopfCrossTime mu0 kappa g1 tau1 :=
          mul_pos htau1 (Real.log_pos hr1)
        linarith
      have hratio_gt1 : 1 < tau2 / tau1 := (one_lt_div htau1).mpr hlttau
      have hdelay_pos : 0 < tB1 - hopfCrossTime mu0 kappa g1 tau1 := by linarith
      rw [htB2_eq]
      refine ⟨?_, ?_⟩
      · dsimp only [tScaled]; nlinarith
      · dsimp only [tScaled]
        have hdelay_eq : tau2 / tau1 * tB1 - hopfCrossTime mu0 kappa g1 tau2 =
            (tau2 / tau1) * (tB1 - hopfCrossTime mu0 kappa g1 tau1) := by
          unfold hopfCrossTime; field_simp [ne_of_gt htau1]
        rw [hdelay_eq]
        nlinarith
  · intro mu0 kappa g tau_i delta t1 t2 hmu hkap hgt htau hdelta ht2 ht21 hdiff
    have hg : 0 < g := pos_of_mul_pos_right (lt_trans hmu hgt) (le_of_lt hkap)
    refine ⟨?_, ?_⟩
    · unfold hopfLogAmp at hdiff
      have hlt_exp : Real.exp (-t1 / tau_i) < Real.exp (-t2 / tau_i) :=
        Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) htau)
      have hkg_pos : 0 < kappa * g := lt_trans hmu hgt
      have hextra_pos : 0 < kappa * g * tau_i * (Real.exp (-t2 / tau_i) - Real.exp (-t1 / tau_i)) :=
        mul_pos (mul_pos hkg_pos htau) (by linarith)
      have hrew : mu0 * t1 - kappa * g * tau_i * (1 - Real.exp (-t1 / tau_i)) -
          (mu0 * t2 - kappa * g * tau_i * (1 - Real.exp (-t2 / tau_i))) =
          mu0 * (t1 - t2) - kappa * g * tau_i * (Real.exp (-t2 / tau_i) - Real.exp (-t1 / tau_i)) := by
        ring
      rw [hrew] at hdiff
      rw [div_lt_iff₀ hmu]
      linarith
    · intro eps heps0 heps1 ht1_le
      have hcont : ContinuousOn (hopfLogAmp mu0 kappa g tau_i) (Set.Icc t2 t1) := by
        unfold hopfLogAmp
        exact ((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_const.sub
            (Real.continuous_exp.comp (continuous_id.neg.div_const tau_i))))).continuousOn
      obtain ⟨xi, hxi, hslope⟩ := exists_hasDerivAt_eq_slope (hopfLogAmp mu0 kappa g tau_i)
        (fun s => mu0 - kappa * g * Real.exp (-s / tau_i)) ht21 hcont
        (fun s _ => hopfLogAmp_hasDerivAt mu0 kappa g tau_i s htau)
      have hxi_le : xi ≤ hopfCrossTime mu0 kappa g tau_i + tau_i * Real.log (1 / (1 - eps)) :=
        le_trans (le_of_lt hxi.2) ht1_le
      have hexp_ge : (mu0 / (kappa * g)) * (1 - eps) ≤ Real.exp (-xi / tau_i) := by
        have h1 : -(hopfCrossTime mu0 kappa g tau_i + tau_i * Real.log (1 / (1 - eps))) / tau_i ≤
            -xi / tau_i := div_le_div_of_nonneg_right (by linarith) (le_of_lt htau)
        have h2 := Real.exp_le_exp.mpr h1
        have hsim : -(hopfCrossTime mu0 kappa g tau_i + tau_i * Real.log (1 / (1 - eps))) / tau_i =
            -Real.log (kappa * g / mu0) + -Real.log (1 / (1 - eps)) := by
          unfold hopfCrossTime; field_simp [ne_of_gt htau]; ring
        rw [hsim, Real.exp_add, Real.exp_neg, Real.exp_neg,
            Real.exp_log (div_pos (lt_trans hmu hgt) hmu),
            Real.exp_log (div_pos one_pos (by linarith)), inv_div, inv_div, div_one] at h2
        exact h2
      have hkg_pos : 0 < kappa * g := lt_trans hmu hgt
      have hderiv_le : mu0 - kappa * g * Real.exp (-xi / tau_i) ≤ eps * mu0 := by
        have hmul := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hkg_pos)
        have hcancel : kappa * g * (mu0 / (kappa * g) * (1 - eps)) = mu0 * (1 - eps) := by
          field_simp [ne_of_gt hkap, ne_of_gt hg]
        linarith
      rw [hdiff] at hslope
      have hdt_pos : 0 < t1 - t2 := by linarith
      have hdelta_le : delta ≤ (eps * mu0) * (t1 - t2) := by
        have h1 : delta / (t1 - t2) ≤ eps * mu0 := by linarith
        exact (div_le_iff₀ hdt_pos).mp h1
      rw [div_le_iff₀ (mul_pos heps0 hmu)]
      linarith

/-! ## Theorem 5: Wang-Buzsáki `phi = 5` Published Erratum Audit & E/I Network Laws -/

theorem solution_wang_buzsaki_temperature_erratum_and_network_audit :
    StatementWangBuzsakiTemperatureErratumAndNetworkAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V
    have ham : 0 < wbAlphaM V := phiExpm1_pos _
    have hbm : 0 < wbBetaM V := by unfold wbBetaM; positivity
    have hah : 0 < wbAlphaH V := by unfold wbAlphaH; positivity
    have hbh : 0 < wbBetaH V := by unfold wbBetaH; positivity
    have han : 0 < wbAlphaN V := by unfold wbAlphaN; exact mul_pos (by norm_num) (phiExpm1_pos _)
    have hbn : 0 < wbBetaN V := by unfold wbBetaN; positivity
    have hm := gateInf_mem_Ioo ham hbm
    have hh := gateInf_mem_Ioo hah hbh
    have hn := gateInf_mem_Ioo han hbn
    refine ⟨ham, hbm, hah, hbh, han, hbn, hm.1, hm.2, hh.1, hh.2, hn.1, hn.2, ?_, ?_⟩
    · unfold wbTauH
      have hsum : wbAlphaH V + wbBetaH V ≠ 0 := ne_of_gt (add_pos hah hbh)
      field_simp [hsum]
    · unfold wbTauN
      have hsum : wbAlphaN V + wbBetaN V ≠ 0 := ne_of_gt (add_pos han hbn)
      field_simp [hsum]
  · exact ⟨by unfold wbAlphaM phiExpm1; norm_num, by unfold wbAlphaN phiExpm1; norm_num⟩
  · intro phi a0 bh bn ch cn rh rn lam
    dsimp only
    have htr : (wbJacobian3 phi a0 bh bn ch cn rh rn).trace = -(a0 + phi * (rh + rn)) := by
      simp only [wbJacobian3, Matrix.trace_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcp : (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - wbJacobian3 phi a0 bh bn ch cn rh rn).det =
        (lam + a0) * (lam + phi * rh) * (lam + phi * rn) -
          phi * bh * ch * (lam + phi * rn) -
          phi * bn * cn * (lam + phi * rh) := by
      rw [Matrix.det_fin_three]
      simp only [wbJacobian3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    have hdet_phi : (wbJacobian3 phi a0 bh bn ch cn rh rn).det =
        phi ^ 2 * (wbJacobian3 1 a0 bh bn ch cn rh rn).det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [wbJacobian3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine ⟨htr, hcp, hdet_phi, ?_, ?_⟩
    · intro hphi
      rw [hdet_phi]
      have hphi2 : phi ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hphi)
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hphi2, fun h => by rw [h, mul_zero]⟩
    · intro hrh hrn
      rw [Matrix.det_fin_three]
      simp only [wbJacobian3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hrh, ne_of_gt hrn]
      ring
  · intro a0 bh bn ch cn rh rn hrh hrn
    have hdiff : (wbJacobian3 1 a0 bh bn ch cn rh rn).trace -
        (wbJacobian3 5 a0 bh bn ch cn rh rn).trace = 4 * (rh + rn) := by
      simp only [wbJacobian3, Matrix.trace_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact ⟨hdiff, by linarith⟩
  · intro N gMax s hN hgMax hs
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hsum_const : ∑ _j : Fin N, (gMax / (N : ℝ)) * (1 : ℝ) = gMax := by
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNne]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg hgMax (le_of_lt hNpos)) (hs j).1
    · calc ∑ j : Fin N, (gMax / (N : ℝ)) * s j
          ≤ ∑ _j : Fin N, (gMax / (N : ℝ)) * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hs j).2 (div_nonneg hgMax (le_of_lt hNpos))
        _ = gMax := hsum_const
    · rintro ⟨heq, hgPos⟩ j
      have hterm_le : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          (gMax / (N : ℝ)) * s k ≤ (gMax / (N : ℝ)) * 1 := fun k _ =>
        mul_le_mul_of_nonneg_left (hs k).2 (div_nonneg hgMax (le_of_lt hNpos))
      have hsum_eq : ∑ k ∈ (Finset.univ : Finset (Fin N)), (gMax / (N : ℝ)) * s k =
          ∑ _k ∈ (Finset.univ : Finset (Fin N)), (gMax / (N : ℝ)) * 1 := by
        rw [heq, hsum_const]
      have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq j (Finset.mem_univ j)
      have hfac_ne : gMax / (N : ℝ) ≠ 0 := ne_of_gt (div_pos hgPos hNpos)
      exact mul_left_cancel₀ hfac_ne (by simpa using hall)
  · intro Ie I1 X hIe
    refine ⟨?_, ?_, ?_⟩
    · unfold hetDrive
      constructor
      · intro hpos
        have h1 : 0 < 1 + (1 / 5 : ℝ) * X := pos_of_mul_pos_left hpos (le_of_lt hIe)
        linarith
      · intro hX
        exact mul_pos (by linarith) hIe
    · unfold hetDrive
      constructor
      · intro hlt
        have h1 : I1 / Ie < 1 + (1 / 5 : ℝ) * X := (div_lt_iff₀ hIe).mpr (by linarith)
        linarith
      · intro hX
        have h1 : I1 / Ie < 1 + (1 / 5 : ℝ) * X := by linarith
        have := (div_lt_iff₀ hIe).mp h1
        linarith
    · intro s V; ring

end BioProblems.HodgkinHuxleyInhibitoryPulse
