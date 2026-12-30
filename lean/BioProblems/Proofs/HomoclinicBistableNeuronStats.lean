import BioProblems.Statements.HomoclinicBistableNeuronStats

/-!
# Proofs for Firing Statistics in the Bistable Regime of Neurons with Homoclinic Spike Generation

Complete machine-checked Lean 4 proofs for Jan-Hendrik Schleimer, Janina Hesse,
Susana Andrea Contreras, and Susanne Schreiber (2021), *Physical Review E* 103(1):012407,
`arXiv:1902.00951` (`q-bio.NC`).
-/

namespace BioProblems.HomoclinicBistableNeuronStats

open MeasureTheory

/-! ### Private Helpers -/

private lemma hasDerivAt_invGaussLaplace (tlc siglc s : ℝ)
    (htlc : 0 < tlc) (hsig : 0 < siglc) (harg : 0 < 1 + 2 * s * siglc ^ 2 * tlc ^ 2) :
    HasDerivAt (invGaussLaplace tlc siglc)
      (-tlc * invGaussLaplace tlc siglc s / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) s := by
  have hden : siglc ^ 2 * tlc ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr harg)
  have hlin : HasDerivAt (fun x : ℝ => 1 + 2 * x * siglc ^ 2 * tlc ^ 2)
      (2 * siglc ^ 2 * tlc ^ 2) s := by
    have h1 : HasDerivAt (fun x : ℝ => x * (2 * siglc ^ 2 * tlc ^ 2))
        (1 * (2 * siglc ^ 2 * tlc ^ 2)) s := (hasDerivAt_id s).mul_const _
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1.const_add 1
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + 2 * x * siglc ^ 2 * tlc ^ 2))
      (2 * siglc ^ 2 * tlc ^ 2 / (2 * Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2))) s :=
    hlin.sqrt (ne_of_gt harg)
  have hexp_arg : HasDerivAt
      (fun x : ℝ => (1 - Real.sqrt (1 + 2 * x * siglc ^ 2 * tlc ^ 2)) / (siglc ^ 2 * tlc))
      (-tlc / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) s := by
    have hsub := (hsqrt.const_sub 1).div_const (siglc ^ 2 * tlc)
    have hval : -(2 * siglc ^ 2 * tlc ^ 2 / (2 * Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2))) /
        (siglc ^ 2 * tlc) = -tlc / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2) := by
      field_simp [hden, hsqrt_ne]
    rwa [hval] at hsub
  have hexp := hexp_arg.exp
  have hval2 : Real.exp ((1 - Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) / (siglc ^ 2 * tlc)) *
      (-tlc / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) =
      -tlc * invGaussLaplace tlc siglc s / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2) := by
    unfold invGaussLaplace; ring
  rw [hval2] at hexp
  exact hexp

private lemma partial_sum_geom_linear (q : ℝ) (hq : 1 - q ≠ 0) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * q ^ k =
      (1 - ((n : ℝ) + 1) * q ^ n + (n : ℝ) * q ^ (n + 1)) / (1 - q) ^ 2 := by
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, pow_zero, zero_add,
      one_mul, zero_mul, sub_self, add_zero, zero_div]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hsq : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 hq
    field_simp [hsq]
    push_cast
    ring

private lemma partial_sum_geom_quad (q : ℝ) (hq : 1 - q ≠ 0) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * q ^ k =
      (1 + q - ((n : ℝ) + 1) ^ 2 * q ^ n + (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) * q ^ (n + 1) -
        (n : ℝ) ^ 2 * q ^ (n + 2)) / (1 - q) ^ 3 := by
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, pow_zero, zero_add,
      one_pow, one_mul, pow_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hcu : (1 - q) ^ 3 ≠ 0 := pow_ne_zero 3 hq
    field_simp [hcu]
    push_cast
    ring

private lemma tendsto_pow_mul_geom_zero (m : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ m * q ^ n) Filter.atTop (nhds 0) := by
  have hr : 1 < q⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  have h := tendsto_pow_const_div_const_pow_of_one_lt m hr
  refine h.congr (fun n => ?_)
  rw [inv_pow, div_inv_eq_mul]

private lemma gaussian_half_integral (alpha : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-alpha * y ^ 2) = Real.sqrt (Real.pi / alpha) / 2 :=
  integral_gaussian_Ioi alpha

private lemma gaussian_tail_eq_erf (alpha d : ℝ) (halpha : 0 < alpha) :
    gaussianTailRatio alpha d = (1 - erf (d * Real.sqrt alpha)) / 2 := by
  have hint : Integrable (fun y : ℝ => Real.exp (-alpha * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq halpha
  have hfull : ∫ y : ℝ, Real.exp (-alpha * y ^ 2) = Real.sqrt (Real.pi / alpha) :=
    integral_gaussian alpha
  have hhalf : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-alpha * y ^ 2) =
      Real.sqrt (Real.pi / alpha) / 2 := gaussian_half_integral alpha
  have htail_split : ∫ y in Set.Ioi d, Real.exp (-alpha * y ^ 2) =
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-alpha * y ^ 2)) -
        ∫ y in (0 : ℝ)..d, Real.exp (-alpha * y ^ 2) := by
    rcases le_total 0 d with hd | hd
    · rw [intervalIntegral.integral_of_le hd]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 d ∪ Set.Ioi d :=
        (Set.Ioc_union_Ioi_eq_Ioi hd).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) d) (Set.Ioi d) :=
        Set.Ioc_disjoint_Ioi_same
      have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint.integrableOn hint.integrableOn
      rw [← hunion] at hadd
      linarith
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hd]
      have hunion : Set.Ioi d = Set.Ioc d 0 ∪ Set.Ioi (0 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi hd).symm
      have hdisj : Disjoint (Set.Ioc d 0) (Set.Ioi (0 : ℝ)) :=
        Set.Ioc_disjoint_Ioi_same
      have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint.integrableOn hint.integrableOn
      rw [← hunion] at hadd
      linarith
  have hsub : ∫ y in (0 : ℝ)..d, Real.exp (-alpha * y ^ 2) =
      (Real.sqrt alpha)⁻¹ * ∫ u in (0 : ℝ)..(d * Real.sqrt alpha), Real.exp (-(u ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => Real.exp (-(u ^ 2))) (a := 0) (b := d)
      (ne_of_gt (Real.sqrt_pos.mpr halpha))
    simp only [mul_zero, smul_eq_mul] at hcomp
    have harg : (fun x : ℝ => Real.exp (-((Real.sqrt alpha * x) ^ 2))) =
        (fun x : ℝ => Real.exp (-alpha * x ^ 2)) := by
      ext x
      rw [mul_pow, Real.sq_sqrt (le_of_lt halpha)]
      ring_nf
    rw [harg, mul_comm (Real.sqrt alpha) d] at hcomp
    exact hcomp
  unfold gaussianTailRatio erf
  rw [hfull, htail_split, hhalf, hsub]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_div : Real.sqrt (Real.pi / alpha) = Real.sqrt Real.pi / Real.sqrt alpha :=
    Real.sqrt_div (le_of_lt hpi) alpha
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hsqa_ne : Real.sqrt alpha ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr halpha)
  rw [hsq_div]
  field_simp [hsqpi_ne, hsqa_ne]

private lemma erf_zero : erf 0 = 0 := by
  unfold erf
  simp

private lemma erf_strictMono {x y : ℝ} (hxy : x < y) : erf x < erf y := by
  unfold erf
  have hc : 0 < 2 / Real.sqrt Real.pi := by positivity
  refine mul_lt_mul_of_pos_left ?_ hc
  have hcont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2))) := by fun_prop
  have hsplit : (∫ u in (0 : ℝ)..y, Real.exp (-(u ^ 2))) -
      (∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2))) =
      ∫ u in x..y, Real.exp (-(u ^ 2)) := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x y)
    linarith
  have hpos : 0 < ∫ u in x..y, Real.exp (-(u ^ 2)) :=
    intervalIntegral.integral_pos hxy hcont.continuousOn
      (fun u _ => le_of_lt (Real.exp_pos _))
      ⟨x, Set.left_mem_Icc.mpr (le_of_lt hxy), Real.exp_pos _⟩
  linarith

/-! ### Theorem 1: Renewal ISI Mixture, Laplace Moments, CV² Peak, and Burst Length -/

theorem solution_isi_mixture_moments_cv_peak_and_burst_renewal :
    StatementISIMixtureMomentsAndBurstRenewal := by
  refine ⟨?_, ?_, ?_⟩
  · intro w tlc siglc te htlc hsig hte
    have hPlc0 : invGaussLaplace tlc siglc 0 = 1 := by
      unfold invGaussLaplace
      simp
    have hPisi0 : isiLaplace w tlc siglc te 0 = 1 := by
      unfold isiLaplace
      rw [hPlc0]
      ring
    have hderiv_at : ∀ s : ℝ, 0 < 1 + 2 * s * siglc ^ 2 * tlc ^ 2 → 0 < 1 + s * te →
        HasDerivAt (isiLaplace w tlc siglc te)
          ((-tlc * invGaussLaplace tlc siglc s / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) *
              (1 - w + w / (1 + s * te)) +
            invGaussLaplace tlc siglc s * (-(w * te) / (1 + s * te) ^ 2)) s := by
      intro s hs1 hs2
      have hPlc := hasDerivAt_invGaussLaplace tlc siglc s htlc hsig hs1
      have hden_d : HasDerivAt (fun x : ℝ => 1 + x * te) te s := by
        simpa using ((hasDerivAt_id s).mul_const te).const_add 1
      have hfrac_d : HasDerivAt (fun x : ℝ => w / (1 + x * te))
          (-(w * te) / (1 + s * te) ^ 2) s := by
        have h := (hasDerivAt_const s w).div hden_d (ne_of_gt hs2)
        have hval : (0 * (1 + s * te) - w * te) / (1 + s * te) ^ 2 =
            -(w * te) / (1 + s * te) ^ 2 := by ring
        rwa [hval] at h
      have hM_d : HasDerivAt (fun x : ℝ => 1 - w + w / (1 + x * te))
          (-(w * te) / (1 + s * te) ^ 2) s := by
        simpa using hfrac_d.const_add (1 - w)
      have hprod := hPlc.mul hM_d
      have heq : isiLaplace w tlc siglc te =
          fun x : ℝ => invGaussLaplace tlc siglc x * (1 - w + w / (1 + x * te)) := by
        ext x; unfold isiLaplace; ring
      rw [heq]
      exact hprod
    have hD0 : HasDerivAt (isiLaplace w tlc siglc te) (-(isiMean w tlc te)) 0 := by
      have h := hderiv_at 0 (by norm_num) (by norm_num)
      rw [hPlc0] at h
      have hval : -tlc * 1 / Real.sqrt (1 + 2 * 0 * siglc ^ 2 * tlc ^ 2) *
          (1 - w + w / (1 + 0 * te)) + 1 * (-(w * te) / (1 + 0 * te) ^ 2) =
          -(isiMean w tlc te) := by
        unfold isiMean; norm_num
      rwa [hval] at h
    -- Second derivative at 0 via explicit derivative on an open neighborhood of 0
    let F1 : ℝ → ℝ := fun s =>
      (-tlc * invGaussLaplace tlc siglc s / Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) *
          (1 - w + w / (1 + s * te)) +
        invGaussLaplace tlc siglc s * (-(w * te) / (1 + s * te) ^ 2)
    have hEv : deriv (isiLaplace w tlc siglc te) =ᶠ[nhds (0 : ℝ)] F1 := by
      have hopen1 : IsOpen {s : ℝ | 0 < 1 + 2 * s * siglc ^ 2 * tlc ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      have hopen2 : IsOpen {s : ℝ | 0 < 1 + s * te} :=
        isOpen_lt continuous_const (by fun_prop)
      have hmem : ({s : ℝ | 0 < 1 + 2 * s * siglc ^ 2 * tlc ^ 2} ∩
          {s : ℝ | 0 < 1 + s * te}) ∈ nhds (0 : ℝ) :=
        Filter.inter_mem (hopen1.mem_nhds (by norm_num)) (hopen2.mem_nhds (by norm_num))
      exact Filter.eventually_of_mem hmem (fun s ⟨hs1, hs2⟩ => (hderiv_at s hs1 hs2).deriv)
    have hF1_d : HasDerivAt F1 (isiMean w tlc te ^ 2 + isiVar w tlc siglc te) 0 := by
      have hPlc0_d : HasDerivAt (invGaussLaplace tlc siglc) (-tlc) 0 := by
        have h := hasDerivAt_invGaussLaplace tlc siglc 0 htlc hsig (by norm_num)
        rw [hPlc0] at h
        simpa using h
      have hsqrt_d : HasDerivAt (fun s : ℝ => Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2))
          (siglc ^ 2 * tlc ^ 2) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => 1 + 2 * s * siglc ^ 2 * tlc ^ 2)
            (2 * siglc ^ 2 * tlc ^ 2) 0 := by
          have h1 : HasDerivAt (fun x : ℝ => x * (2 * siglc ^ 2 * tlc ^ 2))
              (1 * (2 * siglc ^ 2 * tlc ^ 2)) 0 := (hasDerivAt_id 0).mul_const _
          simpa [mul_assoc, mul_left_comm, mul_comm] using h1.const_add 1
        have h := hlin.sqrt (by norm_num)
        have hval : 2 * siglc ^ 2 * tlc ^ 2 / (2 * Real.sqrt (1 + 2 * 0 * siglc ^ 2 * tlc ^ 2)) =
            siglc ^ 2 * tlc ^ 2 := by norm_num; ring
        rwa [hval] at h
      have hq_d : HasDerivAt
          (fun s : ℝ => -tlc * invGaussLaplace tlc siglc s /
            Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2))
          (tlc ^ 2 + tlc ^ 3 * siglc ^ 2) 0 := by
        have hnum := hPlc0_d.const_mul (-tlc)
        have h := hnum.div hsqrt_d (by norm_num)
        rw [hPlc0] at h
        have hval : (-tlc * -tlc * Real.sqrt (1 + 2 * 0 * siglc ^ 2 * tlc ^ 2) -
            -tlc * 1 * (siglc ^ 2 * tlc ^ 2)) / Real.sqrt (1 + 2 * 0 * siglc ^ 2 * tlc ^ 2) ^ 2 =
            tlc ^ 2 + tlc ^ 3 * siglc ^ 2 := by norm_num; ring
        rwa [hval] at h
      have hden_d : HasDerivAt (fun s : ℝ => 1 + s * te) te 0 := by
        simpa using ((hasDerivAt_id 0).mul_const te).const_add 1
      have hM_d : HasDerivAt (fun s : ℝ => 1 - w + w / (1 + s * te)) (-(w * te)) 0 := by
        have h := ((hasDerivAt_const 0 w).div hden_d (by norm_num)).const_add (1 - w)
        have hval : (0 * (1 + 0 * te) - w * te) / (1 + 0 * te) ^ 2 = -(w * te) := by norm_num
        rwa [hval] at h
      have hM'_d : HasDerivAt (fun s : ℝ => -(w * te) / (1 + s * te) ^ 2)
          (2 * w * te ^ 2) 0 := by
        have hsq := hden_d.pow 2
        have h := (hasDerivAt_const 0 (-(w * te))).div hsq (by norm_num)
        refine h.congr_deriv ?_
        simp only [Pi.pow_apply]
        norm_num
        ring
      have hterm1 := hq_d.mul hM_d
      have hterm2 := hPlc0_d.mul hM'_d
      have hsum := hterm1.add hterm2
      dsimp only [F1]
      rw [hPlc0] at hsum
      have hval : (tlc ^ 2 + tlc ^ 3 * siglc ^ 2) * (1 - w + w / (1 + 0 * te)) +
          -tlc * 1 / Real.sqrt (1 + 2 * 0 * siglc ^ 2 * tlc ^ 2) * -(w * te) +
          (-tlc * (-(w * te) / (1 + 0 * te) ^ 2) + 1 * (2 * w * te ^ 2)) =
          isiMean w tlc te ^ 2 + isiVar w tlc siglc te := by
        unfold isiMean isiVar; norm_num; ring
      rwa [hval] at hsum
    exact ⟨hPlc0, hPisi0, hD0, hF1_d.congr_of_eventuallyEq hEv⟩
  · intro tlc te htlc hte
    dsimp only
    have hsum_pos : 0 < te + tlc := by linarith
    have hwStar_pos : 0 < tlc / (te + tlc) := by positivity
    have hwStar_lt : tlc / (te + tlc) < 1 := (div_lt_one hsum_pos).mpr (by linarith)
    have hpeak : switchingCV2 (tlc / (te + tlc)) tlc te = te ^ 2 / (tlc * (2 * te + tlc)) := by
      unfold switchingCV2
      have h1 : te + tlc ≠ 0 := ne_of_gt hsum_pos
      have h2 : tlc ≠ 0 := ne_of_gt htlc
      have h3 : 2 * te + tlc ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
    have hend1 : switchingCV2 1 tlc te < 1 := by
      unfold switchingCV2
      rw [div_lt_one (by positivity)]
      nlinarith
    refine ⟨hwStar_pos, hwStar_lt, hpeak, hend1, ?_, ?_⟩
    · intro w hw0 _
      have hdef : switchingCV2 (tlc / (te + tlc)) tlc te - switchingCV2 w tlc te =
          te ^ 2 * ((te + tlc) * w - tlc) ^ 2 /
            (tlc * (2 * te + tlc) * (w * te + tlc) ^ 2) := by
        rw [hpeak]
        unfold switchingCV2
        have h1 : tlc ≠ 0 := ne_of_gt htlc
        have h2 : 2 * te + tlc ≠ 0 := by positivity
        have h3 : w * te + tlc ≠ 0 := by positivity
        field_simp [h1, h2, h3]
        ring
      refine ⟨hdef, ?_⟩
      have hnonneg : 0 ≤ switchingCV2 (tlc / (te + tlc)) tlc te - switchingCV2 w tlc te := by
        rw [hdef]; positivity
      linarith
    · rw [hpeak, one_lt_div (by positivity)]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      constructor
      · intro h
        by_contra hle
        push Not at hle
        rcases le_or_gt te tlc with h1 | h1
        · nlinarith
        · have hsub : te - tlc ≤ Real.sqrt 2 * tlc := by linarith
          have hsub_pos : 0 < te - tlc := by linarith
          have hsq_le : (te - tlc) ^ 2 ≤ (Real.sqrt 2 * tlc) ^ 2 := by nlinarith
          have h2 : (Real.sqrt 2 * tlc) ^ 2 = 2 * tlc ^ 2 := by
            rw [mul_pow, hsq2]
          nlinarith
      · intro h
        have hsub : Real.sqrt 2 * tlc < te - tlc := by linarith
        have hpos : 0 < Real.sqrt 2 * tlc := by positivity
        have h1 : (Real.sqrt 2 * tlc) ^ 2 < (te - tlc) ^ 2 := by nlinarith
        have h2 : (Real.sqrt 2 * tlc) ^ 2 = 2 * tlc ^ 2 := by rw [mul_pow, hsq2]
        nlinarith
  · intro w hw0 hw1
    set q := 1 - w
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have h1q : 1 - q = w := by ring
    have hw_ne : w ≠ 0 := ne_of_gt hw0
    have hgeom : HasSum (fun k : ℕ => q ^ k) (1 / w) := by
      have h := hasSum_geometric_of_lt_one (le_of_lt hq0) hq1
      simpa [h1q, one_div] using h
    have hS0 : HasSum (burstLengthPMF w) 1 := by
      have h := hgeom.mul_left w
      rw [mul_one_div_cancel hw_ne] at h
      exact h
    have ht0 : Filter.Tendsto (fun n : ℕ => q ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1
    have ht1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_mul_geom_zero 1 q hq0 hq1
    have ht2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_mul_geom_zero 2 q hq0 hq1
    have hS1 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * burstLengthPMF w k) (1 / w) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold burstLengthPMF; positivity)]
      have hpar : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * burstLengthPMF w k =
          (1 - (n : ℝ) * q ^ n - q ^ n + (n : ℝ) * q ^ n * q) / w := by
        intro n
        have hmul : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * burstLengthPMF w k =
            w * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * q ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold burstLengthPMF; ring
        rw [hmul, partial_sum_geom_linear q (by rw [h1q]; exact hw_ne), h1q]
        field_simp [hw_ne]
        rw [pow_succ]
        ring
      simp_rw [hpar]
      have hlim : Filter.Tendsto
          (fun n : ℕ => (1 - (n : ℝ) * q ^ n - q ^ n + (n : ℝ) * q ^ n * q) / w)
          Filter.atTop (nhds ((1 - 0 - 0 + 0 * q) / w)) := by
        exact ((((tendsto_const_nhds.sub ht1).sub ht0).add (ht1.mul_const q)).div_const w)
      simpa using hlim
    have hS2 : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * burstLengthPMF w k) ((2 - w) / w ^ 2) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold burstLengthPMF; positivity)]
      have hpar : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * burstLengthPMF w k =
          (1 + q - ((n : ℝ) ^ 2 * q ^ n + 2 * ((n : ℝ) * q ^ n) + q ^ n) +
            (2 * ((n : ℝ) ^ 2 * q ^ n) + 2 * ((n : ℝ) * q ^ n) - q ^ n) * q -
            ((n : ℝ) ^ 2 * q ^ n) * q ^ 2) / w ^ 2 := by
        intro n
        have hmul : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * burstLengthPMF w k =
            w * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * q ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold burstLengthPMF; ring
        rw [hmul, partial_sum_geom_quad q (by rw [h1q]; exact hw_ne), h1q]
        field_simp [hw_ne]
        rw [show q ^ (n + 2) = q ^ n * q ^ 2 by rw [pow_add], pow_succ]
        ring
      simp_rw [hpar]
      have hlim : Filter.Tendsto
          (fun n : ℕ =>
            (1 + q - ((n : ℝ) ^ 2 * q ^ n + 2 * ((n : ℝ) * q ^ n) + q ^ n) +
              (2 * ((n : ℝ) ^ 2 * q ^ n) + 2 * ((n : ℝ) * q ^ n) - q ^ n) * q -
              ((n : ℝ) ^ 2 * q ^ n) * q ^ 2) / w ^ 2)
          Filter.atTop
          (nhds ((1 + q - (0 + 2 * 0 + 0) + (2 * 0 + 2 * 0 - 0) * q - 0 * q ^ 2) / w ^ 2)) := by
        exact ((((tendsto_const_nhds.sub
          ((ht2.add (ht1.const_mul 2)).add ht0)).add
          ((((ht2.const_mul 2).add (ht1.const_mul 2)).sub ht0).mul_const q)).sub
          (ht2.mul_const (q ^ 2))).div_const (w ^ 2))
      convert hlim using 2
      dsimp only [q]
      ring
    exact ⟨hS0, hS1, hS2⟩

/-! ### Theorem 2: Fokker-Planck Stationary Density, Splitting Probability, and Kramers Audit -/

theorem solution_fokker_planck_splitting_and_kramers_audit :
    StatementFokkerPlanckSplittingAndKramersAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U N sigma y U' hsig hU
    have hsig2 : sigma ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    have h1 : HasDerivAt (fpStationaryTrue U N sigma)
        (-(2 * U' / sigma ^ 2) * fpStationaryTrue U N sigma y) y := by
      have hexp := ((hU.const_mul (-2)).div_const (sigma ^ 2)).exp
      have h := hexp.const_mul N
      have hval : N * (Real.exp (-2 * U y / sigma ^ 2) * (-2 * U' / sigma ^ 2)) =
          -(2 * U' / sigma ^ 2) * fpStationaryTrue U N sigma y := by
        unfold fpStationaryTrue; ring
      rw [hval] at h
      exact h
    have h2 : U' * fpStationaryTrue U N sigma y +
        (sigma ^ 2 / 2) * (-(2 * U' / sigma ^ 2) * fpStationaryTrue U N sigma y) = 0 := by
      field_simp [hsig2]
      ring
    have h3 : HasDerivAt (fpStationaryPrintedL648 U N sigma)
        (-(U' / (2 * sigma ^ 2)) * fpStationaryPrintedL648 U N sigma y) y := by
      have hexp := (hU.neg.div_const (2 * sigma ^ 2)).exp
      have h := hexp.const_mul N
      refine h.congr_deriv ?_
      unfold fpStationaryPrintedL648
      simp only [Pi.neg_apply]
      ring
    have h4 : U' * fpStationaryPrintedL648 U N sigma y +
        (sigma ^ 2 / 2) * (-(U' / (2 * sigma ^ 2)) * fpStationaryPrintedL648 U N sigma y) =
        (3 / 4 : ℝ) * U' * fpStationaryPrintedL648 U N sigma y := by
      field_simp [hsig2]
      ring
    exact ⟨h1, h2, h3, h4⟩
  · intro N sigma lam1 _ hsig _
    have hsig2 : sigma ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsig)
    have hU' : ∀ y : ℝ, HasDerivAt (quadBarrierPotential lam1) (-lam1 * y) y := by
      intro y
      have h := ((hasDerivAt_pow 2 y).const_mul (-(lam1 / 2)))
      refine h.congr_deriv ?_
      norm_num
      ring
    have hp' : ∀ y : ℝ, HasDerivAt
        (fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma)
        (-((-lam1 * y) / (2 * sigma ^ 2)) *
          fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma y) y := by
      intro y
      have hexp := ((hU' y).neg.div_const (2 * sigma ^ 2)).exp
      have h := hexp.const_mul N
      refine h.congr_deriv ?_
      unfold fpStationaryPrintedL648
      simp only [Pi.neg_apply]
      ring
    have hflux_eq : (fun y : ℝ =>
        deriv (quadBarrierPotential lam1) y *
          fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma y +
        (sigma ^ 2 / 2) *
          deriv (fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma) y) =
        (fun y : ℝ => (-(3 / 4 : ℝ) * lam1 * y) *
          fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma y) := by
      ext y
      rw [(hU' y).deriv, (hp' y).deriv]
      field_simp [hsig2]
      ring
    rw [hflux_eq]
    have hlin : HasDerivAt (fun y : ℝ => -(3 / 4 : ℝ) * lam1 * y) (-(3 / 4 : ℝ) * lam1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(3 / 4 : ℝ) * lam1)
    have hprod := hlin.mul (hp' 0)
    have hp0 : fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma 0 = N := by
      unfold fpStationaryPrintedL648 quadBarrierPotential
      simp
    rw [hp0] at hprod
    have hval : -(3 / 4 : ℝ) * lam1 * N +
        -(3 / 4 : ℝ) * lam1 * 0 * (-(-lam1 * 0 / (2 * sigma ^ 2)) * N) =
        -(3 / 4 : ℝ) * lam1 * N := by ring
    rwa [hval] at hprod
  · intro dlc lam1 sigm hlam hsig
    have ha1 : 0 < lam1 / sigm ^ 2 := by positivity
    have ha2 : 0 < lam1 / (4 * sigm ^ 2) := by positivity
    have hsq1 : Real.sqrt (lam1 / sigm ^ 2) = Real.sqrt lam1 / sigm := by
      rw [Real.sqrt_div (le_of_lt hlam), Real.sqrt_sq (le_of_lt hsig)]
    have hsq2 : Real.sqrt (lam1 / (4 * sigm ^ 2)) = Real.sqrt lam1 / (2 * sigm) := by
      rw [Real.sqrt_div (le_of_lt hlam),
        show (4 : ℝ) * sigm ^ 2 = (2 * sigm) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hgt1 : gaussianTailRatio (lam1 / sigm ^ 2) dlc = splitProbExact dlc lam1 sigm := by
      rw [gaussian_tail_eq_erf _ _ ha1, hsq1]
      unfold splitProbExact
      ring_nf
    have hgt2 : gaussianTailRatio (lam1 / (4 * sigm ^ 2)) dlc =
        splitProbPrintedL667 dlc lam1 sigm := by
      rw [gaussian_tail_eq_erf _ _ ha2, hsq2]
      unfold splitProbPrintedL667
      ring_nf
    have h0a : splitProbExact 0 lam1 sigm = 1 / 2 := by
      unfold splitProbExact
      simp [erf_zero]
    have h0b : splitProbPrintedL667 0 lam1 sigm = 1 / 2 := by
      unfold splitProbPrintedL667
      simp [erf_zero]
    refine ⟨hgt1, hgt2, h0a, h0b, ?_⟩
    intro hdlc
    have hpos_ratio : 0 < gaussianTailRatio (lam1 / sigm ^ 2) dlc := by
      unfold gaussianTailRatio
      have hden : 0 < ∫ y : ℝ, Real.exp (-(lam1 / sigm ^ 2) * y ^ 2) := by
        rw [integral_gaussian (lam1 / sigm ^ 2)]
        positivity
      have hnum : 0 < ∫ y in Set.Ioi dlc, Real.exp (-(lam1 / sigm ^ 2) * y ^ 2) := by
        have hint : IntegrableOn (fun y : ℝ => Real.exp (-(lam1 / sigm ^ 2) * y ^ 2))
            (Set.Ioi dlc) volume := (integrable_exp_neg_mul_sq ha1).integrableOn
        have hle : ∫ y in Set.Ioc dlc (dlc + 1), Real.exp (-(lam1 / sigm ^ 2) * y ^ 2) ≤
            ∫ y in Set.Ioi dlc, Real.exp (-(lam1 / sigm ^ 2) * y ^ 2) := by
          refine MeasureTheory.setIntegral_mono_set hint
            (Filter.Eventually.of_forall (fun _ => le_of_lt (Real.exp_pos _)))
            (Filter.Eventually.of_forall (fun y hy => hy.1))
        have hcont : Continuous (fun y : ℝ => Real.exp (-(lam1 / sigm ^ 2) * y ^ 2)) := by
          fun_prop
        have hsub_pos : 0 < ∫ y in Set.Ioc dlc (dlc + 1),
            Real.exp (-(lam1 / sigm ^ 2) * y ^ 2) := by
          rw [← intervalIntegral.integral_of_le (by linarith : dlc ≤ dlc + 1)]
          exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
            (fun y _ => le_of_lt (Real.exp_pos _))
            ⟨dlc, Set.left_mem_Icc.mpr (by linarith), Real.exp_pos _⟩
        linarith
      exact div_pos hnum hden
    have hz_pos : 0 < dlc * Real.sqrt lam1 / (2 * sigm) := by positivity
    have hz_lt : dlc * Real.sqrt lam1 / (2 * sigm) < dlc * Real.sqrt lam1 / sigm := by
      have h : 0 < dlc * Real.sqrt lam1 / (2 * sigm) := hz_pos
      have h2 : dlc * Real.sqrt lam1 / sigm = 2 * (dlc * Real.sqrt lam1 / (2 * sigm)) := by ring
      linarith
    have herf1 : erf 0 < erf (dlc * Real.sqrt lam1 / (2 * sigm)) := erf_strictMono hz_pos
    have herf2 : erf (dlc * Real.sqrt lam1 / (2 * sigm)) <
        erf (dlc * Real.sqrt lam1 / sigm) := erf_strictMono hz_lt
    rw [erf_zero] at herf1
    refine ⟨?_, ?_, ?_⟩
    · rwa [← hgt1]
    · unfold splitProbExact splitProbPrintedL667
      linarith
    · unfold splitProbPrintedL667
      linarith
  · intro I Isn Cm a ys yn hCm
    dsimp only
    unfold cubicSNPotential deltaUSNPrintedL850
    constructor
    · field_simp [hCm]; ring
    · field_simp [hCm]; ring
  · intro I Isn Cm a ysn sigma hI hCm ha hsig
    dsimp only
    set delta := Real.sqrt ((Isn - I) / ((-a) * Cm))
    have hneg_a : 0 < -a := by linarith
    have hdI : 0 < Isn - I := by linarith
    have hdelta_pos : 0 < delta := Real.sqrt_pos.mpr (by positivity)
    have hdelta_sq : delta ^ 2 = (Isn - I) / ((-a) * Cm) :=
      Real.sq_sqrt (by positivity)
    have hCm_ne : Cm ≠ 0 := ne_of_gt hCm
    have ha_ne : a ≠ 0 := ne_of_lt ha
    have hU' : ∀ y : ℝ, HasDerivAt (cubicSNPotential I Isn Cm a ysn)
        ((Isn - I) / Cm + a * (y - ysn) ^ 2) y := by
      intro y
      unfold cubicSNPotential
      have h1 : HasDerivAt (fun z : ℝ => (Isn - I) * (z - ysn) / Cm) ((Isn - I) / Cm) y := by
        have hsub : HasDerivAt (fun z : ℝ => z - ysn) 1 y := (hasDerivAt_id y).sub_const ysn
        simpa using (hsub.const_mul (Isn - I)).div_const Cm
      have h2 : HasDerivAt (fun z : ℝ => a * (z - ysn) ^ 3 / 3) (a * (y - ysn) ^ 2) y := by
        have hsub : HasDerivAt (fun z : ℝ => z - ysn) 1 y := (hasDerivAt_id y).sub_const ysn
        have hpow := hsub.pow 3
        have hm := (hpow.const_mul a).div_const 3
        refine hm.congr_deriv ?_
        norm_num
        ring
      exact h1.add h2
    have hU'' : ∀ y : ℝ, HasDerivAt (deriv (cubicSNPotential I Isn Cm a ysn))
        (2 * a * (y - ysn)) y := by
      intro y
      have hfun : deriv (cubicSNPotential I Isn Cm a ysn) =
          fun z : ℝ => (Isn - I) / Cm + a * (z - ysn) ^ 2 := by
        ext z; exact (hU' z).deriv
      rw [hfun]
      have hsub : HasDerivAt (fun z : ℝ => z - ysn) 1 y := (hasDerivAt_id y).sub_const ysn
      have h2 := ((hsub.pow 2).const_mul a).const_add ((Isn - I) / Cm)
      refine h2.congr_deriv ?_
      norm_num
      ring
    have h0_val : (Isn - I) / Cm + a * delta ^ 2 = 0 := by
      rw [hdelta_sq]
      field_simp [hCm_ne, ha_ne]
      ring
    have hcurv_eq : 2 * (-a) * delta = 2 * Real.sqrt ((-a) * (Isn - I) / Cm) := by
      dsimp only [delta]
      have h1 : (-a) * Real.sqrt ((Isn - I) / ((-a) * Cm)) =
          Real.sqrt ((-a) ^ 2 * ((Isn - I) / ((-a) * Cm))) := by
        rw [Real.sqrt_mul (sq_nonneg (-a)), Real.sqrt_sq (le_of_lt hneg_a)]
      have h2 : (-a) ^ 2 * ((Isn - I) / ((-a) * Cm)) = (-a) * (Isn - I) / Cm := by
        field_simp [hCm_ne, ha_ne]
      rw [mul_assoc, h1, h2]
    have hys0 : HasDerivAt (cubicSNPotential I Isn Cm a ysn) 0 (ysn + delta) := by
      have h := hU' (ysn + delta)
      convert h using 1
      rw [add_sub_cancel_left]
      exact h0_val.symm
    have hyn0 : HasDerivAt (cubicSNPotential I Isn Cm a ysn) 0 (ysn - delta) := by
      have h := hU' (ysn - delta)
      convert h using 1
      rw [sub_sub_cancel_left, neg_sq]
      exact h0_val.symm
    have hys2 : HasDerivAt (deriv (cubicSNPotential I Isn Cm a ysn))
        (-(2 * Real.sqrt ((-a) * (Isn - I) / Cm))) (ysn + delta) := by
      have h := hU'' (ysn + delta)
      convert h using 1
      rw [add_sub_cancel_left]
      linarith [hcurv_eq]
    have hyn2 : HasDerivAt (deriv (cubicSNPotential I Isn Cm a ysn))
        (2 * Real.sqrt ((-a) * (Isn - I) / Cm)) (ysn - delta) := by
      have h := hU'' (ysn - delta)
      convert h using 1
      rw [sub_sub_cancel_left]
      linarith [hcurv_eq]
    have hdU1 : cubicSNPotential I Isn Cm a ysn (ysn + delta) -
        cubicSNPotential I Isn Cm a ysn (ysn - delta) =
        (2 / 3 : ℝ) * ((I - Isn) * ((ysn - delta) - (ysn + delta)) / Cm) := by
      unfold cubicSNPotential
      have h1 : a * delta ^ 3 = -(Isn - I) * delta / Cm := by
        calc a * delta ^ 3 = (a * delta ^ 2) * delta := by ring
          _ = (-(Isn - I) / Cm) * delta := by
                rw [hdelta_sq]; field_simp [hCm_ne, ha_ne]
          _ = -(Isn - I) * delta / Cm := by ring
      have hsub1 : (ysn + delta) - ysn = delta := by ring
      have hsub2 : (ysn - delta) - ysn = -delta := by ring
      have hsub3 : (ysn - delta) - (ysn + delta) = -2 * delta := by ring
      rw [hsub1, hsub2, hsub3]
      calc (Isn - I) * delta / Cm + a * delta ^ 3 / 3 -
              ((Isn - I) * (-delta) / Cm + a * (-delta) ^ 3 / 3)
          = 2 * ((Isn - I) * delta / Cm) + (2 / 3 : ℝ) * (a * delta ^ 3) := by ring
        _ = 2 * ((Isn - I) * delta / Cm) + (2 / 3 : ℝ) * (-(Isn - I) * delta / Cm) := by
              rw [h1]
        _ = (2 / 3 : ℝ) * ((I - Isn) * (-2 * delta) / Cm) := by ring
    have hdU2 : cubicSNPotential I Isn Cm a ysn (ysn + delta) -
        cubicSNPotential I Isn Cm a ysn (ysn - delta) =
        (4 / (3 * Real.sqrt (-a))) * ((Isn - I) / Cm) ^ (3 / 2 : ℝ) := by
      rw [hdU1]
      have hpow : ((Isn - I) / Cm) ^ (3 / 2 : ℝ) =
          ((Isn - I) / Cm) * Real.sqrt ((Isn - I) / Cm) := by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
          Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
      have hdelta_eq : delta = Real.sqrt ((Isn - I) / Cm) / Real.sqrt (-a) := by
        dsimp only [delta]
        rw [show (Isn - I) / ((-a) * Cm) = ((Isn - I) / Cm) / (-a) by ring,
          Real.sqrt_div (by positivity)]
      rw [hpow, show (ysn - delta) - (ysn + delta) = -2 * delta by ring, hdelta_eq]
      have hsqa_ne : Real.sqrt (-a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hneg_a)
      field_simp [hCm_ne, hsqa_ne]
      ring
    have hdU_pos : 0 < cubicSNPotential I Isn Cm a ysn (ysn + delta) -
        cubicSNPotential I Isn Cm a ysn (ysn - delta) := by
      rw [hdU1]
      have hsub : (ysn - delta) - (ysn + delta) = -2 * delta := by ring
      rw [hsub]
      have : (I - Isn) * (-2 * delta) = 2 * (Isn - I) * delta := by ring
      rw [this]
      positivity
    have hL850_eq : deltaUSNPrintedL850 I Isn Cm a (ysn + delta) (ysn - delta) =
        2 * (cubicSNPotential I Isn Cm a ysn (ysn + delta) -
          cubicSNPotential I Isn Cm a ysn (ysn - delta)) := by
      rw [hdU1]
      unfold deltaUSNPrintedL850
      have hsub : (ysn - delta) - (ysn + delta) = -2 * delta := by ring
      rw [hsub]
      have h1 : a * delta ^ 3 = -(Isn - I) * delta / Cm := by
        calc a * delta ^ 3 = (a * delta ^ 2) * delta := by ring
          _ = (-(Isn - I) / Cm) * delta := by
                rw [hdelta_sq]; field_simp [hCm_ne, ha_ne]
          _ = -(Isn - I) * delta / Cm := by ring
      calc (I - Isn) * (-2 * delta) / Cm + a / 12 * (-2 * delta) ^ 3
          = 2 * (Isn - I) * delta / Cm - (2 / 3 : ℝ) * (a * delta ^ 3) := by ring
        _ = 2 * (Isn - I) * delta / Cm - (2 / 3 : ℝ) * (-(Isn - I) * delta / Cm) := by rw [h1]
        _ = 2 * ((2 / 3 : ℝ) * ((I - Isn) * (-2 * delta) / Cm)) := by ring
    have hKramers : deltaUSNPrintedL850 I Isn Cm a (ysn + delta) (ysn - delta) / (2 * sigma ^ 2) =
        (1 / 2 : ℝ) * (2 * (cubicSNPotential I Isn Cm a ysn (ysn + delta) -
          cubicSNPotential I Isn Cm a ysn (ysn - delta)) / sigma ^ 2) := by
      rw [hL850_eq]
      have hsig2 : sigma ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsig)
      field_simp [hsig2]
    exact ⟨hys0, hyn0, hys2, hyn2, hdU1, hdU2, hdU_pos, hL850_eq, hKramers⟩

/-! ### Theorem 3: Limit-Cycle Distance, `L712` Audit, and Homoclinic Period Scaling -/

theorem solution_limit_cycle_distance_and_homoclinic_scaling :
    StatementLimitCycleDistanceAndHomoclinicScaling := by
  refine ⟨?_, ?_⟩
  · intro l11 a Cm Isn Ihom hl11 ha hCm hI
    have hCpos : 0 < l11 / (a * Cm) := by positivity
    have hsqrtC_pos : 0 < Real.sqrt (l11 / (a * Cm)) := Real.sqrt_pos.mpr hCpos
    have hdI_pos : 0 < Isn - Ihom := by linarith
    have hsqrt_dI_pos : 0 < Real.sqrt (Isn - Ihom) := Real.sqrt_pos.mpr hdI_pos
    have h0 : distLC l11 a Cm Isn Ihom Ihom = 0 := by
      unfold distLC; ring
    have hsn : distLC l11 a Cm Isn Ihom Isn = Real.sqrt (l11 * (Isn - Ihom) / (a * Cm)) := by
      unfold distLC
      simp only [sub_self, Real.sqrt_zero, sub_zero]
      rw [← Real.sqrt_mul (le_of_lt hCpos)]
      congr 1; ring
    have hderiv_hom : HasDerivAt (distLC l11 a Cm Isn Ihom)
        (Real.sqrt (l11 / (4 * a * Cm)) / Real.sqrt (Isn - Ihom)) Ihom := by
      have hlin : HasDerivAt (fun I : ℝ => Isn - I) (-1) Ihom :=
        (hasDerivAt_id Ihom).const_sub Isn
      have hsq : HasDerivAt (fun I : ℝ => Real.sqrt (Isn - I))
          (-1 / (2 * Real.sqrt (Isn - Ihom))) Ihom := hlin.sqrt (ne_of_gt hdI_pos)
      have hdiff := (hsq.const_sub (Real.sqrt (Isn - Ihom))).const_mul (Real.sqrt (l11 / (a * Cm)))
      have h4 : Real.sqrt (l11 / (4 * a * Cm)) = Real.sqrt (l11 / (a * Cm)) / 2 := by
        rw [show l11 / (4 * a * Cm) = (l11 / (a * Cm)) / 4 by ring,
          Real.sqrt_div (le_of_lt hCpos), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have hval : Real.sqrt (l11 / (a * Cm)) * -(-1 / (2 * Real.sqrt (Isn - Ihom))) =
          Real.sqrt (l11 / (4 * a * Cm)) / Real.sqrt (Isn - Ihom) := by
        rw [h4]; ring
      rw [hval] at hdiff
      exact hdiff
    have hrat : ∀ I : ℝ, Ihom ≤ I → I ≤ Isn →
        distLC l11 a Cm Isn Ihom I =
          Real.sqrt (l11 / (a * Cm)) *
            ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I))) := by
      intro I _ hI2
      unfold distLC
      congr 1
      have hden_pos : 0 < Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I) :=
        add_pos_of_pos_of_nonneg hsqrt_dI_pos (Real.sqrt_nonneg _)
      rw [eq_div_iff (ne_of_gt hden_pos)]
      have hsq1 : Real.sqrt (Isn - Ihom) ^ 2 = Isn - Ihom := Real.sq_sqrt (le_of_lt hdI_pos)
      have hsq2 : Real.sqrt (Isn - I) ^ 2 = Isn - I := Real.sq_sqrt (by linarith)
      nlinarith
    have hmono : ∀ I1 I2 : ℝ, Ihom ≤ I1 → I1 < I2 → I2 ≤ Isn →
        distLC l11 a Cm Isn Ihom I1 < distLC l11 a Cm Isn Ihom I2 := by
      intro I1 I2 _ h12 h2sn
      unfold distLC
      refine mul_lt_mul_of_pos_left ?_ hsqrtC_pos
      have hsq : Real.sqrt (Isn - I2) < Real.sqrt (Isn - I1) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      linarith
    have hlin_rel : Real.sqrt (l11 / (4 * a * Cm)) = Real.sqrt (l11 / (a * Cm)) / 2 := by
      rw [show l11 / (4 * a * Cm) = (l11 / (a * Cm)) / 4 by ring,
        Real.sqrt_div (le_of_lt hCpos), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h712_rel : Real.sqrt (l11 / (2 * a * Cm)) =
        Real.sqrt 2 * Real.sqrt (l11 / (4 * a * Cm)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have henv : ∀ I : ℝ, Ihom < I → I ≤ Isn →
        distLCLinExact l11 a Cm Isn Ihom I < distLC l11 a Cm Isn Ihom I ∧
        distLC l11 a Cm Isn Ihom I ≤ 2 * distLCLinExact l11 a Cm Isn Ihom I ∧
        distLCPrintedL712 l11 a Cm Isn Ihom I =
          Real.sqrt 2 * distLCLinExact l11 a Cm Isn Ihom I ∧
        distLCPrintedL712 l11 a Cm Isn Ihom I ≠ distLCLinExact l11 a Cm Isn Ihom I := by
      intro I hI1 hI2
      rw [hrat I (le_of_lt hI1) hI2]
      have hden_pos : 0 < Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I) :=
        add_pos_of_pos_of_nonneg hsqrt_dI_pos (Real.sqrt_nonneg _)
      have hsq_lt : Real.sqrt (Isn - I) < Real.sqrt (Isn - Ihom) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have hden_lt : Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I) <
          2 * Real.sqrt (Isn - Ihom) := by linarith
      have hden_ge : Real.sqrt (Isn - Ihom) ≤
          Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I) := by
        linarith [Real.sqrt_nonneg (Isn - I)]
      have hlin_pos : 0 < distLCLinExact l11 a Cm Isn Ihom I := by
        unfold distLCLinExact
        rw [hlin_rel]
        have : 0 < I - Ihom := by linarith
        positivity
      have hL1 : distLCLinExact l11 a Cm Isn Ihom I <
          Real.sqrt (l11 / (a * Cm)) *
            ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I))) := by
        unfold distLCLinExact
        rw [hlin_rel]
        have hstep : (I - Ihom) / (2 * Real.sqrt (Isn - Ihom)) <
            (I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I)) :=
          div_lt_div_of_pos_left (by linarith) hden_pos hden_lt
        calc Real.sqrt (l11 / (a * Cm)) / 2 * ((I - Ihom) / Real.sqrt (Isn - Ihom))
            = Real.sqrt (l11 / (a * Cm)) * ((I - Ihom) / (2 * Real.sqrt (Isn - Ihom))) := by ring
          _ < Real.sqrt (l11 / (a * Cm)) *
              ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I))) :=
              mul_lt_mul_of_pos_left hstep hsqrtC_pos
      have hU1 : Real.sqrt (l11 / (a * Cm)) *
            ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I))) ≤
          2 * distLCLinExact l11 a Cm Isn Ihom I := by
        unfold distLCLinExact
        rw [hlin_rel]
        have hstep : (I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I)) ≤
            (I - Ihom) / Real.sqrt (Isn - Ihom) :=
          div_le_div_of_nonneg_left (by linarith) hsqrt_dI_pos hden_ge
        calc Real.sqrt (l11 / (a * Cm)) *
              ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I)))
            ≤ Real.sqrt (l11 / (a * Cm)) * ((I - Ihom) / Real.sqrt (Isn - Ihom)) :=
              mul_le_mul_of_nonneg_left hstep (le_of_lt hsqrtC_pos)
          _ = 2 * (Real.sqrt (l11 / (a * Cm)) / 2 * ((I - Ihom) / Real.sqrt (Isn - Ihom))) := by
              ring
      have hratio : distLCPrintedL712 l11 a Cm Isn Ihom I =
          Real.sqrt 2 * distLCLinExact l11 a Cm Isn Ihom I := by
        unfold distLCPrintedL712 distLCLinExact
        rw [h712_rel]; ring
      have hne : distLCPrintedL712 l11 a Cm Isn Ihom I ≠ distLCLinExact l11 a Cm Isn Ihom I := by
        rw [hratio]
        intro heq
        have h1 : Real.sqrt 2 = 1 := by
          have := mul_right_cancel₀ (ne_of_gt hlin_pos) (by linarith : Real.sqrt 2 *
            distLCLinExact l11 a Cm Isn Ihom I = 1 * distLCLinExact l11 a Cm Isn Ihom I)
          exact this
        have h2 : Real.sqrt 2 ^ 2 = 1 := by rw [h1]; norm_num
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
        norm_num at h2
      exact ⟨hL1, hU1, hratio, hne⟩
    have hrt2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrt2_lt2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hcross : let Icross := Ihom + (2 * Real.sqrt 2 - 2) * (Isn - Ihom)
        distLC l11 a Cm Isn Ihom Icross = distLCPrintedL712 l11 a Cm Isn Ihom Icross ∧
        (∀ I : ℝ, Ihom < I → I < Icross →
          distLC l11 a Cm Isn Ihom I < distLCPrintedL712 l11 a Cm Isn Ihom I) := by
      dsimp only
      set Icross := Ihom + (2 * Real.sqrt 2 - 2) * (Isn - Ihom)
      have hsub_cross : Isn - Icross = (Real.sqrt 2 - 1) ^ 2 * (Isn - Ihom) := by
        dsimp only [Icross]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hsq_cross : Real.sqrt (Isn - Icross) = (Real.sqrt 2 - 1) * Real.sqrt (Isn - Ihom) := by
        rw [hsub_cross, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hcross_le : Icross ≤ Isn := by
        have : 0 ≤ (Real.sqrt 2 - 1) ^ 2 * (Isn - Ihom) := by positivity
        linarith [hsub_cross]
      have heq_cross : distLC l11 a Cm Isn Ihom Icross =
          distLCPrintedL712 l11 a Cm Isn Ihom Icross := by
        unfold distLC distLCPrintedL712
        rw [hsq_cross, h712_rel, hlin_rel]
        have hdiff : Icross - Ihom = (2 * Real.sqrt 2 - 2) * (Isn - Ihom) := by
          dsimp only [Icross]; ring
        rw [hdiff]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqI : Real.sqrt (Isn - Ihom) ^ 2 = Isn - Ihom := Real.sq_sqrt (le_of_lt hdI_pos)
        have hsqI_ne : Real.sqrt (Isn - Ihom) ≠ 0 := ne_of_gt hsqrt_dI_pos
        field_simp [hsqI_ne]
        nlinarith
      refine ⟨heq_cross, ?_⟩
      intro I hI1 hI2
      have hI_le : I ≤ Isn := le_trans (le_of_lt hI2) hcross_le
      rw [hrat I (le_of_lt hI1) hI_le]
      unfold distLCPrintedL712
      rw [h712_rel, hlin_rel]
      have hsq_gt : Real.sqrt (Isn - Icross) < Real.sqrt (Isn - I) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rw [hsq_cross] at hsq_gt
      have hden_gt : Real.sqrt 2 * Real.sqrt (Isn - Ihom) <
          Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I) := by linarith
      have hstep : (I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I)) <
          (I - Ihom) / (Real.sqrt 2 * Real.sqrt (Isn - Ihom)) :=
        div_lt_div_of_pos_left (by linarith) (by positivity) hden_gt
      have hrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt (l11 / (a * Cm)) *
            ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I)))
          < Real.sqrt (l11 / (a * Cm)) *
            ((I - Ihom) / (Real.sqrt 2 * Real.sqrt (Isn - Ihom))) :=
            mul_lt_mul_of_pos_left hstep hsqrtC_pos
        _ = Real.sqrt 2 * (Real.sqrt (l11 / (a * Cm)) / 2) *
            ((I - Ihom) / Real.sqrt (Isn - Ihom)) := by
            field_simp [hrt2_ne, ne_of_gt hsqrt_dI_pos]
            nlinarith
    exact ⟨h0, hsn, hderiv_hom, hrat, hmono, henv, hcross⟩
  · intro lam1 hlam
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hd0 hd1
      unfold homoclinicPeriod
      have hlog : Real.log d < 0 := Real.log_neg hd0 hd1
      have hinv : 0 < 1 / lam1 := by positivity
      nlinarith
    · intro d1 d2 hd1 h12
      unfold homoclinicPeriod
      have hlog : Real.log d1 < Real.log d2 := Real.log_lt_log hd1 h12
      have hinv : 0 < 1 / lam1 := by positivity
      nlinarith
    · intro d1 d2 hd1 hd2
      unfold homoclinicPeriod
      rw [Real.log_mul (ne_of_gt hd1) (ne_of_gt hd2)]
      ring
    · intro M
      refine ⟨Real.exp (-(lam1 * (max M 0 + 1))), Real.exp_pos _, ?_⟩
      intro d hd0 hdd
      unfold homoclinicPeriod
      have hlog : Real.log d < -(lam1 * (max M 0 + 1)) := by
        have h := Real.log_lt_log hd0 hdd
        rwa [Real.log_exp] at h
      have hlam_ne : lam1 ≠ 0 := ne_of_gt hlam
      have h1 : max M 0 + 1 < -(1 / lam1) * Real.log d := by
        have h2 : lam1 * (max M 0 + 1) < -Real.log d := by linarith
        have h3 : (1 / lam1) * (lam1 * (max M 0 + 1)) < (1 / lam1) * (-Real.log d) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
        have h4 : (1 / lam1) * (lam1 * (max M 0 + 1)) = max M 0 + 1 := by
          field_simp [hlam_ne]
        linarith
      linarith [le_max_left M 0]

/-! ### Theorem 4: Inverse Gaussian Mode Audit & HOM Mixture Unimodality -/

theorem solution_inverse_gaussian_mode_and_hom_unimodality :
    StatementInverseGaussianModeAndHOMUnimodality := by
  refine ⟨?_, ?_, ?_⟩
  · intro tlc Dlc htlc hDlc
    dsimp only
    set x := tlc * Dlc
    have hx : 0 < x := by positivity
    set r1 := Real.sqrt (1 + (9 / 16 : ℝ) * x ^ 2)
    set r2 := Real.sqrt (1 + (9 / 4 : ℝ) * x ^ 2)
    have hr1_sq : r1 ^ 2 = 1 + (9 / 16 : ℝ) * x ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_sq : r2 ^ 2 = 1 + (9 / 4 : ℝ) * x ^ 2 := Real.sq_sqrt (by positivity)
    have hr1_gt : (3 / 4 : ℝ) * x < r1 := by
      have : ((3 / 4 : ℝ) * x) ^ 2 < r1 ^ 2 := by rw [hr1_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + (9 / 16 : ℝ) * x ^ 2)]
    have hr2_gt : (3 / 2 : ℝ) * x < r2 := by
      have : ((3 / 2 : ℝ) * x) ^ 2 < r2 ^ 2 := by rw [hr2_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + (9 / 4 : ℝ) * x ^ 2)]
    have hr1_gt1 : 1 < r1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    have hr1_lt_r2 : r1 < r2 :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have htHat_eq : invGaussModeExactL770 tlc Dlc = tlc * (r1 - (3 / 4 : ℝ) * x) := by
      unfold invGaussModeExactL770
      dsimp only [r1, x]
      ring_nf
    have htL985_eq : invGaussModePrintedL985 tlc Dlc = tlc * (r2 - (3 / 2 : ℝ) * x) := by
      unfold invGaussModePrintedL985
      dsimp only [r2, x]
      ring_nf
    have htL985_pos : 0 < invGaussModePrintedL985 tlc Dlc := by
      rw [htL985_eq]; nlinarith
    have htHat_inv : invGaussModeExactL770 tlc Dlc = tlc / (r1 + (3 / 4 : ℝ) * x) := by
      rw [htHat_eq, eq_div_iff (by positivity)]
      nlinarith [hr1_sq]
    have htL985_inv : invGaussModePrintedL985 tlc Dlc = tlc / (r2 + (3 / 2 : ℝ) * x) := by
      rw [htL985_eq, eq_div_iff (by positivity)]
      nlinarith [hr2_sq]
    have htL985_lt_tHat : invGaussModePrintedL985 tlc Dlc < invGaussModeExactL770 tlc Dlc := by
      rw [htL985_inv, htHat_inv]
      exact div_lt_div_of_pos_left htlc (by positivity) (by linarith)
    have htHat_lt_tlc : invGaussModeExactL770 tlc Dlc < tlc := by
      rw [htHat_inv]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have hderiv : ∀ t : ℝ, 0 < t →
        HasDerivAt (invGaussL770 tlc Dlc)
          (invGaussL770 tlc Dlc t *
            ((-2 * t ^ 2 - 3 * tlc ^ 2 * Dlc * t + 2 * tlc ^ 2) /
              (2 * tlc ^ 2 * Dlc * t ^ 2))) t := by
      intro t ht
      have harg_pos : 0 < Real.pi * Dlc * t ^ 3 := by positivity [Real.pi_pos]
      have hden_ne : tlc ^ 2 * Dlc * t ≠ 0 := by positivity
      have hsq_ne : Real.sqrt (Real.pi * Dlc * t ^ 3) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr harg_pos)
      -- Derivative of exponent -((t - tlc)^2) / (tlc^2 * Dlc * t)
      have hnum_d : HasDerivAt (fun u : ℝ => -((u - tlc) ^ 2)) (-2 * (t - tlc)) t := by
        have h := (((hasDerivAt_id t).sub_const tlc).pow 2).neg
        refine h.congr_deriv ?_
        simp only [id_eq]
        norm_num
      have hden_d : HasDerivAt (fun u : ℝ => tlc ^ 2 * Dlc * u) (tlc ^ 2 * Dlc) t := by
        simpa using (hasDerivAt_id t).const_mul (tlc ^ 2 * Dlc)
      have hexp_arg := hnum_d.div hden_d hden_ne
      have hexp_d := hexp_arg.exp
      -- Derivative of denominator sqrt(pi * Dlc * t^3)
      have hcub_d : HasDerivAt (fun u : ℝ => Real.pi * Dlc * u ^ 3)
          (3 * Real.pi * Dlc * t ^ 2) t := by
        have h := (hasDerivAt_pow 3 t).const_mul (Real.pi * Dlc)
        refine h.congr_deriv ?_
        norm_num
        ring
      have hsqrt_d : HasDerivAt (fun u : ℝ => Real.sqrt (Real.pi * Dlc * u ^ 3))
          (3 * Real.pi * Dlc * t ^ 2 / (2 * Real.sqrt (Real.pi * Dlc * t ^ 3))) t :=
        hcub_d.sqrt (ne_of_gt harg_pos)
      have hquot := hexp_d.div hsqrt_d hsq_ne
      refine hquot.congr_deriv ?_
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have htlc_ne : tlc ≠ 0 := ne_of_gt htlc
      have hDlc_ne : Dlc ≠ 0 := ne_of_gt hDlc
      have ht_ne : t ≠ 0 := ne_of_gt ht
      unfold invGaussL770
      simp only [Pi.div_apply]
      field_simp [hsq_ne, hpi_ne, htlc_ne, hDlc_ne, ht_ne]
      rw [Real.sq_sqrt (by positivity [Real.pi_pos])]
      ring
    -- Factor numerator quadratic: -2*t^2 - 3*tlc^2*Dlc*t + 2*tlc^2 = -2*(t - tHat)*(t + tNeg)
    set tNeg := tlc * (r1 + (3 / 4 : ℝ) * x)
    have htNeg_pos : 0 < tNeg := by positivity
    have hquad_fac : ∀ t : ℝ,
        -2 * t ^ 2 - 3 * tlc ^ 2 * Dlc * t + 2 * tlc ^ 2 =
        -2 * (t - invGaussModeExactL770 tlc Dlc) * (t + tNeg) := by
      intro t
      rw [htHat_eq]
      dsimp only [tNeg, x]
      have h1 : r1 ^ 2 = 1 + (9 / 16 : ℝ) * (tlc * Dlc) ^ 2 := hr1_sq
      nlinarith
    have hpdf_pos : ∀ t : ℝ, 0 < t → 0 < invGaussL770 tlc Dlc t := by
      intro t ht
      unfold invGaussL770
      exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
    have hmode0 : HasDerivAt (invGaussL770 tlc Dlc) 0 (invGaussModeExactL770 tlc Dlc) := by
      have htHat_pos : 0 < invGaussModeExactL770 tlc Dlc := lt_trans htL985_pos htL985_lt_tHat
      have h := hderiv (invGaussModeExactL770 tlc Dlc) htHat_pos
      rw [hquad_fac] at h
      simpa using h
    have hpos_below : ∀ t : ℝ, 0 < t → t < invGaussModeExactL770 tlc Dlc →
        0 < deriv (invGaussL770 tlc Dlc) t := by
      intro t ht hlt
      rw [(hderiv t ht).deriv, hquad_fac]
      have hp := hpdf_pos t ht
      have hnum : 0 < -2 * (t - invGaussModeExactL770 tlc Dlc) * (t + tNeg) := by nlinarith
      have hden : 0 < 2 * tlc ^ 2 * Dlc * t ^ 2 := by positivity
      exact mul_pos hp (div_pos hnum hden)
    have hneg_above : ∀ t : ℝ, invGaussModeExactL770 tlc Dlc < t →
        deriv (invGaussL770 tlc Dlc) t < 0 := by
      intro t hgt
      have ht : 0 < t := lt_trans (lt_trans htL985_pos htL985_lt_tHat) hgt
      rw [(hderiv t ht).deriv, hquad_fac]
      have hp := hpdf_pos t ht
      have hnum : -2 * (t - invGaussModeExactL770 tlc Dlc) * (t + tNeg) < 0 := by nlinarith
      have hden : 0 < 2 * tlc ^ 2 * Dlc * t ^ 2 := by positivity
      exact mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos hnum hden)
    exact ⟨htL985_pos, htL985_lt_tHat, htHat_lt_tlc, hderiv, hmode0,
      hpos_below, hneg_above, hpos_below _ htL985_pos htL985_lt_tHat⟩
  · intro plc te hcont hte
    have hte_ne : te ≠ 0 := ne_of_gt hte
    have hrewrite : ∀ t : ℝ, expConvPDF plc te t =
        (Real.exp (-t / te) / te) * ∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te) := by
      intro t
      unfold expConvPDF
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => plc u * (Real.exp (-(t - u) / te) / te)) t (a := (0 : ℝ)) (b := t)
      simp only [sub_self, sub_zero] at hsub
      have hstep : (fun r : ℝ => plc (t - r) * (Real.exp (-(t - (t - r)) / te) / te)) =
          (fun r : ℝ => plc (t - r) * (Real.exp (-r / te) / te)) := by
        ext r; congr 2; ring_nf
      rw [hstep] at hsub
      rw [hsub]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      have hexp : Real.exp (-(t - u) / te) = Real.exp (-t / te) * Real.exp (u / te) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      ring
    have hcont_prod : Continuous (fun u : ℝ => plc u * Real.exp (u / te)) :=
      hcont.mul (Real.continuous_exp.comp (continuous_id.div_const te))
    have hode : ∀ t : ℝ, HasDerivAt (expConvPDF plc te) ((plc t - expConvPDF plc te t) / te) t := by
      intro t
      have hfun_eq : expConvPDF plc te =
          fun x : ℝ => (Real.exp (-x / te) / te) *
            ∫ u in (0 : ℝ)..x, plc u * Real.exp (u / te) := funext hrewrite
      rw [hfun_eq]
      have hpre : HasDerivAt (fun x : ℝ => Real.exp (-x / te) / te)
          (-(Real.exp (-t / te) / te) / te) t := by
        have hlin : HasDerivAt (fun x : ℝ => -x / te) (-1 / te) t :=
          (hasDerivAt_id t).neg.div_const te
        have h := hlin.exp.div_const te
        have hval : Real.exp (-t / te) * (-1 / te) / te = -(Real.exp (-t / te) / te) / te := by
          ring
        rwa [hval] at h
      have hint_d : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, plc u * Real.exp (u / te))
          (plc t * Real.exp (t / te)) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont_prod.intervalIntegrable 0 t)
          (hcont_prod.stronglyMeasurableAtFilter volume (nhds t))
          hcont_prod.continuousAt
      have hprod := hpre.mul hint_d
      have hcancel : Real.exp (-t / te) * Real.exp (t / te) = 1 := by
        rw [← Real.exp_add, show -t / te + t / te = 0 by ring, Real.exp_zero]
      have hval : -(Real.exp (-t / te) / te) / te *
            (∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te)) +
          Real.exp (-t / te) / te * (plc t * Real.exp (t / te)) =
          (plc t - Real.exp (-t / te) / te *
            ∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te)) / te := by
        calc -(Real.exp (-t / te) / te) / te * (∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te)) +
              Real.exp (-t / te) / te * (plc t * Real.exp (t / te))
            = -(Real.exp (-t / te) / te) / te * (∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te)) +
              (Real.exp (-t / te) * Real.exp (t / te)) * plc t / te := by ring
          _ = -(Real.exp (-t / te) / te) / te * (∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te)) +
              1 * plc t / te := by rw [hcancel]
          _ = (plc t - Real.exp (-t / te) / te *
              ∫ u in (0 : ℝ)..t, plc u * Real.exp (u / te)) / te := by ring
      rw [hval] at hprod
      exact hprod
    refine ⟨hode, ?_⟩
    intro t p' hp'
    have h := (hp'.sub (hode t)).div_const te
    rw [← (hode t).deriv] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => ?_))
    exact (hode x).deriv
  · intro plc pfp w te tlc tfp ttilde M c hw0 hw1 hte htlc hlc_fp hlc_til hM hc
      hode hcurv hplc_diff hpos_lo hmid hneg_hi hfp0 hconc htail
    have htfp_pos : 0 < tfp := lt_trans htlc hlc_fp
    have hcross : plc tfp = pfp tfp := by
      have h1 := (hode tfp htfp_pos).deriv
      rw [hfp0] at h1
      have h2 : plc tfp - pfp tfp = 0 := by
        have := congrArg (fun v => v * te) h1.symm
        simp only [zero_mul] at this
        rwa [div_mul_cancel₀ _ (ne_of_gt hte)] at this
      linarith
    have hpfp_conc : ∀ t : ℝ, tlc < t → t < tfp → deriv (deriv pfp) t < 0 := by
      intro t h1 h2
      have ht : 0 < t := lt_trans htlc h1
      rw [(hcurv t ht).deriv]
      have ⟨hm1, hm2⟩ := hmid t h1 h2
      exact div_neg_of_neg_of_pos (by linarith) hte
    have hmix_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt (isiMixturePDF w plc pfp) ((1 - w) * deriv plc t + w * deriv pfp t) t := by
      intro t ht
      unfold isiMixturePDF
      have h1 := (hplc_diff t ht).hasDerivAt.const_mul (1 - w)
      have h2 := (hode t ht).const_mul w
      rw [← (hode t ht).deriv] at h2
      exact h1.add h2
    have hconf_lo : ∀ t : ℝ, 0 < t → t < tlc → 0 < deriv (isiMixturePDF w plc pfp) t := by
      intro t ht hlt
      rw [(hmix_deriv t ht).deriv]
      have ⟨h1, h2⟩ := hpos_lo t ht hlt
      nlinarith
    have hconf_hi : ∀ t : ℝ, tfp < t → deriv (isiMixturePDF w plc pfp) t < 0 := by
      intro t hgt
      have ht : 0 < t := lt_trans htfp_pos hgt
      rw [(hmix_deriv t ht).deriv]
      have ⟨h1, h2⟩ := hneg_hi t hgt
      nlinarith
    have hstrict_anti : ∀ t1 t2 : ℝ, tlc ≤ t1 → t1 < t2 → t2 ≤ min ttilde tfp →
        deriv (isiMixturePDF w plc pfp) t2 < deriv (isiMixturePDF w plc pfp) t1 := by
      set b := min ttilde tfp
      have hmix_d2 : ∀ t : ℝ, tlc ≤ t → t ≤ b →
          HasDerivAt (deriv (isiMixturePDF w plc pfp))
            ((1 - w) * deriv (deriv plc) t + w * deriv (deriv pfp) t) t := by
        intro t ht1 ht2
        have ht : 0 < t := lt_of_lt_of_le htlc ht1
        have hEv : deriv (isiMixturePDF w plc pfp) =ᶠ[nhds t]
            fun x : ℝ => (1 - w) * deriv plc x + w * deriv pfp x := by
          have hmem : Set.Ioi (0 : ℝ) ∈ nhds t := isOpen_Ioi.mem_nhds ht
          exact Filter.eventually_of_mem hmem (fun x hx => (hmix_deriv x hx).deriv)
        have h1 := (hconc t ht1 ht2).1.const_mul (1 - w)
        have h2 := (hcurv t ht).const_mul w
        rw [← (hcurv t ht).deriv] at h2
        exact (h1.add h2).congr_of_eventuallyEq hEv
      have hcont_on : ContinuousOn (deriv (isiMixturePDF w plc pfp)) (Set.Icc tlc b) :=
        fun t ht => (hmix_d2 t ht.1 ht.2).continuousAt.continuousWithinAt
      have hneg_in : ∀ t ∈ interior (Set.Icc tlc b),
          deriv (deriv (isiMixturePDF w plc pfp)) t < 0 := by
        intro t ht
        rw [interior_Icc] at ht
        have ht1 : tlc ≤ t := le_of_lt ht.1
        have ht2 : t ≤ b := le_of_lt ht.2
        have hlt_fp : t < tfp := lt_of_lt_of_le ht.2 (min_le_right _ _)
        rw [(hmix_d2 t ht1 ht2).deriv]
        have hc1 : deriv (deriv plc) t ≤ 0 := (hconc t ht1 ht2).2
        have hc2 : deriv (deriv pfp) t < 0 := hpfp_conc t ht.1 hlt_fp
        nlinarith
      have hanti : StrictAntiOn (deriv (isiMixturePDF w plc pfp)) (Set.Icc tlc b) :=
        strictAntiOn_of_deriv_neg (convex_Icc tlc b) hcont_on hneg_in
      intro t1 t2 ht1 h12 ht2
      exact hanti ⟨ht1, le_trans (le_of_lt h12) ht2⟩ ⟨le_trans ht1 (le_of_lt h12), ht2⟩ h12
    have hlarge_te : w * M / ((1 - w) * c) < te →
        ∀ t : ℝ, ttilde ≤ t → t ≤ tfp → deriv (isiMixturePDF w plc pfp) t < 0 := by
      intro hte_big t ht1 ht2
      have ht : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le htlc hlc_til) ht1
      rw [(hmix_deriv t ht).deriv, (hode t ht).deriv]
      have ⟨hM1, hpfp0, hc1⟩ := htail t ht1 ht2
      have h1w : 0 < 1 - w := by linarith
      have hbound : w * M < (1 - w) * c * te := by
        have h := (div_lt_iff₀ (mul_pos h1w hc)).mp hte_big
        linarith
      have hfrac : w * ((plc t - pfp t) / te) ≤ w * M / te := by
        have : w * ((plc t - pfp t) / te) = w * (plc t - pfp t) / te := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hte)
      have hstrict : w * M / te < (1 - w) * c := (div_lt_iff₀ hte).mpr hbound
      nlinarith
    exact ⟨hcross, hpfp_conc, hconf_lo, hconf_hi, hstrict_anti, hlarge_te⟩

/-! ### Theorem 5: Saddle Eigenvectors, Appendix C Audit, and Hopf Uniform-Exit Lyapunov Equation -/

theorem solution_saddle_eigenvectors_and_hopf_uniform_exit :
    StatementSaddleEigenvectorsAndHopfUniformExit := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d hdisc
    dsimp only
    set E := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
    have hE2 : E ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt (le_of_lt hdisc)
    have hl1 : saddleLam1 a b c d = (a + d + E) / 2 := rfl
    have hl2 : saddleLam2 a b c d = (a + d - E) / 2 := rfl
    have htr : saddleLam1 a b c d + saddleLam2 a b c d = a + d := by
      rw [hl1, hl2]; ring
    have hdet : saddleLam1 a b c d * saddleLam2 a b c d = a * d - b * c := by
      rw [hl1, hl2]; nlinarith [hE2]
    have h2l1 : 2 * (saddleLam1 a b c d - d) = E + a - d := by
      rw [hl1]; ring
    refine ⟨htr, hdet, h2l1, ?_⟩
    intro hl1d
    have hchar1 : (saddleLam1 a b c d - a) * (saddleLam1 a b c d - d) = b * c := by
      linear_combination (saddleLam1 a b c d) * htr - hdet
    have hJr1 : (planarJac a b c d).mulVec ![1, c / (saddleLam1 a b c d - d)] =
        saddleLam1 a b c d • ![1, c / (saddleLam1 a b c d - d)] := by
      ext i
      fin_cases i
      · simp only [planarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp [hl1d]
        linarith [hchar1]
      · simp only [planarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp [hl1d]
        ring
    have hJl1 : (planarJac a b c d).transpose.mulVec ![1, b / (saddleLam1 a b c d - d)] =
        saddleLam1 a b c d • ![1, b / (saddleLam1 a b c d - d)] := by
      ext i
      fin_cases i
      · simp only [planarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp [hl1d]
        linarith [hchar1]
      · simp only [planarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp [hl1d]
        ring
    refine ⟨hJr1, hJl1, ?_⟩
    intro hl2d _ _
    have hprod_d : (saddleLam1 a b c d - d) * (saddleLam2 a b c d - d) = -(b * c) := by
      linear_combination hdet - d * htr
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    field_simp [hl1d, hl2d]
    linarith [hprod_d]
  · intro sn b taun htaun
    have hden_d : HasDerivAt (fun lam1 : ℝ => 1 + taun * lam1) taun 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul taun).const_add 1
    have hr1_d : HasDerivAt (saddleR1Comp2 sn taun) (-(taun * sn)) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) sn).div hden_d (by norm_num)
      have hval : (0 * (1 + taun * 0) - sn * taun) / (1 + taun * 0) ^ 2 = -(taun * sn) := by
        norm_num; ring
      rw [hval] at h
      exact h
    have hl1_d : HasDerivAt (saddleL1Comp2 b taun) (-(taun ^ 2 * b)) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (taun * b)).div hden_d (by norm_num)
      have hval : (0 * (1 + taun * 0) - taun * b * taun) / (1 + taun * 0) ^ 2 =
          -(taun ^ 2 * b) := by norm_num; ring
      rw [hval] at h
      exact h
    refine ⟨hr1_d, hl1_d, ?_, ?_, ?_, ?_⟩
    · intro lam1 hden
      unfold saddleR1Comp2 saddleL1Comp2
      constructor <;> (field_simp [hden]; ring)
    · intro hsn heq
      apply hsn
      have h1 : taun * (sn + 1) = 0 := by linarith
      have h2 := mul_eq_zero.mp h1
      rcases h2 with h0 | h0
      · exact absurd h0 (ne_of_gt htaun)
      · linarith
    · intro hsn
      exact ⟨by nlinarith, htaun⟩
    · intro htb heq
      apply htb
      have h1 : taun * (taun * b + 1) = 0 := by linarith
      have h2 := mul_eq_zero.mp h1
      rcases h2 with h0 | h0
      · exact absurd h0 (ne_of_gt htaun)
      · linarith
  · intro J qRe qIm alpha omega eps t hRe hIm
    dsimp only
    have hRe0 : J 0 0 * qRe 0 + J 0 1 * qRe 1 = alpha * qRe 0 - omega * qIm 0 := by
      have h := congrFun hRe 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hRe1 : J 1 0 * qRe 0 + J 1 1 * qRe 1 = alpha * qRe 1 - omega * qIm 1 := by
      have h := congrFun hRe 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hIm0 : J 0 0 * qIm 0 + J 0 1 * qIm 1 = omega * qRe 0 + alpha * qIm 0 := by
      have h := congrFun hIm 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hIm1 : J 1 0 * qIm 0 + J 1 1 * qIm 1 = omega * qRe 1 + alpha * qIm 1 := by
      have h := congrFun hIm 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hsym : (hopfSigma qRe qIm).transpose = hopfSigma qRe qIm := by
      ext i j
      simp only [hopfSigma, outer2, Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply]
      ring
    have hlyap : J * hopfSigma qRe qIm + hopfSigma qRe qIm * J.transpose =
        (2 * alpha) • hopfSigma qRe qIm := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [hopfSigma, outer2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta]
        linear_combination 2 * qRe 0 * hRe0 + 2 * qIm 0 * hIm0
      · simp only [hopfSigma, outer2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta,
          Fin.mk_one]
        linear_combination qRe 1 * hRe0 + qIm 1 * hIm0 + qRe 0 * hRe1 + qIm 0 * hIm1
      · simp only [hopfSigma, outer2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta,
          Fin.mk_one]
        linear_combination qRe 0 * hRe1 + qIm 0 * hIm1 + qRe 1 * hRe0 + qIm 1 * hIm0
      · simp only [hopfSigma, outer2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.mk_one]
        linear_combination 2 * qRe 1 * hRe1 + 2 * qIm 1 * hIm1
    have hDex : hopfDiffExact J (hopfSigma qRe qIm) = (-alpha) • hopfSigma qRe qIm := by
      unfold hopfDiffExact
      rw [hlyap, smul_smul]
      congr 1; ring
    have hOU : J * hopfSigma qRe qIm + hopfSigma qRe qIm * J.transpose +
        (2 : ℝ) • hopfDiffExact J (hopfSigma qRe qIm) = 0 := by
      rw [hlyap, hDex, smul_smul, ← add_smul]
      have : 2 * alpha + 2 * -alpha = 0 := by ring
      rw [this, zero_smul]
    have hDL : hopfDiffPrintedL1209 J (hopfSigma qRe qIm) =
        (2 : ℝ) • hopfDiffExact J (hopfSigma qRe qIm) := by
      unfold hopfDiffPrintedL1209 hopfDiffExact
      rw [smul_smul]
      have : (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
      rw [this, neg_one_smul]
    have hOU2 : J * ((2 : ℝ) • hopfSigma qRe qIm) +
        ((2 : ℝ) • hopfSigma qRe qIm) * J.transpose +
        (2 : ℝ) • hopfDiffPrintedL1209 J (hopfSigma qRe qIm) = 0 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hDL, smul_smul, hlyap, hDex, smul_smul,
        smul_smul, ← add_smul]
      have : 2 * (2 * alpha) + 2 * 2 * -alpha = 0 := by ring
      rw [this, zero_smul]
    refine ⟨hsym, hlyap, hDex, hOU, hDL, hOU2, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hopfSigma, outer2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · ext i
      fin_cases i <;>
      · simp [hopfEllipse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hcs := Real.cos_sq_add_sin_sq (omega * t)
      linear_combination eps ^ 2 * hcs

end BioProblems.HomoclinicBistableNeuronStats
