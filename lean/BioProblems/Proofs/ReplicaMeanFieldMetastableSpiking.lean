import BioProblems.Statements.ReplicaMeanFieldMetastableSpiking

/-!
# Verified Proofs: Metastable Spiking Networks in the Replica-Mean-Field (RMF) Limit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.ReplicaMeanFieldMetastableSpiking` for Yu & Taillefumier (2022),
*PLoS Comput Biol* 18(6):e1010215 (`PMC9246178`).
-/

namespace BioProblems.Proofs.ReplicaMeanFieldMetastableSpiking

open BioProblems.Statements.ReplicaMeanFieldMetastableSpiking

private lemma lambertKernel_hasDeriv (w β : ℝ) :
    HasDerivAt (lambertKernel w) ((1 - w * β) * Real.exp (-(w * β))) β := by
  unfold lambertKernel
  have h1 : HasDerivAt (fun x : ℝ => x) 1 β := hasDerivAt_id β
  have h2 : HasDerivAt (fun x : ℝ => -(w * x)) (-w) β := by
    have hm : HasDerivAt (fun x : ℝ => (-w) * x) ((-w) * 1) β := (hasDerivAt_id β).const_mul (-w)
    convert hm using 1
    · funext x; ring
    · ring
  have h3 : HasDerivAt (fun x : ℝ => x * Real.exp (-(w * x)))
      (1 * Real.exp (-(w * β)) + β * (Real.exp (-(w * β)) * (-w))) β := h1.mul h2.exp
  convert h3 using 1
  ring

private lemma lambertKernel_upper_bound (w β : ℝ) (hw : 0 < w) (hβ : 0 < β) :
    lambertKernel w β ≤ 4 / (w ^ 2 * β) := by
  unfold lambertKernel
  have hx : 0 < w * β / 2 := by positivity
  have hexp1 : 1 + w * β / 2 ≤ Real.exp (w * β / 2) := by
    linarith [Real.add_one_le_exp (w * β / 2)]
  have hsq : (w * β / 2) ^ 2 ≤ Real.exp (w * β) := by
    have h1 : (w * β / 2) ^ 2 ≤ (1 + w * β / 2) ^ 2 := by nlinarith
    have h2 : (1 + w * β / 2) ^ 2 ≤ (Real.exp (w * β / 2)) ^ 2 := by
      have hpos1 : 0 ≤ 1 + w * β / 2 := by linarith
      nlinarith
    have h3 : (Real.exp (w * β / 2)) ^ 2 = Real.exp (w * β) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    linarith
  have hwb2 : 0 < w ^ 2 * β := by positivity
  have hexp_pos : 0 < Real.exp (w * β) := Real.exp_pos (w * β)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos hwb2]
  have h4 : w ^ 2 * β ^ 2 / 4 ≤ Real.exp (w * β) := by
    have : (w * β / 2) ^ 2 = w ^ 2 * β ^ 2 / 4 := by ring
    linarith
  nlinarith

private lemma lambertKernel_tendsto_zero (w : ℝ) (hw : 0 < w) :
    Filter.Tendsto (lambertKernel w) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  have htop : Filter.Tendsto (fun β : ℝ => 4 / (w ^ 2 * β)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun β : ℝ => w ^ 2 * β) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun β : ℝ => (w ^ 2 * β)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [div_eq_mul_inv] using h2.const_mul 4
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ
    unfold lambertKernel
    exact mul_nonneg hβ (le_of_lt (Real.exp_pos _))
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact lambertKernel_upper_bound w β hw hβ

private lemma lambertKernel_strictMonoOn (w : ℝ) (hw : 0 < w) :
    StrictMonoOn (lambertKernel w) (Set.Icc 0 (1 / w)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / w)) ?_ ?_
  · exact (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(lambertKernel_hasDeriv w x).deriv]
    have h1 : 0 < 1 - w * x := by
      have : w * x < 1 := by
        have := mul_lt_mul_of_pos_left hx.2 hw
        rwa [mul_one_div_cancel (ne_of_gt hw)] at this
      linarith
    exact mul_pos h1 (Real.exp_pos _)

private lemma lambertKernel_strictAntiOn (w : ℝ) (hw : 0 < w) :
    StrictAntiOn (lambertKernel w) (Set.Ici (1 / w)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (1 / w)) ?_ ?_
  · exact (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [(lambertKernel_hasDeriv w x).deriv]
    have h1 : 1 - w * x < 0 := by
      have : 1 < w * x := by
        have := mul_lt_mul_of_pos_left hx hw
        rwa [mul_one_div_cancel (ne_of_gt hw)] at this
      linarith
    exact mul_neg_of_neg_of_pos h1 (Real.exp_pos _)

/-- Proof of Target 1: Homogeneous linear Hawkes RMF stationary rate, spectral stability
threshold, exact derivative, critical blow-up, and positive RMF intensity variance. -/
theorem solution_linear_hawkes_rmf : TargetLinearHawkesRMF := by
  refine ⟨?_, ?_, ?_⟩
  · intro h τ mu K hh hτ hK hmu hspec
    have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hden : 0 < 1 - τ * ((K : ℝ) - 1) * mu := by linarith
    have hrate_pos : 0 < hawkesRate h τ mu K := div_pos hh hden
    refine ⟨hrate_pos, ?_, ?_, ?_⟩
    · intro β
      unfold hawkesRHS hawkesRate
      have hne : 1 - τ * ((K : ℝ) - 1) * mu ≠ 0 := ne_of_gt hden
      constructor
      · intro heq
        have h1 : β * (1 - τ * ((K : ℝ) - 1) * mu) = h := by linarith
        exact (eq_div_iff hne).mpr h1
      · intro hβ
        rw [hβ]
        field_simp [hne]
        ring
    · intro hmu_pos
      refine ⟨?_, ?_⟩
      · unfold hawkesRate
        rw [lt_div_iff₀ hden]
        have hprod : 0 < τ * ((K : ℝ) - 1) * mu := by positivity
        nlinarith
      · unfold hawkesVariance
        positivity
    · unfold hawkesRate
      have hc : HasDerivAt (fun m : ℝ => 1 - τ * ((K : ℝ) - 1) * m)
          (-(τ * ((K : ℝ) - 1))) mu := by
        have h1 : HasDerivAt (fun m : ℝ => τ * ((K : ℝ) - 1) * m) (τ * ((K : ℝ) - 1)) mu := by
          simpa using (hasDerivAt_id mu).const_mul (τ * ((K : ℝ) - 1))
        simpa using h1.const_sub 1
      have hdiv : HasDerivAt (fun m : ℝ => h / (1 - τ * ((K : ℝ) - 1) * m))
          ((0 * (1 - τ * ((K : ℝ) - 1) * mu) - h * -(τ * ((K : ℝ) - 1))) /
            (1 - τ * ((K : ℝ) - 1) * mu) ^ 2) mu :=
        (hasDerivAt_const mu h).div hc (ne_of_gt hden)
      convert hdiv using 1
      ring
  · intro h τ mu K hh hτ hK hmu hspec β hβ heq
    unfold hawkesRHS at heq
    nlinarith
  · intro h τ K hh hτ hK
    dsimp only
    have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hcpos : 0 < τ * ((K : ℝ) - 1) := mul_pos hτ hKm1
    set c : ℝ := τ * ((K : ℝ) - 1)
    set muCrit : ℝ := 1 / c
    have hden_tendsto : Filter.Tendsto (fun m : ℝ => 1 - c * m)
        (nhdsWithin muCrit (Set.Iio muCrit)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun m : ℝ => 1 - c * m) :=
          continuous_const.sub (continuous_const.mul continuous_id)
        have hval : 1 - c * muCrit = 0 := by
          dsimp only [muCrit]
          field_simp [ne_of_gt hcpos]
          ring
        rw [← hval]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with m hm
        change 0 < 1 - c * m
        have hlt : c * m < c * muCrit := mul_lt_mul_of_pos_left hm hcpos
        have hcm : c * muCrit = 1 := mul_one_div_cancel (ne_of_gt hcpos)
        linarith
    have hinv : Filter.Tendsto (fun m : ℝ => (1 - c * m)⁻¹)
        (nhdsWithin muCrit (Set.Iio muCrit)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_tendsto
    have hmul := Filter.Tendsto.const_mul_atTop hh hinv
    simpa [hawkesRate, c, div_eq_mul_inv] using hmul

/-- Proof of Target 2: LER exponential intensity MGF shift identity exposing Eq. (13) erratum,
zero-input constant solution, and zero-baseline (`h = 0`) ODE solution. -/
theorem solution_ler_mgf_and_eq13_audit : TargetLERMomentGeneratingAndEq13Audit := by
  refine ⟨?_, ?_, ?_⟩
  · intro h a u x
    unfold lerIntensity
    have hmul : h * Real.exp (a * x) * Real.exp (u * x) = h * Real.exp ((u + a) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    refine ⟨hmul, ?_⟩
    rw [hmul]
    have hexp_ne : Real.exp ((u + a) * x) ≠ 0 := ne_of_gt (Real.exp_pos _)
    constructor
    · intro heq
      have h1 : (h - 1) * Real.exp ((u + a) * x) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact absurd h2 hexp_ne
    · intro hh1
      rw [hh1, one_mul]
  · intro τ h a u _ _
    unfold mgfResidual
    ring
  · intro τ a u V q hτ hu hq0 hqderiv
    refine ⟨?_, ?_⟩
    · have hd := hqderiv.div_const (q 0)
      have hEq : (τ * V u / u) * q u / q 0 = (τ * V u / u) * (q u / q 0) := by ring
      simpa only [hEq] using hd
    · unfold mgfResidual
      field_simp [hτ, hu, hq0]
      ring

/-- Proof of Target 3: Exact Lambert-W saddle-node metastability bifurcation at `h_c = 1/(e w)`
and Up/Down contrast bounds. -/
theorem solution_low_baseline_metastability_and_contrast :
    TargetLowBaselineMetastabilityAndContrast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w β _
    exact lambertKernel_hasDeriv w β
  · intro w hw
    have hwne : w ≠ 0 := ne_of_gt hw
    have hval : lambertKernel w (1 / w) = criticalBaseline w := by
      unfold lambertKernel criticalBaseline
      rw [mul_one_div_cancel hwne, Real.exp_neg]
      field_simp [hwne, ne_of_gt (Real.exp_pos 1)]
    refine ⟨hval, ?_, lambertKernel_tendsto_zero w hw⟩
    intro β _ hne
    unfold lambertKernel criticalBaseline
    have htne : w * β - 1 ≠ 0 := by
      intro h0
      apply hne
      have : w * β = 1 := by linarith
      exact (eq_div_iff hwne).mpr (by linarith)
    have hlt : w * β < Real.exp (w * β - 1) := by
      have h := Real.add_one_lt_exp htne
      linarith
    have hsub : Real.exp (w * β - 1) = Real.exp (w * β) / Real.exp 1 := Real.exp_sub (w * β) 1
    rw [hsub] at hlt
    have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hexpwb : 0 < Real.exp (w * β) := Real.exp_pos (w * β)
    have hmul : w * β * Real.exp 1 < Real.exp (w * β) := (lt_div_iff₀ hexp1).mp hlt
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ hexpwb (mul_pos hexp1 hw)]
    linarith
  · intro w h hw hh β hβ
    have hle : lambertKernel w β ≤ criticalBaseline w := by
      by_cases hEq : β = 1 / w
      · rw [hEq]
        refine le_of_eq ?_
        unfold lambertKernel criticalBaseline
        rw [mul_one_div_cancel (ne_of_gt hw), Real.exp_neg]
        field_simp [ne_of_gt hw, ne_of_gt (Real.exp_pos 1)]
      · have htne : w * β - 1 ≠ 0 := by
          intro h0
          apply hEq
          have : w * β = 1 := by linarith
          exact (eq_div_iff (ne_of_gt hw)).mpr (by linarith)
        have hlt : w * β < Real.exp (w * β - 1) := by linarith [Real.add_one_lt_exp htne]
        rw [Real.exp_sub] at hlt
        have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
        have hexpwb : 0 < Real.exp (w * β) := Real.exp_pos (w * β)
        have hmul : w * β * Real.exp 1 < Real.exp (w * β) := (lt_div_iff₀ hexp1).mp hlt
        unfold lambertKernel criticalBaseline
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexpwb (mul_pos hexp1 hw)]
        linarith
    have hstrict : lambertKernel w β < h := lt_of_le_of_lt hle hh
    unfold lambertKernel at hstrict
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos (w * β))] at hstrict
    exact hstrict
  · intro w hw β hβ
    have hexp_pos : 0 < Real.exp (w * β) := Real.exp_pos (w * β)
    constructor
    · intro heq
      by_contra hne
      have htne : w * β - 1 ≠ 0 := by
        intro h0
        apply hne
        have : w * β = 1 := by linarith
        exact (eq_div_iff (ne_of_gt hw)).mpr (by linarith)
      have hlt : w * β < Real.exp (w * β - 1) := by linarith [Real.add_one_lt_exp htne]
      rw [Real.exp_sub] at hlt
      have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
      have hmul : w * β * Real.exp 1 < Real.exp (w * β) := (lt_div_iff₀ hexp1).mp hlt
      have hstrict : β < criticalBaseline w * Real.exp (w * β) := by
        unfold criticalBaseline
        rw [one_div_mul_eq_div, lt_div_iff₀ (mul_pos hexp1 hw)]
        linarith
      linarith
    · intro hEq
      rw [hEq]
      unfold criticalBaseline
      rw [mul_one_div_cancel (ne_of_gt hw)]
      field_simp [ne_of_gt hw, ne_of_gt (Real.exp_pos 1)]
  · intro w h hw hh0 hhcrit
    have hcont : Continuous (lambertKernel w) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    have hval0 : lambertKernel w 0 = 0 := by simp [lambertKernel]
    have hvalc : lambertKernel w (1 / w) = criticalBaseline w := by
      unfold lambertKernel criticalBaseline
      rw [mul_one_div_cancel (ne_of_gt hw), Real.exp_neg]
      field_simp [ne_of_gt hw, ne_of_gt (Real.exp_pos 1)]
    have heq_iff : ∀ β : ℝ, β = h * Real.exp (w * β) ↔ lambertKernel w β = h := by
      intro β
      unfold lambertKernel
      rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (ne_of_gt (Real.exp_pos (w * β)))]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Unique Down fixed point in (0, 1/w)
      have hle0 : (0 : ℝ) ≤ 1 / w := le_of_lt (one_div_pos.mpr hw)
      have hmem : h ∈ Set.Icc (lambertKernel w 0) (lambertKernel w (1 / w)) := by
        rw [hval0, hvalc]
        exact ⟨le_of_lt hh0, le_of_lt hhcrit⟩
      obtain ⟨βd, hβd_mem, hβd_eq⟩ := intermediate_value_Icc hle0 hcont.continuousOn hmem
      have hβd_pos : 0 < βd := by
        rcases eq_or_lt_of_le hβd_mem.1 with h0 | hpos
        · rw [← h0, hval0] at hβd_eq; linarith
        · exact hpos
      have hβd_lt : βd < 1 / w := by
        rcases eq_or_lt_of_le hβd_mem.2 with hc | hlt
        · rw [hc, hvalc] at hβd_eq; linarith
        · exact hlt
      refine ⟨βd, ⟨hβd_pos, hβd_lt, (heq_iff βd).mpr hβd_eq⟩, ?_⟩
      intro y ⟨hy0, hylt, hyeq⟩
      have hmono := lambertKernel_strictMonoOn w hw
      exact hmono.injOn ⟨le_of_lt hy0, le_of_lt hylt⟩ hβd_mem (((heq_iff y).mp hyeq).trans hβd_eq.symm)
    · -- Unique Up separatrix fixed point in (1/w, ∞)
      set M : ℝ := max (1 / w + 1) (5 / (w ^ 2 * h))
      have hM_gt : 1 / w < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hM_pos : 0 < M := lt_trans (one_div_pos.mpr hw) hM_gt
      have hM_ge : 5 / (w ^ 2 * h) ≤ M := le_max_right _ _
      have hvalM : lambertKernel w M < h := by
        have hbd := lambertKernel_upper_bound w M hw hM_pos
        have h4lt : 4 / (w ^ 2 * M) < h := by
          have hw2M : 0 < w ^ 2 * M := by positivity
          have hw2h : 0 < w ^ 2 * h := by positivity
          rw [div_lt_iff₀ hw2M]
          have h5 : 5 ≤ w ^ 2 * h * M := by
            have := (div_le_iff₀ hw2h).mp hM_ge
            linarith
          linarith
        exact lt_of_le_of_lt hbd h4lt
      have hmem : h ∈ Set.Icc (lambertKernel w M) (lambertKernel w (1 / w)) := by
        rw [hvalc]
        exact ⟨le_of_lt hvalM, le_of_lt hhcrit⟩
      obtain ⟨βu, hβu_mem, hβu_eq⟩ := intermediate_value_Icc' (le_of_lt hM_gt) hcont.continuousOn hmem
      have hβu_gt : 1 / w < βu := by
        rcases eq_or_lt_of_le hβu_mem.1 with hc | hgt
        · rw [← hc, hvalc] at hβu_eq; linarith
        · exact hgt
      refine ⟨βu, ⟨hβu_gt, (heq_iff βu).mpr hβu_eq⟩, ?_⟩
      intro y ⟨hygt, hyeq⟩
      have hanti := lambertKernel_strictAntiOn w hw
      exact hanti.injOn (le_of_lt hygt) (le_of_lt hβu_gt) (((heq_iff y).mp hyeq).trans hβu_eq.symm)
    · -- Local contraction at Down state: h * w * exp(w * βd) = w * βd < 1
      intro βd _ hβd_lt hβd_eq
      have h1 : h * w * Real.exp (w * βd) = w * (h * Real.exp (w * βd)) := by ring
      rw [h1, ← hβd_eq]
      have := mul_lt_mul_of_pos_left hβd_lt hw
      rwa [mul_one_div_cancel (ne_of_gt hw)] at this
    · -- Local expansion at Up separatrix: h * w * exp(w * βu) = w * βu > 1
      intro βu hβu_gt hβu_eq
      have h1 : h * w * Real.exp (w * βu) = w * (h * Real.exp (w * βu)) := by ring
      rw [h1, ← hβu_eq]
      have := mul_lt_mul_of_pos_left hβu_gt hw
      rwa [mul_one_div_cancel (ne_of_gt hw)] at this
  · intro bEu bIu bEd bId c hbEu hbIu hbEd hbId hc
    unfold contrastDelta
    have hU : 0 < bEu + bIu := add_pos hbEu hbIu
    have hD : 0 < bEd + bId := add_pos hbEd hbId
    have hS : 0 < (bEu + bIu) + (bEd + bId) := add_pos hU hD
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hS]; linarith
    · rw [div_lt_iff₀ hS]; linarith
    · rw [div_eq_zero_iff]
      constructor
      · rintro (h0 | h0)
        · linarith
        · linarith
      · intro heq; left; linarith
    · rw [div_pos_iff_of_pos_right hS]
      constructor <;> intro h <;> linarith
    · have hcne : c ≠ 0 := ne_of_gt hc
      have hSne : (bEu + bIu) + (bEd + bId) ≠ 0 := ne_of_gt hS
      have hcsne : (c * bEu + c * bIu) + (c * bEd + c * bId) ≠ 0 := by nlinarith
      field_simp [hcne, hSne, hcsne]

end BioProblems.Proofs.ReplicaMeanFieldMetastableSpiking
