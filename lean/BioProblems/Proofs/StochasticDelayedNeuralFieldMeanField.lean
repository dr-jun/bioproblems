import BioProblems.Statements.StochasticDelayedNeuralFieldMeanField

/-!
# Verified Proofs: Stochastic Delayed Firing-Rate Neural Fields Mean-Field Equations

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.StochasticDelayedNeuralFieldMeanField` for
Jonathan Touboul (2011/2012), `arXiv:1108.2407`, *Physica D* 241(15):1223–1244.
-/

namespace BioProblems.Proofs.StochasticDelayedNeuralFieldMeanField

open BioProblems.Statements.StochasticDelayedNeuralFieldMeanField
open Filter Topology

private lemma denom_pos (g v : ℝ) (hv : 0 ≤ v) :
    0 < 2 * Real.pi * (1 + g ^ 2 * v) := by
  have h1 : 0 < 1 + g ^ 2 * v := by nlinarith [sq_nonneg g]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) h1

private lemma effectiveGain_pos (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v) :
    0 < effectiveGain g v := by
  unfold effectiveGain
  exact div_pos hg (Real.sqrt_pos.mpr (denom_pos g v hv))

private lemma effectiveGain_sq (g v : ℝ) (hv : 0 ≤ v) :
    (effectiveGain g v) ^ 2 = g ^ 2 / (2 * Real.pi * (1 + g ^ 2 * v)) := by
  unfold effectiveGain
  rw [div_pow, Real.sq_sqrt (le_of_lt (denom_pos g v hv))]

/-- Polar representation of `a + b i` for `a > 0`: `a + b i = √(a² + b²) · exp(i arctan(b/a))`. -/
private lemma complex_polar_of_re_pos (a b : ℝ) (ha : 0 < a) :
    ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ) *
        Complex.exp (((Real.arctan (b / a) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hrad_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith
  have h1_pos : 0 < 1 + (b / a) ^ 2 := by positivity
  have hsqrt_rel : Real.sqrt (a ^ 2 + b ^ 2) = a * Real.sqrt (1 + (b / a) ^ 2) := by
    have hsq : (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = (a * Real.sqrt (1 + (b / a) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hrad_pos), mul_pow, Real.sq_sqrt (le_of_lt h1_pos)]
      field_simp [ha_ne]
    nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2), mul_nonneg (le_of_lt ha) (Real.sqrt_nonneg (1 + (b / a) ^ 2))]
  have hcos_mul : Real.sqrt (a ^ 2 + b ^ 2) * (Real.sqrt (1 + (b / a) ^ 2))⁻¹ = a := by
    rw [hsqrt_rel]
    have hsne : Real.sqrt (1 + (b / a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1_pos)
    field_simp [hsne]
  have hsin_mul : Real.sqrt (a ^ 2 + b ^ 2) * (b / a / Real.sqrt (1 + (b / a) ^ 2)) = b := by
    rw [hsqrt_rel]
    have hsne : Real.sqrt (1 + (b / a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1_pos)
    field_simp [hsne, ha_ne]
  apply Complex.ext
  · simp [hcos_mul]
  · simp [hsin_mul]

/-- Auxiliary exponential-kernel witness lower bound at `s = 1, k = 0`. -/
private lemma expKernelModSq_one_zero_gt :
    (1 / 4 : ℝ) < expKernelModSq 1 0 := by
  unfold expKernelModSq
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv_e : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
    linarith
  have h1m : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by linarith
  have hsq : (1 / 4 : ℝ) < (1 - Real.exp (-1)) ^ 2 := by nlinarith
  have hsimp : (1 - Real.exp (-1 / (1 : ℝ))) ^ 2 / ((1 / 1) ^ 2 + 4 * Real.pi ^ 2 * ((0 : ℤ) : ℝ) ^ 2) =
      (1 - Real.exp (-1)) ^ 2 := by norm_num
  rw [hsimp]
  exact hsq

theorem solution_one_layer_mean_field_pitchfork_and_stabilization :
    TargetOneLayerMeanFieldPitchforkAndStabilization := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ F0 F0' a b ζ
    ring
  · intro θ J g σtilde F0 Λ hθ hJ hg
    dsimp only
    set N : ℝ := σtilde ^ 2 * F0 ^ 2 + Λ ^ 2
    set v0 : ℝ := eqVariance θ σtilde F0 Λ
    have hN0 : 0 ≤ N := by positivity
    have hv0 : 0 ≤ v0 := by
      change 0 ≤ (θ / 2) * N
      exact mul_nonneg (by linarith) hN0
    have hD_pos : 0 < 2 * Real.pi * (1 + g ^ 2 * v0) := denom_pos g v0 hv0
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) := Real.sqrt_pos.mpr hD_pos
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hv0_eq : v0 = (θ / 2) * N := rfl
    have hnegθ : (-1 : ℝ) / θ = -(1 / θ) := neg_div θ 1
    have hlt_sq : oneLayerEigenvalue θ J g v0 < 0 ↔
        (θ * J * g) ^ 2 < 2 * Real.pi * (1 + g ^ 2 * v0) := by
      unfold oneLayerEigenvalue effectiveGain
      rw [hnegθ]
      constructor
      · intro h
        have h1 : J * g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) < 1 / θ := by
          have : J * (g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) < 1 / θ := by linarith
          simpa [mul_div_assoc] using this
        have h2 : θ * J * g < Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) := by
          have h1' := (div_lt_div_iff₀ hsqrt_pos hθ).mp h1
          nlinarith
        have h3 : (θ * J * g) ^ 2 < (Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) ^ 2 := by
          have hpos : 0 < θ * J * g := by positivity
          nlinarith
        rwa [Real.sq_sqrt (le_of_lt hD_pos)] at h3
      · intro h
        have h2 : θ * J * g < Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) := by
          have h3 : (θ * J * g) ^ 2 < (Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) ^ 2 := by
            rwa [Real.sq_sqrt (le_of_lt hD_pos)]
          nlinarith [hsqrt_pos]
        have h1 : J * g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) < 1 / θ := by
          rw [div_lt_div_iff₀ hsqrt_pos hθ]
          nlinarith
        have : J * (g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) < 1 / θ := by
          simpa [mul_div_assoc] using h1
        linarith
    have heq_sq : oneLayerEigenvalue θ J g v0 = 0 ↔
        (θ * J * g) ^ 2 = 2 * Real.pi * (1 + g ^ 2 * v0) := by
      unfold oneLayerEigenvalue effectiveGain
      rw [hnegθ]
      constructor
      · intro h
        have h1 : J * g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) = 1 / θ := by
          have : J * (g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) = 1 / θ := by linarith
          simpa [mul_div_assoc] using this
        have h2 : θ * J * g = Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) := by
          have h1' := (div_eq_div_iff (ne_of_gt hsqrt_pos) hθ_ne).mp h1
          linarith
        rw [h2, Real.sq_sqrt (le_of_lt hD_pos)]
      · intro h
        have h2 : θ * J * g = Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) := by
          have h3 : (θ * J * g) ^ 2 = (Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) ^ 2 := by
            rwa [Real.sq_sqrt (le_of_lt hD_pos)]
          have hpos : 0 < θ * J * g := by positivity
          nlinarith [hsqrt_pos]
        have h1 : J * g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0)) = 1 / θ := by
          rw [div_eq_div_iff (ne_of_gt hsqrt_pos) hθ_ne]
          linarith
        have : J * (g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v0))) = 1 / θ := by
          simpa [mul_div_assoc] using h1
        linarith
    have hgt_sq : 0 < oneLayerEigenvalue θ J g v0 ↔
        2 * Real.pi * (1 + g ^ 2 * v0) < (θ * J * g) ^ 2 := by
      constructor
      · intro h
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have := hlt_sq.mpr hlt; linarith
        · have := heq_sq.mpr heq; linarith
      · intro h
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have := hlt_sq.mp hlt; linarith
        · have := heq_sq.mp heq; linarith
    have hpf_diff :
        2 * Real.pi * (1 + g ^ 2 * v0) - (θ * J * g) ^ 2 =
          Real.pi * θ * g ^ 2 * (N - pitchforkNoiseThreshold θ J g) := by
      unfold pitchforkNoiseThreshold
      rw [hv0_eq]
      field_simp [hθ_ne, hg_ne, hpi_ne]
      ring
    have hfac_pos : 0 < Real.pi * θ * g ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hlt_sq]
      constructor <;> intro h <;> nlinarith [hpf_diff, hfac_pos]
    · rw [heq_sq]
      constructor
      · intro h
        have h0 : Real.pi * θ * g ^ 2 * (N - pitchforkNoiseThreshold θ J g) = 0 := by linarith [hpf_diff]
        have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hfac_pos)
        linarith
      · intro h
        rw [h, sub_self, mul_zero] at hpf_diff
        linarith
    · rw [hgt_sq]
      constructor <;> intro h <;> nlinarith [hpf_diff, hfac_pos]
    · intro hden
      have hden_pos : 0 < θ ^ 2 * J ^ 2 - 2 * Real.pi * v0 := by linarith
      rw [hlt_sq]
      have hrew : (θ * J * g) ^ 2 < 2 * Real.pi * (1 + g ^ 2 * v0) ↔
          g ^ 2 * (θ ^ 2 * J ^ 2 - 2 * Real.pi * v0) < 2 * Real.pi := by
        constructor <;> intro h <;> nlinarith
      rw [hrew, ← lt_div_iff₀ hden_pos]
      have hq_pos : 0 < 2 * Real.pi / (θ ^ 2 * J ^ 2 - 2 * Real.pi * v0) :=
        div_pos (by positivity) hden_pos
      constructor
      · intro h
        have hsq : g ^ 2 < (Real.sqrt (2 * Real.pi / (θ ^ 2 * J ^ 2 - 2 * Real.pi * v0))) ^ 2 := by
          rwa [Real.sq_sqrt (le_of_lt hq_pos)]
        nlinarith [Real.sqrt_pos.mpr hq_pos]
      · intro h
        have hsq : g ^ 2 < (Real.sqrt (2 * Real.pi / (θ ^ 2 * J ^ 2 - 2 * Real.pi * v0))) ^ 2 := by
          nlinarith [Real.sqrt_pos.mpr hq_pos]
        rwa [Real.sq_sqrt (le_of_lt hq_pos)] at hsq
    · intro hle
      rw [hlt_sq]
      have hmul : g ^ 2 * (θ ^ 2 * J ^ 2 - 2 * Real.pi * v0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) (by linarith)
      nlinarith [Real.pi_pos]
  · intro θ g aM hθ hg
    have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
    have h2pi : 0 < 2 * Real.pi := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v1 v2 hv1 hlt
      unfold effectiveGain
      have hd1 : 0 < 2 * Real.pi * (1 + g ^ 2 * v1) := denom_pos g v1 hv1
      have hd12 : 2 * Real.pi * (1 + g ^ 2 * v1) < 2 * Real.pi * (1 + g ^ 2 * v2) :=
        mul_lt_mul_of_pos_left (by nlinarith) h2pi
      exact div_lt_div_of_pos_left hg (Real.sqrt_pos.mpr hd1) (Real.sqrt_lt_sqrt (le_of_lt hd1) hd12)
    · intro v hv
      refine ⟨effectiveGain_pos g v hg hv, ?_⟩
      unfold effectiveGain
      have hle : 2 * Real.pi ≤ 2 * Real.pi * (1 + g ^ 2 * v) := by
        have h1 : 1 ≤ 1 + g ^ 2 * v := by nlinarith
        simpa using mul_le_mul_of_nonneg_left h1 (le_of_lt h2pi)
      exact div_le_div_of_nonneg_left (le_of_lt hg) (Real.sqrt_pos.mpr h2pi) (Real.sqrt_le_sqrt hle)
    · intro hstab v hv
      unfold oneLayerEigenvalue
      have hle : effectiveGain g v ≤ g / Real.sqrt (2 * Real.pi) := by
        unfold effectiveGain
        have h1 : 2 * Real.pi ≤ 2 * Real.pi * (1 + g ^ 2 * v) := by
          have : 1 ≤ 1 + g ^ 2 * v := by nlinarith
          simpa using mul_le_mul_of_nonneg_left this (le_of_lt h2pi)
        exact div_le_div_of_nonneg_left (le_of_lt hg) (Real.sqrt_pos.mpr h2pi) (Real.sqrt_le_sqrt h1)
      have hpos : 0 < effectiveGain g v := effectiveGain_pos g v hg hv
      rcases le_or_gt aM 0 with ha | ha
      · have : aM * effectiveGain g v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hpos)
        have h1 : (-1 : ℝ) / θ < 0 := div_neg_of_neg_of_pos (by norm_num) hθ
        linarith
      · have : aM * effectiveGain g v ≤ aM * (g / Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt ha)
        have hrew : aM * (g / Real.sqrt (2 * Real.pi)) = aM * g / Real.sqrt (2 * Real.pi) := by ring
        linarith
    · intro haM v hv hvcrit
      unfold oneLayerEigenvalue effectiveGain
      have hD : 0 < 2 * Real.pi * (1 + g ^ 2 * v) := denom_pos g v hv
      have hsqrt : 0 < Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v)) := Real.sqrt_pos.mpr hD
      have hsq : (θ * aM * g) ^ 2 < 2 * Real.pi * (1 + g ^ 2 * v) := by
        have h1 : θ ^ 2 * aM ^ 2 / (2 * Real.pi) < v + 1 / g ^ 2 := by linarith
        have h2 : θ ^ 2 * aM ^ 2 < 2 * Real.pi * (v + 1 / g ^ 2) := by
          linarith [(div_lt_iff₀ h2pi).mp h1]
        have h3 : g ^ 2 * (v + 1 / g ^ 2) = 1 + g ^ 2 * v := by
          field_simp [ne_of_gt hg]
          ring
        have h4 : g ^ 2 * (θ ^ 2 * aM ^ 2) < g ^ 2 * (2 * Real.pi * (v + 1 / g ^ 2)) :=
          mul_lt_mul_of_pos_left h2 hg2
        nlinarith [h3]
      have hlt : θ * aM * g < Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v)) := by
        have hsq' : (θ * aM * g) ^ 2 < (Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v))) ^ 2 := by
          rwa [Real.sq_sqrt (le_of_lt hD)]
        nlinarith
      have hdiv : aM * g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v)) < 1 / θ := by
        rw [div_lt_div_iff₀ hsqrt hθ]
        nlinarith
      have : aM * (g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v))) < 1 / θ := by
        simpa [mul_div_assoc] using hdiv
      rw [neg_div]
      linarith
    · -- `Tendsto (fun v => -1/θ + aM * effectiveGain g v) atTop (𝓝 (-1/θ))`
      have hlin : Tendsto (fun v : ℝ => 2 * Real.pi * (1 + g ^ 2 * v)) atTop atTop := by
        have h1 : Tendsto (fun v : ℝ => g ^ 2 * v) atTop atTop :=
          Tendsto.const_mul_atTop hg2 tendsto_id
        have h2 : Tendsto (fun v : ℝ => 1 + g ^ 2 * v) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 h1
        exact Tendsto.const_mul_atTop h2pi h2
      have hsqrt_top : Tendsto (fun v : ℝ => Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v))) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b => by
          refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
          have h1 : max b 0 ≤ Real.sqrt x := by
            rw [← Real.sqrt_sq (le_max_right b 0)]
            exact Real.sqrt_le_sqrt hx
          exact le_trans (le_max_left b 0) h1).comp hlin
      have hgain : Tendsto (fun v : ℝ => effectiveGain g v) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      have hmul : Tendsto (fun v : ℝ => aM * effectiveGain g v) atTop (𝓝 (aM * 0)) :=
        hgain.const_mul aM
      have hadd := hmul.const_add (-1 / θ)
      simpa [oneLayerEigenvalue] using hadd

theorem solution_one_layer_turing_hopf_and_line383_audit :
    TargetOneLayerTuringHopfAndLine383Audit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ g s N k hθ hg hs hN
    dsimp only
    have hv0 : 0 ≤ (θ / 2) * N := mul_nonneg (by linarith) hN
    have hD_pos : 0 < 2 * Real.pi * (1 + g ^ 2 * ((θ / 2) * N)) := denom_pos g _ hv0
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hfac_pos : 0 < Real.pi * θ * g ^ 2 := by positivity
    have hsq_eq : (effectiveGain g ((θ / 2) * N)) ^ 2 * expKernelModSq s k - 1 / θ ^ 2 =
        (Real.pi * θ * g ^ 2 * (turingHopfThresholdTrue θ g s k - N)) /
          (θ ^ 2 * (2 * Real.pi * (1 + g ^ 2 * ((θ / 2) * N)))) := by
      rw [effectiveGain_sq g _ hv0]
      unfold turingHopfThresholdTrue
      field_simp [hθ_ne, hg_ne, hpi_ne, ne_of_gt hD_pos]
      ring
    have hden_pos : 0 < θ ^ 2 * (2 * Real.pi * (1 + g ^ 2 * ((θ / 2) * N))) :=
      mul_pos (sq_pos_of_pos hθ) hD_pos
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have hnn : 0 ≤ (effectiveGain g ((θ / 2) * N)) ^ 2 * expKernelModSq s k - 1 / θ ^ 2 := by linarith
        rw [hsq_eq, div_nonneg_iff] at hnn
        rcases hnn with ⟨hnum, _⟩ | ⟨_, hden⟩
        · nlinarith [hfac_pos]
        · linarith
      · intro h
        have hnum : 0 ≤ Real.pi * θ * g ^ 2 * (turingHopfThresholdTrue θ g s k - N) :=
          mul_nonneg (le_of_lt hfac_pos) (by linarith)
        have hnn : 0 ≤ (effectiveGain g ((θ / 2) * N)) ^ 2 * expKernelModSq s k - 1 / θ ^ 2 := by
          rw [hsq_eq]
          exact div_nonneg hnum (le_of_lt hden_pos)
        linarith
    · constructor
      · intro h
        have hpos : 0 < (effectiveGain g ((θ / 2) * N)) ^ 2 * expKernelModSq s k - 1 / θ ^ 2 := by linarith
        rw [hsq_eq, div_pos_iff] at hpos
        rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩
        · nlinarith [hfac_pos]
        · linarith
      · intro h
        have hnum : 0 < Real.pi * θ * g ^ 2 * (turingHopfThresholdTrue θ g s k - N) :=
          mul_pos hfac_pos (by linarith)
        have hpos : 0 < (effectiveGain g ((θ / 2) * N)) ^ 2 * expKernelModSq s k - 1 / θ ^ 2 := by
          rw [hsq_eq]
          exact div_pos hnum hden_pos
        linarith
    · unfold turingHopfThresholdTrue turingHopfThresholdPrinted
      field_simp [hθ_ne, hg_ne, hpi_ne]
  · intro θ g s N k m hθ hg hs hN hlt
    dsimp only
    have hv0 : 0 ≤ (θ / 2) * N := mul_nonneg (by linarith) hN
    set F0' : ℝ := effectiveGain g ((θ / 2) * N)
    have hF0'_pos : 0 < F0' := effectiveGain_pos g _ hg hv0
    have hD_pos : 0 < 2 * Real.pi * (1 + g ^ 2 * ((θ / 2) * N)) := denom_pos g _ hv0
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hstrict : 1 / θ ^ 2 < F0' ^ 2 * expKernelModSq s k := by
      have hsq_eq : F0' ^ 2 * expKernelModSq s k - 1 / θ ^ 2 =
          (Real.pi * θ * g ^ 2 * (turingHopfThresholdTrue θ g s k - N)) /
            (θ ^ 2 * (2 * Real.pi * (1 + g ^ 2 * ((θ / 2) * N)))) := by
        change (effectiveGain g ((θ / 2) * N)) ^ 2 * expKernelModSq s k - 1 / θ ^ 2 = _
        rw [effectiveGain_sq g _ hv0]
        unfold turingHopfThresholdTrue
        field_simp [hθ_ne, hg_ne, hpi_ne, ne_of_gt hD_pos]
        ring
      have hpos : 0 < F0' ^ 2 * expKernelModSq s k - 1 / θ ^ 2 := by
        rw [hsq_eq]
        exact div_pos (mul_pos (by positivity) (by linarith)) (mul_pos (sq_pos_of_pos hθ) hD_pos)
      linarith
    set ω : ℝ := Real.sqrt (F0' ^ 2 * expKernelModSq s k - 1 / θ ^ 2)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    set τd : ℝ := (-Real.arctan (θ * ω) - Real.arctan (2 * Real.pi * (k : ℝ) * s) + 2 * Real.pi * (m : ℝ)) / ω
    refine ⟨hω_pos, ?_⟩
    set z1 : ℂ := ((1 / θ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    set z2 : ℂ := ((1 / s : ℝ) : ℂ) + ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hz2_ne : z2 ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [z2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.zero_re] at hre
      have : 0 < 1 / s := div_pos one_pos hs
      linarith
    have hz1_polar := complex_polar_of_re_pos (1 / θ) ω (div_pos one_pos hθ)
    have hz2_polar := complex_polar_of_re_pos (1 / s) (2 * Real.pi * (k : ℝ)) (div_pos one_pos hs)
    have harg1 : ω / (1 / θ) = θ * ω := by field_simp [hθ_ne]
    have harg2 : (2 * Real.pi * (k : ℝ)) / (1 / s) = 2 * Real.pi * (k : ℝ) * s := by
      field_simp [hs_ne]
    rw [harg1] at hz1_polar
    rw [harg2] at hz2_polar
    have h1me_pos : 0 < 1 - Real.exp (-1 / s) := by
      have : Real.exp (-1 / s) < 1 := by
        rw [Real.exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (by norm_num) hs
      linarith
    have hmod_prod :
        Real.sqrt ((1 / θ) ^ 2 + ω ^ 2) * Real.sqrt ((1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2) =
          F0' * (1 - Real.exp (-1 / s)) := by
      have hlhs_nn : 0 ≤ Real.sqrt ((1 / θ) ^ 2 + ω ^ 2) *
          Real.sqrt ((1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2) := by positivity
      have hrhs_nn : 0 ≤ F0' * (1 - Real.exp (-1 / s)) := mul_nonneg (le_of_lt hF0'_pos) (le_of_lt h1me_pos)
      have hsq : (Real.sqrt ((1 / θ) ^ 2 + ω ^ 2) *
          Real.sqrt ((1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2)) ^ 2 =
          (F0' * (1 - Real.exp (-1 / s))) ^ 2 := by
        have hs1 : (Real.sqrt ((1 / θ) ^ 2 + ω ^ 2)) ^ 2 = (1 / θ) ^ 2 + ω ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hs2 : (Real.sqrt ((1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2)) ^ 2 =
            (1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2 := Real.sq_sqrt (by positivity)
        have hωsq : ω ^ 2 = F0' ^ 2 * expKernelModSq s k - 1 / θ ^ 2 :=
          Real.sq_sqrt (by linarith)
        rw [mul_pow, hs1, hs2, hωsq]
        unfold expKernelModSq
        have hd_pos : 0 < (1 / s) ^ 2 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
        have hden_eq : (1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2 =
            (1 / s) ^ 2 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by ring
        rw [hden_eq]
        field_simp [hθ_ne, ne_of_gt hd_pos]
        ring
      nlinarith
    have hexp_eq :
        Complex.exp (-Complex.I * (ω : ℂ) * (τd : ℂ)) =
          Complex.exp (((Real.arctan (θ * ω) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((Real.arctan (2 * Real.pi * (k : ℝ) * s) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have hωτ : ω * τd = -Real.arctan (θ * ω) - Real.arctan (2 * Real.pi * (k : ℝ) * s) +
          2 * Real.pi * (m : ℝ) := by
        change ω * ((-Real.arctan (θ * ω) - Real.arctan (2 * Real.pi * (k : ℝ) * s) +
          2 * Real.pi * (m : ℝ)) / ω) = _
        field_simp [hω_ne]
      have hcex : -Complex.I * (ω : ℂ) * (τd : ℂ) =
          (((Real.arctan (θ * ω) : ℝ) : ℂ) * Complex.I +
            ((Real.arctan (2 * Real.pi * (k : ℝ) * s) : ℝ) : ℂ) * Complex.I) +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : -Complex.I * (ω : ℂ) * (τd : ℂ) = -(((ω * τd : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, hωτ]
        push_cast
        ring
      rw [hcex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hprod : z1 * z2 =
        (F0' : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (τd : ℂ)) * ((1 - Real.exp (-1 / s) : ℝ) : ℂ)) := by
      calc z1 * z2
          = (((Real.sqrt ((1 / θ) ^ 2 + ω ^ 2) *
                Real.sqrt ((1 / s) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2) : ℝ) : ℂ)) *
              (Complex.exp (((Real.arctan (θ * ω) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((Real.arctan (2 * Real.pi * (k : ℝ) * s) : ℝ) : ℂ) * Complex.I)) := by
            dsimp only [z1, z2]; rw [hz1_polar, hz2_polar]; push_cast; ring
        _ = (((F0' * (1 - Real.exp (-1 / s)) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (ω : ℂ) * (τd : ℂ)) := by
            rw [hmod_prod, ← hexp_eq]
        _ = (F0' : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (τd : ℂ)) * ((1 - Real.exp (-1 / s) : ℝ) : ℂ)) := by
            push_cast; ring
    have hdiv_eq : z1 =
        (F0' : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (τd : ℂ)) * ((1 - Real.exp (-1 / s) : ℝ) : ℂ)) / z2 :=
      (eq_div_iff hz2_ne).mpr hprod
    have hz1_form : ((1 / θ : ℂ) + Complex.I * (ω : ℂ)) = z1 := by
      simp only [z1]; push_cast; ring
    have hz2_form : ((1 / s : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I) = z2 := by
      simp only [z2]; push_cast; ring
    rw [hz1_form, hz2_form]
    simpa using hdiv_eq
  · dsimp only
    have hC : (1 / 4 : ℝ) < expKernelModSq 1 0 := expKernelModSq_one_zero_gt
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hΛp1_pos : 0 < turingHopfThresholdPrinted 1 10 1 0 := by
      unfold turingHopfThresholdPrinted
      have h1 : (1 / 4 : ℝ) / (2 * 3.15) < expKernelModSq 1 0 / (2 * Real.pi) := by
        have ha : (1 / 4 : ℝ) / (2 * 3.15) < (1 / 4 : ℝ) / (2 * Real.pi) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
        have hb : (1 / 4 : ℝ) / (2 * Real.pi) < expKernelModSq 1 0 / (2 * Real.pi) :=
          div_lt_div_of_pos_right hC (by positivity)
        linarith
      have hrew : (1 : ℝ) ^ 2 / (2 * Real.pi) * expKernelModSq 1 0 = expKernelModSq 1 0 / (2 * Real.pi) := by ring
      rw [hrew]
      linarith
    have hN1_nn : 0 ≤ (3 / 2 : ℝ) * turingHopfThresholdPrinted 1 10 1 0 := by linarith
    have htrue1 : turingHopfThresholdTrue 1 10 1 0 = 2 * turingHopfThresholdPrinted 1 10 1 0 := by
      unfold turingHopfThresholdTrue turingHopfThresholdPrinted
      field_simp [ne_of_gt hpi0]
    refine ⟨hΛp1_pos, hN1_nn, by linarith, ?_⟩
    set N1 := (3 / 2 : ℝ) * turingHopfThresholdPrinted 1 10 1 0
    have hv1 : 0 ≤ (1 / 2 : ℝ) * N1 := by linarith
    have hD1 : 0 < 2 * Real.pi * (1 + (10 : ℝ) ^ 2 * ((1 / 2) * N1)) := denom_pos 10 _ hv1
    rw [effectiveGain_sq 10 _ hv1]
    have hdiff : (10 : ℝ) ^ 2 / (2 * Real.pi * (1 + 10 ^ 2 * (1 / 2 * N1))) * expKernelModSq 1 0 - 1 / 1 ^ 2 =
        (Real.pi * 100 * (turingHopfThresholdTrue 1 10 1 0 - N1)) /
          (2 * Real.pi * (1 + 10 ^ 2 * (1 / 2 * N1))) := by
      unfold turingHopfThresholdTrue
      field_simp [ne_of_gt hpi0, ne_of_gt hD1]
      ring
    have hN1_lt : 0 < turingHopfThresholdTrue 1 10 1 0 - N1 := by
      change 0 < turingHopfThresholdTrue 1 10 1 0 - (3 / 2 : ℝ) * turingHopfThresholdPrinted 1 10 1 0
      linarith [htrue1]
    have hpos : 0 < (10 : ℝ) ^ 2 / (2 * Real.pi * (1 + 10 ^ 2 * (1 / 2 * N1))) * expKernelModSq 1 0 - 1 / 1 ^ 2 := by
      rw [hdiff]
      exact div_pos (mul_pos (by positivity) hN1_lt) hD1
    linarith
  · dsimp only
    have hC : (1 / 4 : ℝ) < expKernelModSq 1 0 := expKernelModSq_one_zero_gt
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hΛp4_pos : 0 < turingHopfThresholdPrinted 4 10 1 0 := by
      unfold turingHopfThresholdPrinted
      have h1 : (1 / 4 : ℝ) / (2 * 3.15) < expKernelModSq 1 0 / (2 * Real.pi) := by
        have ha : (1 / 4 : ℝ) / (2 * 3.15) < (1 / 4 : ℝ) / (2 * Real.pi) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
        have hb : (1 / 4 : ℝ) / (2 * Real.pi) < expKernelModSq 1 0 / (2 * Real.pi) :=
          div_lt_div_of_pos_right hC (by positivity)
        linarith
      have hrew : (4 : ℝ) ^ 2 / (2 * Real.pi) * expKernelModSq 1 0 = 16 * (expKernelModSq 1 0 / (2 * Real.pi)) := by ring
      rw [hrew]
      linarith
    have hN4_nn : 0 ≤ (3 / 4 : ℝ) * turingHopfThresholdPrinted 4 10 1 0 := by linarith
    have htrue4 : turingHopfThresholdTrue 4 10 1 0 = (1 / 2 : ℝ) * turingHopfThresholdPrinted 4 10 1 0 := by
      unfold turingHopfThresholdTrue turingHopfThresholdPrinted
      field_simp [ne_of_gt hpi0]
      ring
    refine ⟨hΛp4_pos, hN4_nn, by linarith, ?_⟩
    set N4 := (3 / 4 : ℝ) * turingHopfThresholdPrinted 4 10 1 0
    have hv4 : 0 ≤ (4 / 2 : ℝ) * N4 := by linarith
    have hD4 : 0 < 2 * Real.pi * (1 + (10 : ℝ) ^ 2 * ((4 / 2) * N4)) := denom_pos 10 _ hv4
    rw [effectiveGain_sq 10 _ hv4]
    have hdiff : 1 / (4 : ℝ) ^ 2 - (10 : ℝ) ^ 2 / (2 * Real.pi * (1 + 10 ^ 2 * (4 / 2 * N4))) * expKernelModSq 1 0 =
        (Real.pi * 4 * 100 * (N4 - turingHopfThresholdTrue 4 10 1 0)) /
          (16 * (2 * Real.pi * (1 + 10 ^ 2 * (4 / 2 * N4)))) := by
      unfold turingHopfThresholdTrue
      field_simp [ne_of_gt hpi0, ne_of_gt hD4]
      ring
    have hN4_gt : 0 < N4 - turingHopfThresholdTrue 4 10 1 0 := by
      change 0 < (3 / 4 : ℝ) * turingHopfThresholdPrinted 4 10 1 0 - turingHopfThresholdTrue 4 10 1 0
      linarith [htrue4]
    have hpos : 0 < 1 / (4 : ℝ) ^ 2 - (10 : ℝ) ^ 2 / (2 * Real.pi * (1 + 10 ^ 2 * (4 / 2 * N4))) * expKernelModSq 1 0 := by
      rw [hdiff]
      exact div_pos (mul_pos (by positivity) hN4_gt) (mul_pos (by norm_num) hD4)
    linarith

private lemma norm_one_add_sgn_I (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖(1 : ℂ) + (sgn : ℂ) * Complex.I‖ = Real.sqrt 2 := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
  have : 1 + sgn * sgn = 2 := by nlinarith [hsgn2]
  rw [this]

theorem solution_network1_hopf_cascade_and_lambert_audit :
    TargetNetworkIHopfCascadeAndLambertAudit := by
  refine ⟨⟨by norm_num, by norm_num, fun ζ τ F0' => by
    linear_combination (F0' ^ 2 * Complex.exp (-ζ * τ) ^ 2) * Complex.I_sq⟩, ?_, ?_, ?_, ?_⟩
  · -- Delay-independent stability for `Λ² > 2(1/π - 1/g²)`
    intro g Λ τ sgn ζ hg hΛ hτ hsgn hcrit hchar
    have hv : 0 ≤ Λ ^ 2 / 2 := by positivity
    have hD_pos : 0 < 2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2)) := denom_pos g _ hv
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hgain_pos : 0 < net1Gain g Λ := effectiveGain_pos g _ hg hv
    have h2gain_lt1 : 2 * (net1Gain g Λ) ^ 2 < 1 := by
      unfold net1Gain
      rw [effectiveGain_sq g _ hv]
      have hdiff : 1 - 2 * (g ^ 2 / (2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2)))) =
          (Real.pi * g ^ 2 * (Λ ^ 2 - net1LambdaStarSq g)) /
            (2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2))) := by
        unfold net1LambdaStarSq
        field_simp [hg_ne, hpi_ne, ne_of_gt hD_pos]
        ring
      have hpos : 0 < 1 - 2 * (g ^ 2 / (2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2)))) := by
        rw [hdiff]
        exact div_pos (mul_pos (by positivity) (by linarith)) hD_pos
      linarith
    have hsqrt2_lt1 : net1Gain g Λ * Real.sqrt 2 < 1 := by
      have hsq : (net1Gain g Λ * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      have hnn : 0 ≤ net1Gain g Λ * Real.sqrt 2 := by positivity
      nlinarith
    by_contra hre_ge
    push Not at hre_ge
    have heq : ζ + 1 =
        (net1Gain g Λ : ℂ) * Complex.exp (-ζ * (τ : ℂ)) * (1 + (sgn : ℂ) * Complex.I) := by
      linear_combination -hchar
    have hlhs : 1 ≤ ‖ζ + 1‖ := by
      have h1 : (ζ + 1).re ≤ ‖ζ + 1‖ := Complex.re_le_norm (ζ + 1)
      have h2 : (ζ + 1).re = ζ.re + 1 := by simp
      linarith
    have hrhs_norm : ‖(net1Gain g Λ : ℂ) * Complex.exp (-ζ * (τ : ℂ)) * (1 + (sgn : ℂ) * Complex.I)‖ =
        net1Gain g Λ * Real.exp (-ζ.re * τ) * Real.sqrt 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hgain_pos),
        Complex.norm_exp, norm_one_add_sgn_I sgn hsgn]
      congr 2
      simp
    have hexp_le1 : Real.exp (-ζ.re * τ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hrhs_lt1 : ‖(net1Gain g Λ : ℂ) * Complex.exp (-ζ * (τ : ℂ)) * (1 + (sgn : ℂ) * Complex.I)‖ < 1 := by
      rw [hrhs_norm]
      have : net1Gain g Λ * Real.exp (-ζ.re * τ) * Real.sqrt 2 ≤ net1Gain g Λ * 1 * Real.sqrt 2 := by
        have : 0 ≤ net1Gain g Λ * Real.sqrt 2 := by positivity
        nlinarith
      linarith
    rw [heq] at hlhs
    linarith
  · -- Exact complex Hopf cascade for `Λ² < 2(1/π - 1/g²)`
    intro g Λ sgn k hg hΛ hsgn hlt
    dsimp only
    have hv : 0 ≤ Λ ^ 2 / 2 := by positivity
    have hD_pos : 0 < 2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2)) := denom_pos g _ hv
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hgain_pos : 0 < net1Gain g Λ := effectiveGain_pos g _ hg hv
    have hω_arg_eq : g ^ 2 / (Real.pi * (1 + g ^ 2 * Λ ^ 2 / 2)) - 1 =
        2 * (net1Gain g Λ) ^ 2 - 1 := by
      unfold net1Gain
      rw [effectiveGain_sq g _ hv]
      have h1 : 1 + g ^ 2 * Λ ^ 2 / 2 = 1 + g ^ 2 * (Λ ^ 2 / 2) := by ring
      rw [h1]
      field_simp [hpi_ne, ne_of_gt hD_pos]
    have hω_arg_pos : 0 < g ^ 2 / (Real.pi * (1 + g ^ 2 * Λ ^ 2 / 2)) - 1 := by
      rw [hω_arg_eq]
      unfold net1Gain
      rw [effectiveGain_sq g _ hv]
      have hdiff : 2 * (g ^ 2 / (2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2)))) - 1 =
          (Real.pi * g ^ 2 * (net1LambdaStarSq g - Λ ^ 2)) /
            (2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2))) := by
        unfold net1LambdaStarSq
        field_simp [hg_ne, hpi_ne, ne_of_gt hD_pos]
        ring
      rw [hdiff]
      exact div_pos (mul_pos (by positivity) (by linarith)) hD_pos
    set ω : ℝ := Real.sqrt (g ^ 2 / (Real.pi * (1 + g ^ 2 * Λ ^ 2 / 2)) - 1)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hω_arg_pos
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    set τ : ℝ := (-Real.arctan ω + sgn * (Real.pi / 4) + 2 * (k : ℝ) * Real.pi) / ω
    refine ⟨hω_pos, ?_⟩
    have hmod_eq : Real.sqrt (1 ^ 2 + ω ^ 2) = net1Gain g Λ * Real.sqrt 2 := by
      have hsq : (Real.sqrt (1 ^ 2 + ω ^ 2)) ^ 2 = (net1Gain g Λ * Real.sqrt 2) ^ 2 := by
        have hs1 : (Real.sqrt (1 ^ 2 + ω ^ 2)) ^ 2 = 1 ^ 2 + ω ^ 2 := Real.sq_sqrt (by positivity)
        have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hω2 : ω ^ 2 = 2 * (net1Gain g Λ) ^ 2 - 1 := by
          change (Real.sqrt (g ^ 2 / (Real.pi * (1 + g ^ 2 * Λ ^ 2 / 2)) - 1)) ^ 2 = _
          rw [Real.sq_sqrt (le_of_lt hω_arg_pos), hω_arg_eq]
        rw [hs1, mul_pow, hs2, hω2]
        ring
      nlinarith [Real.sqrt_nonneg (1 ^ 2 + ω ^ 2), mul_nonneg (le_of_lt hgain_pos) (Real.sqrt_nonneg 2)]
    have hz1 : (1 : ℂ) + (ω : ℂ) * Complex.I =
        ((Real.sqrt (1 ^ 2 + ω ^ 2) : ℝ) : ℂ) *
          Complex.exp (((Real.arctan ω : ℝ) : ℂ) * Complex.I) := by
      have h := complex_polar_of_re_pos 1 ω one_pos
      simpa using h
    have hz2 : (1 : ℂ) + (sgn : ℂ) * Complex.I =
        ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (((sgn * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      have h := complex_polar_of_re_pos 1 sgn one_pos
      have hs2 : (1 : ℝ) ^ 2 + sgn ^ 2 = 2 := by rcases hsgn with rfl | rfl <;> norm_num
      have harc : Real.arctan (sgn / 1) = sgn * (Real.pi / 4) := by
        rcases hsgn with rfl | rfl
        · simp [Real.arctan_one]
        · simp [Real.arctan_neg, Real.arctan_one]
      rw [hs2, harc] at h
      simpa using h
    have hexp_eq :
        Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
            Complex.exp (((sgn * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.arctan ω : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have hωτ : ω * τ = -Real.arctan ω + sgn * (Real.pi / 4) + 2 * (k : ℝ) * Real.pi := by
        change ω * ((-Real.arctan ω + sgn * (Real.pi / 4) + 2 * (k : ℝ) * Real.pi) / ω) = _
        field_simp [hω_ne]
      have hcex : -Complex.I * (ω : ℂ) * (τ : ℂ) + ((sgn * (Real.pi / 4) : ℝ) : ℂ) * Complex.I =
          ((Real.arctan ω : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : -Complex.I * (ω : ℂ) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, hωτ]
        push_cast
        ring
      rw [hcex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hmain : (net1Gain g Λ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
        (1 + (sgn : ℂ) * Complex.I) = Complex.I * (ω : ℂ) + 1 := by
      calc (net1Gain g Λ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
            (1 + (sgn : ℂ) * Complex.I)
          = ((net1Gain g Λ * Real.sqrt 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
                Complex.exp (((sgn * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)) := by
            rw [hz2]; push_cast; ring
        _ = ((Real.sqrt (1 ^ 2 + ω ^ 2) : ℝ) : ℂ) *
              Complex.exp (((Real.arctan ω : ℝ) : ℂ) * Complex.I) := by
            rw [← hmod_eq, hexp_eq]
        _ = (1 : ℂ) + (ω : ℂ) * Complex.I := hz1.symm
        _ = Complex.I * (ω : ℂ) + 1 := by ring
    rw [hmain]
    ring
  · -- `‖net1LambertArg g Λ τ sgn‖ → 0` as `Λ → +∞`
    intro g τ sgn hg hτ hsgn
    have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hnorm_eq : ∀ Λ : ℝ, 0 ≤ Λ →
        ‖net1LambertArg g Λ τ sgn‖ = net1Gain g Λ * (τ * Real.exp τ * Real.sqrt 2) := by
      intro Λ _hΛ
      unfold net1LambertArg
      rw [norm_mul, Complex.norm_real, norm_one_add_sgn_I sgn hsgn]
      have hpos : 0 < net1Gain g Λ * τ * Real.exp τ :=
        mul_pos (mul_pos (effectiveGain_pos g _ hg (by positivity)) hτ) (Real.exp_pos τ)
      rw [Real.norm_of_nonneg (le_of_lt hpos)]
      ring
    have hsq_top : Tendsto (fun Λ : ℝ => Λ ^ 2 / 2) atTop atTop := by
      have h1 : Tendsto (fun Λ : ℝ => Λ ^ 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b =>
          ⟨max b 1, fun x hx => by nlinarith [le_max_left b 1, le_max_right b 1]⟩
      exact Tendsto.atTop_div_const (by norm_num) h1
    have hden_top : Tendsto (fun Λ : ℝ => 2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2))) atTop atTop := by
      have h1 := Tendsto.const_mul_atTop hg2 hsq_top
      have h2 := tendsto_atTop_add_const_left atTop 1 h1
      exact Tendsto.const_mul_atTop h2pi h2
    have hsqrt_top : Tendsto (fun Λ : ℝ => Real.sqrt (2 * Real.pi * (1 + g ^ 2 * (Λ ^ 2 / 2)))) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => by
        refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
        have h1 : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact le_trans (le_max_left b 0) h1).comp hden_top
    have hgain0 : Tendsto (fun Λ : ℝ => net1Gain g Λ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hmul0 : Tendsto (fun Λ : ℝ => net1Gain g Λ * (τ * Real.exp τ * Real.sqrt 2)) atTop (𝓝 0) := by
      simpa using hgain0.mul_const (τ * Real.exp τ * Real.sqrt 2)
    refine hmul0.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
    exact (hnorm_eq Λ hΛ).symm
  · -- `‖net1LambertArg g Λ τ sgn‖ → +∞` as `τ → +∞` (refuting line 505!)
    intro g Λ sgn hg _hΛ hsgn
    have hc_pos : 0 < net1Gain g Λ * Real.sqrt 2 :=
      mul_pos (effectiveGain_pos g _ hg (by positivity)) (Real.sqrt_pos.mpr (by norm_num))
    have hlin : Tendsto (fun τ : ℝ => (net1Gain g Λ * Real.sqrt 2) * τ) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    unfold net1LambertArg
    rw [norm_mul, Complex.norm_real, norm_one_add_sgn_I sgn hsgn]
    have hnn : 0 ≤ net1Gain g Λ * τ * Real.exp τ :=
      mul_nonneg (mul_nonneg (le_of_lt (effectiveGain_pos g _ hg (by positivity))) hτ)
        (le_of_lt (Real.exp_pos τ))
    rw [Real.norm_of_nonneg hnn]
    have hexp1 : (1 : ℝ) ≤ Real.exp τ := Real.one_le_exp hτ
    have hfac : 0 ≤ net1Gain g Λ * τ * Real.sqrt 2 :=
      mul_nonneg (mul_nonneg (le_of_lt (effectiveGain_pos g _ hg (by positivity))) hτ)
        (Real.sqrt_nonneg 2)
    nlinarith

theorem solution_variance_trajectory_lower_bound_and_covariance_audit :
    TargetVarianceTrajectoryLowerBoundAndCovarianceAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Exact ODE, trajectory lower bound `v_m`, and convergence to `θ Λ² / 2`
    intro θ θm Λ Λ0 vInit hθm hθm_le hΛ0 hΛ0_le hvInit
    have hθ : 0 < θ := lt_of_lt_of_le hθm hθm_le
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      unfold varianceTrue
      have hlin : HasDerivAt (fun s : ℝ => -2 * s / θ) (-2 / θ) t := by
        have h1 : HasDerivAt (fun s : ℝ => (-2 / θ) * s) (-2 / θ) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 / θ)
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        ring
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s / θ))
          (Real.exp (-2 * t / θ) * (-2 / θ)) t := hlin.exp
      have hterm1 := hexp.mul_const vInit
      have hterm2 := ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (θ * Λ ^ 2 / 2)
      have hder : Real.exp (-2 * t / θ) * (-2 / θ) * vInit +
          θ * Λ ^ 2 / 2 * (0 - Real.exp (-2 * t / θ) * (-2 / θ)) =
          -(2 / θ) * (Real.exp (-2 * t / θ) * vInit +
            θ * Λ ^ 2 / 2 * (1 - Real.exp (-2 * t / θ))) + Λ ^ 2 := by
        field_simp [hθ_ne]
        ring
      rw [← hder]
      exact hterm1.add hterm2
    · unfold varianceTrue
      simp
    · intro t ht
      unfold varianceTrue
      have he_pos : 0 ≤ Real.exp (-2 * t / θ) := le_of_lt (Real.exp_pos _)
      have he_le1 : Real.exp (-2 * t / θ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hθ)
      have hvm_le1 : min vInit (θm * Λ0 ^ 2 / 2) ≤ vInit := min_le_left _ _
      have hvm_le2 : min vInit (θm * Λ0 ^ 2 / 2) ≤ θ * Λ ^ 2 / 2 := by
        have hΛsq : Λ0 ^ 2 ≤ Λ ^ 2 := by nlinarith
        have hprod : θm * Λ0 ^ 2 ≤ θ * Λ ^ 2 :=
          mul_le_mul hθm_le hΛsq (sq_nonneg Λ0) (le_of_lt hθ)
        exact le_trans (min_le_right _ _) (by linarith)
      nlinarith
    · -- `Tendsto (varianceTrue θ Λ vInit) atTop (𝓝 (θ * Λ² / 2))`
      have hlin : Tendsto (fun t : ℝ => -2 * t / θ) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ => (-2 / θ) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hθ) tendsto_id
        refine h1.congr fun t => by ring
      have hexp0 : Tendsto (fun t : ℝ => Real.exp (-2 * t / θ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have h1 := hexp0.mul_const vInit
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul (θ * Λ ^ 2 / 2)
      have hsum := h1.add h2
      simpa [varianceTrue] using hsum
  · -- (b) Appendix C line 819 audit: `v_true(t) < vInit` for all `t > 0` when `θ Λ² / 2 < vInit`
    intro θ Λ vInit hθ _hΛ hlt t ht
    unfold varianceTrue
    have he_lt1 : Real.exp (-2 * t / θ) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by linarith) hθ
    nlinarith
  · -- (c) Remark after Theorem 2 (lines 287–290) audit
    intro θ Λ vInit hθ hΛ hvInit
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hcoef_pos : 0 < θ * Λ ^ 2 / 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro t
      unfold covarianceDiagPrinted varianceTrue
      have h1 : Real.exp (t / θ) ^ 2 = Real.exp (2 * t / θ) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      have h2 : Real.exp (-t / θ) ^ 2 = Real.exp (-2 * t / θ) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      have h3 : Real.exp (t / θ) * Real.exp (-t / θ) = 1 := by
        rw [← Real.exp_add]
        have : t / θ + -t / θ = 0 := by ring
        rw [this, Real.exp_zero]
      have hsq : (Real.exp (t / θ) - Real.exp (-t / θ)) ^ 2 =
          Real.exp (2 * t / θ) - 2 + Real.exp (-2 * t / θ) := by
        calc (Real.exp (t / θ) - Real.exp (-t / θ)) ^ 2
            = Real.exp (t / θ) ^ 2 - 2 * (Real.exp (t / θ) * Real.exp (-t / θ)) +
                Real.exp (-t / θ) ^ 2 := by ring
          _ = Real.exp (2 * t / θ) - 2 + Real.exp (-2 * t / θ) := by rw [h1, h2, h3]; ring
      rw [hsq]
      ring
    · intro t ht
      have hdiff : covarianceDiagPrinted θ Λ vInit t - varianceTrue θ Λ vInit t =
          (θ * Λ ^ 2 / 2) * (Real.exp (t / θ) - Real.exp (-t / θ)) ^ 2 := by
        unfold covarianceDiagPrinted varianceTrue
        have h1 : Real.exp (t / θ) ^ 2 = Real.exp (2 * t / θ) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-t / θ) ^ 2 = Real.exp (-2 * t / θ) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (t / θ) * Real.exp (-t / θ) = 1 := by
          rw [← Real.exp_add]
          have : t / θ + -t / θ = 0 := by ring
          rw [this, Real.exp_zero]
        nlinarith [h1, h2, h3]
      have hlt : Real.exp (-t / θ) < Real.exp (t / θ) := by
        apply Real.exp_lt_exp.mpr
        have : 0 < t / θ := div_pos ht hθ
        rw [neg_div]
        linarith
      have hsq_pos : 0 < (Real.exp (t / θ) - Real.exp (-t / θ)) ^ 2 :=
        sq_pos_of_pos (by linarith)
      nlinarith
    · -- `covarianceDiagPrinted → +∞` as `t → +∞`
      have hlin : Tendsto (fun t : ℝ => 2 * t / θ) atTop atTop := by
        have h1 : Tendsto (fun t : ℝ => (2 / θ) * t) atTop atTop :=
          Tendsto.const_mul_atTop (div_pos (by norm_num) hθ) tendsto_id
        refine h1.congr fun t => by ring
      have hexp_top : Tendsto (fun t : ℝ => Real.exp (2 * t / θ)) atTop atTop :=
        Real.tendsto_exp_atTop.comp hlin
      have hsub : Tendsto (fun t : ℝ => Real.exp (2 * t / θ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) hexp_top
      have hterm2 : Tendsto (fun t : ℝ => (θ * Λ ^ 2 / 2) * (Real.exp (2 * t / θ) - 1)) atTop atTop :=
        Tendsto.const_mul_atTop hcoef_pos hsub
      refine tendsto_atTop_mono (fun t => ?_) hterm2
      unfold covarianceDiagPrinted
      have hnn : 0 ≤ Real.exp (-2 * t / θ) * vInit :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hvInit)
      linarith
  · -- (d) Sec. 3.1 line 346 probit-vs-erf `y`-derivative audit
    intro Φ hΦ g x y hg hy
    have h1_pos : 0 < 1 + g ^ 2 * y := by nlinarith [sq_nonneg g]
    have h1_ne : 1 + g ^ 2 * y ≠ 0 := ne_of_gt h1_pos
    have hsqrt_pos : 0 < Real.sqrt (1 + g ^ 2 * y) := Real.sqrt_pos.mpr h1_pos
    have hsqrt_ne : Real.sqrt (1 + g ^ 2 * y) ≠ 0 := ne_of_gt hsqrt_pos
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `HasDerivAt (fun v => Φ (g * x / √(1 + g² v))) (probitDerivY g x y) y`
      have hlin : HasDerivAt (fun v : ℝ => 1 + g ^ 2 * v) (g ^ 2) y := by
        simpa using ((hasDerivAt_id y).const_mul (g ^ 2)).const_add 1
      have hsqd : HasDerivAt (fun v : ℝ => Real.sqrt (1 + g ^ 2 * v))
          (g ^ 2 / (2 * Real.sqrt (1 + g ^ 2 * y))) y :=
        hlin.sqrt h1_ne
      have hinv : HasDerivAt (fun v : ℝ => (Real.sqrt (1 + g ^ 2 * v))⁻¹)
          (-(g ^ 2 / (2 * Real.sqrt (1 + g ^ 2 * y))) / (Real.sqrt (1 + g ^ 2 * y)) ^ 2) y :=
        hsqd.inv hsqrt_ne
      have harg : HasDerivAt (fun v : ℝ => g * x / Real.sqrt (1 + g ^ 2 * v))
          ((g * x) * (-(g ^ 2 / (2 * Real.sqrt (1 + g ^ 2 * y))) / (Real.sqrt (1 + g ^ 2 * y)) ^ 2)) y := by
        have h := hinv.const_mul (g * x)
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [div_eq_mul_inv]
      have hcomp := (hΦ (g * x / Real.sqrt (1 + g ^ 2 * y))).comp y harg
      have hder : Real.exp (-((g * x / Real.sqrt (1 + g ^ 2 * y)) ^ 2) / 2) / Real.sqrt (2 * Real.pi) *
          (g * x * (-(g ^ 2 / (2 * Real.sqrt (1 + g ^ 2 * y))) / (Real.sqrt (1 + g ^ 2 * y)) ^ 2)) =
          probitDerivY g x y := by
        unfold probitDerivY
        have hexp_arg : -((g * x / Real.sqrt (1 + g ^ 2 * y)) ^ 2) / 2 =
            -(g ^ 2 * x ^ 2) / (2 * (1 + g ^ 2 * y)) := by
          rw [div_pow, Real.sq_sqrt (le_of_lt h1_pos)]
          field_simp [h1_ne]
        rw [hexp_arg]
        have hsqrt3 : Real.sqrt (2 * Real.pi * (1 + g ^ 2 * y) ^ 3) =
            Real.sqrt (2 * Real.pi) * ((1 + g ^ 2 * y) * Real.sqrt (1 + g ^ 2 * y)) := by
          rw [Real.sqrt_mul (by positivity)]
          congr 1
          have hpow : (1 + g ^ 2 * y) ^ 3 = (1 + g ^ 2 * y) ^ 2 * (1 + g ^ 2 * y) := by ring
          rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt h1_pos)]
        rw [hsqrt3, Real.sq_sqrt (le_of_lt h1_pos)]
        have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [h1_ne, hsqrt_ne, h2pi_ne]
      simpa only [Function.comp_def, hder] using hcomp
    · unfold probitDerivY; ring
    · unfold printedDerivY; ring
    · -- Exact coincidence iff `x = 0 ∨ g² x² / (1 + g² y) = 3 ln 2`
      unfold probitDerivY printedDerivY
      have hsqrt2pi : Real.sqrt (2 * Real.pi * (1 + g ^ 2 * y) ^ 3) =
          Real.sqrt 2 * Real.sqrt (Real.pi * (1 + g ^ 2 * y) ^ 3) := by
        rw [show 2 * Real.pi * (1 + g ^ 2 * y) ^ 3 = 2 * (Real.pi * (1 + g ^ 2 * y) ^ 3) by ring]
        exact Real.sqrt_mul (by norm_num) _
      rw [hsqrt2pi]
      set R : ℝ := Real.sqrt (Real.pi * (1 + g ^ 2 * y) ^ 3)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos hpi_pos (pow_pos h1_pos 3))
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      set u : ℝ := g ^ 2 * x ^ 2 / (1 + g ^ 2 * y)
      have hexp1 : -(g ^ 2 * x ^ 2) / (2 * (1 + g ^ 2 * y)) = -u / 2 := by
        simp only [u]; field_simp [h1_ne]
      have hexp2 : -(g ^ 2 * x ^ 2) / (1 + g ^ 2 * y) = -u := by
        simp only [u]; field_simp [h1_ne]
      rw [hexp1, hexp2]
      have hg3_ne : g ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hg)
      have h2s2_pos : 0 < 2 * Real.sqrt 2 := by positivity
      have h2s2_ne : 2 * Real.sqrt 2 ≠ 0 := ne_of_gt h2s2_pos
      have hlog_eq : Real.exp (-u / 2) / (2 * Real.sqrt 2) = Real.exp (-u) ↔
          u = 3 * Real.log 2 := by
        have hpos_e : 0 < Real.exp (-u) := Real.exp_pos _
        have hsplit : Real.exp (-u / 2) = Real.exp (u / 2) * Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, mul_div_right_comm]
        have hcancel : Real.exp (u / 2) / (2 * Real.sqrt 2) * Real.exp (-u) = Real.exp (-u) ↔
            Real.exp (u / 2) / (2 * Real.sqrt 2) = 1 := by
          constructor
          · intro h
            have h1 : (Real.exp (u / 2) / (2 * Real.sqrt 2) - 1) * Real.exp (-u) = 0 := by linarith
            linarith [(mul_eq_zero.mp h1).resolve_right (ne_of_gt hpos_e)]
          · intro h; rw [h, one_mul]
        rw [hcancel, div_eq_one_iff_eq h2s2_ne]
        have h2s2_exp : 2 * Real.sqrt 2 = Real.exp (3 / 2 * Real.log 2) := by
          have hsq : (2 * Real.sqrt 2) ^ 2 = (Real.exp (3 / 2 * Real.log 2)) ^ 2 := by
            have hL : (2 * Real.sqrt 2) ^ 2 = 8 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            have hR : (Real.exp (3 / 2 * Real.log 2)) ^ 2 = 8 := by
              rw [sq, ← Real.exp_add]
              have : (3 / 2 : ℝ) * Real.log 2 + 3 / 2 * Real.log 2 = Real.log (2 ^ 3) := by
                rw [Real.log_pow]; push_cast; ring
              rw [this, Real.exp_log (by norm_num)]
              norm_num
            rw [hL, hR]
          nlinarith [Real.exp_pos (3 / 2 * Real.log 2)]
        rw [h2s2_exp, Real.exp_eq_exp]
        constructor <;> intro h <;> linarith
      constructor
      · intro heq
        by_cases hx : x = 0
        · exact Or.inl hx
        · right
          rw [← hlog_eq]
          have hmul : (-(g ^ 3 * x) / R) * (Real.exp (-u / 2) / (2 * Real.sqrt 2)) =
              (-(g ^ 3 * x) / R) * Real.exp (-u) := by
            have hL : -(g ^ 3 * x) / (2 * (Real.sqrt 2 * R)) * Real.exp (-u / 2) =
                (-(g ^ 3 * x) / R) * (Real.exp (-u / 2) / (2 * Real.sqrt 2)) := by
              field_simp [hR_ne, h2s2_ne]
            have hR' : -(g ^ 3 * x) / R * Real.exp (-u) = (-(g ^ 3 * x) / R) * Real.exp (-u) := by ring
            linarith
          have hpref_ne : -(g ^ 3 * x) / R ≠ 0 :=
            div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg3_ne hx)) hR_ne
          exact mul_left_cancel₀ hpref_ne hmul
      · rintro (rfl | hu)
        · simp
        · have he := hlog_eq.mpr hu
          have hL : -(g ^ 3 * x) / (2 * (Real.sqrt 2 * R)) * Real.exp (-u / 2) =
              (-(g ^ 3 * x) / R) * (Real.exp (-u / 2) / (2 * Real.sqrt 2)) := by
            field_simp [hR_ne, h2s2_ne]
          rw [hL, he]
  · -- Concrete witness `probitDerivY 1 1 0 ≠ printedDerivY 1 1 0` (since `1 ≠ 3 ln 2`)
    unfold probitDerivY printedDerivY
    intro heq
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    simp only [one_pow, mul_zero, add_zero, mul_one] at heq
    rw [h2pi] at heq
    have hexp_eq : Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt 2) = Real.exp (-1) := by
      have hne : Real.sqrt Real.pi ≠ 0 := ne_of_gt hsqrt_pi
      have h2ne : 2 * Real.sqrt 2 ≠ 0 := ne_of_gt (by positivity)
      have h1 : -1 / (2 * (Real.sqrt 2 * Real.sqrt Real.pi)) * Real.exp (-(1 : ℝ) / 2) =
          (-1 / Real.sqrt Real.pi) * (Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt 2)) := by
        field_simp [hne, h2ne]
      have h2 : -1 / Real.sqrt Real.pi * Real.exp (-1) =
          (-1 / Real.sqrt Real.pi) * Real.exp (-1) := by ring
      have h3 : (-1 / Real.sqrt Real.pi) * (Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt 2)) =
          (-1 / Real.sqrt Real.pi) * Real.exp (-1) := by linarith
      exact mul_left_cancel₀ (div_ne_zero (by norm_num) hne) h3
    have hsq_e : Real.exp 1 = 8 := by
      have hsplit : Real.exp (-(1 / 2 : ℝ)) = Real.exp (1 / 2) * Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit, mul_div_right_comm] at hexp_eq
      have h1 : Real.exp (1 / 2) / (2 * Real.sqrt 2) = 1 := by
        have hpos : 0 < Real.exp (-1) := Real.exp_pos _
        have h0 : (Real.exp (1 / 2) / (2 * Real.sqrt 2) - 1) * Real.exp (-1) = 0 := by linarith
        linarith [(mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)]
      have h2 : Real.exp (1 / 2) = 2 * Real.sqrt 2 := (div_eq_one_iff_eq (by positivity)).mp h1
      have h3 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      rw [← h3, h2, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    linarith

end BioProblems.Proofs.StochasticDelayedNeuralFieldMeanField
