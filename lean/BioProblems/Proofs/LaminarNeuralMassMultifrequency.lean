import BioProblems.Statements.LaminarNeuralMassMultifrequency

/-!
# Proofs for Emergence of Multifrequency Activity in a Laminar Neural Mass Model

Complete machine-checked Lean 4 proofs for R. de Palma Aristides, P. Clusella,
R. Sanchez-Todo, G. Ruffini, and J. Garcia-Ojalvo (2026),
*PLOS Computational Biology* (DOI:10.1371/journal.pcbi.1014022,
PMID:41931533, PMC13075798).
-/

namespace BioProblems.LaminarNeuralMassMultifrequency

open Matrix Polynomial

/-! ### Helper Lemmas: Calculus, Sigmoid, and Kernel -/

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, f t = g t) (hd : f' = g') :
    HasDerivAt g g' x := by
  have h1 : f = g := funext hfg
  rw [← h1, ← hd]
  exact h

private lemma hasDerivAt_alphaKernel (A a t : ℝ) :
    HasDerivAt (alphaKernel A a) (alphaKernelDeriv A a t) t := by
  have hlin : HasDerivAt (fun u : ℝ => A * a * u) (A * a) t :=
    hasDerivAt_eq ((hasDerivAt_id t).const_mul (A * a)) (fun _ => rfl) (by ring)
  have harg : HasDerivAt (fun u : ℝ => -a * u) (-a) t :=
    hasDerivAt_eq ((hasDerivAt_id t).const_mul (-a)) (fun _ => rfl) (by ring)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-a * u)) (Real.exp (-a * t) * (-a)) t :=
    harg.exp
  refine hasDerivAt_eq (hlin.mul hexp) (fun _ => rfl) ?_
  unfold alphaKernelDeriv
  ring

private lemma hasDerivAt_alphaKernelDeriv (A a t : ℝ) :
    HasDerivAt (alphaKernelDeriv A a) (alphaKernelDeriv2 A a t) t := by
  have h1 : HasDerivAt (fun u : ℝ => A * a * (1 - a * u)) (-(A * a ^ 2)) t := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - a * u) (-a) t :=
      hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul a))
        (fun _ => rfl) (by ring)
    exact hasDerivAt_eq (hsub.const_mul (A * a)) (fun _ => rfl) (by ring)
  have harg : HasDerivAt (fun u : ℝ => -a * u) (-a) t :=
    hasDerivAt_eq ((hasDerivAt_id t).const_mul (-a)) (fun _ => rfl) (by ring)
  refine hasDerivAt_eq (h1.mul harg.exp) (fun _ => rfl) ?_
  unfold alphaKernelDeriv2
  ring

private lemma hasDerivAt_alphaKernelAntideriv (A a t : ℝ) (ha : a ≠ 0) :
    HasDerivAt (alphaKernelAntideriv A a) (alphaKernel A a t) t := by
  have h1 : HasDerivAt (fun u : ℝ => -(A / a) * (1 + a * u)) (-A) t := by
    have hadd : HasDerivAt (fun u : ℝ => 1 + a * u) a t :=
      hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul a))
        (fun _ => rfl) (by ring)
    refine hasDerivAt_eq (hadd.const_mul (-(A / a))) (fun _ => rfl) ?_
    field_simp [ha]
  have harg : HasDerivAt (fun u : ℝ => -a * u) (-a) t :=
    hasDerivAt_eq ((hasDerivAt_id t).const_mul (-a)) (fun _ => rfl) (by ring)
  refine hasDerivAt_eq (h1.mul harg.exp) (fun _ => rfl) ?_
  unfold alphaKernel
  field_simp [ha]
  ring

private lemma tendsto_alphaKernelAntideriv (A a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (alphaKernelAntideriv A a) Filter.atTop (nhds 0) := by
  have hat : Filter.Tendsto (fun t : ℝ => a * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
  have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(a * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hat
  have h1 : Filter.Tendsto (fun t : ℝ => (a * t) ^ 1 * Real.exp (-(a * t))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hat
  have hsum : Filter.Tendsto
      (fun t : ℝ => -(A / a) * (Real.exp (-(a * t)) + (a * t) ^ 1 * Real.exp (-(a * t))))
      Filter.atTop (nhds (-(A / a) * (0 + 0))) :=
    (h0.add h1).const_mul (-(A / a))
  simp only [add_zero, mul_zero] at hsum
  refine hsum.congr (fun t => ?_)
  unfold alphaKernelAntideriv
  have hneg : -(a * t) = -a * t := by ring
  rw [hneg]
  ring

private lemma sigma_pos {phi0 r v0 v : ℝ} (hphi : 0 < phi0) : 0 < sigma phi0 r v0 v := by
  unfold sigma
  have hden : 0 < 1 + Real.exp (r * (v0 - v)) := by positivity
  positivity

private lemma sigma_lt_two_phi0 {phi0 r v0 v : ℝ} (hphi : 0 < phi0) :
    sigma phi0 r v0 v < 2 * phi0 := by
  unfold sigma
  have hexp : 0 < Real.exp (r * (v0 - v)) := Real.exp_pos _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma sigma_strictMono {phi0 r v0 v1 v2 : ℝ} (hphi : 0 < phi0) (hr : 0 < r)
    (hv : v1 < v2) : sigma phi0 r v0 v1 < sigma phi0 r v0 v2 := by
  unfold sigma
  have h1 : 0 < 1 + Real.exp (r * (v0 - v1)) := by positivity
  have h2 : 0 < 1 + Real.exp (r * (v0 - v2)) := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  have hexp : Real.exp (r * (v0 - v2)) < Real.exp (r * (v0 - v1)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith

private lemma hasDerivAt_sigma (phi0 r v0 v : ℝ) :
    HasDerivAt (sigma phi0 r v0) (sigmaDeriv phi0 r v0 v) v := by
  have h1 : HasDerivAt (fun u : ℝ => v0 - u) (-1) v :=
    hasDerivAt_eq ((hasDerivAt_const v v0).sub (hasDerivAt_id v)) (fun _ => rfl) (by norm_num)
  have harg : HasDerivAt (fun u : ℝ => r * (v0 - u)) (-r) v :=
    hasDerivAt_eq (h1.const_mul r) (fun _ => rfl) (by ring)
  have hden_d : HasDerivAt (fun u : ℝ => 1 + Real.exp (r * (v0 - u)))
      (Real.exp (r * (v0 - v)) * (-r)) v :=
    hasDerivAt_eq ((hasDerivAt_const v (1 : ℝ)).add harg.exp) (fun _ => rfl) (by ring)
  have hden : 1 + Real.exp (r * (v0 - v)) ≠ 0 := ne_of_gt (by positivity)
  refine hasDerivAt_eq ((hden_d.inv hden).const_mul (2 * phi0))
    (fun u => by unfold sigma; simp only [Pi.inv_apply, div_eq_mul_inv]) ?_
  unfold sigmaDeriv
  field_simp [hden]

private lemma sigmaDeriv_pos {phi0 r v0 v : ℝ} (hphi : 0 < phi0) (hr : 0 < r) :
    0 < sigmaDeriv phi0 r v0 v := by
  unfold sigmaDeriv
  have hexp : 0 < Real.exp (r * (v0 - v)) := Real.exp_pos _
  positivity

private lemma sigmaDeriv_le_max {phi0 r v0 v : ℝ} (hphi : 0 < phi0) (hr : 0 < r) :
    sigmaDeriv phi0 r v0 v ≤ phi0 * r / 2 := by
  unfold sigmaDeriv
  set E := Real.exp (r * (v0 - v))
  have hden : 0 < (1 + E) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hpr : 0 < phi0 * r := mul_pos hphi hr
  have hsq : 0 ≤ (phi0 * r) * (1 - E) ^ 2 := mul_nonneg (le_of_lt hpr) (sq_nonneg _)
  linarith

private lemma sigmaDeriv_at_v0 (phi0 r v0 : ℝ) :
    sigmaDeriv phi0 r v0 v0 = phi0 * r / 2 := by
  unfold sigmaDeriv
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-! ### Theorem 1 Proof -/

theorem solution_synaptic_kernel_filter_and_sigmoid_slope :
    StatementSynapticKernelFilterAndSigmoidSlope := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A a ha
    have hne : a ≠ 0 := ne_of_gt ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      refine ⟨hasDerivAt_alphaKernel A a t, hasDerivAt_alphaKernelDeriv A a t, ?_,
        hasDerivAt_alphaKernelAntideriv A a t hne⟩
      unfold alphaKernel alphaKernelDeriv alphaKernelDeriv2
      ring
    · unfold alphaKernel; ring
    · unfold alphaKernelDeriv; simp
    · unfold alphaKernel
      have h2 : -a * (1 / a) = -1 := by field_simp [hne]
      rw [h2, Real.exp_neg]
      field_simp [hne]
    · unfold alphaKernelAntideriv; simp
    · exact tendsto_alphaKernelAntideriv A a ha
    · intro hA
      have hcont : Continuous (alphaKernel A a) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_alphaKernel A a t).continuousAt
      have hmono : StrictMonoOn (alphaKernel A a) (Set.Icc 0 (1 / a)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / a)) hcont.continuousOn ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_alphaKernel A a t).deriv]
        unfold alphaKernelDeriv
        have hlt : a * t < 1 := by
          have := mul_lt_mul_of_pos_left ht.2 ha
          rwa [mul_one_div_cancel hne] at this
        have hexp : 0 < Real.exp (-a * t) := Real.exp_pos _
        have h1 : 0 < 1 - a * t := by linarith
        positivity
      have hanti : StrictAntiOn (alphaKernel A a) (Set.Ici (1 / a)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici (1 / a)) hcont.continuousOn ?_
        intro t ht
        rw [interior_Ici] at ht
        rw [(hasDerivAt_alphaKernel A a t).deriv]
        unfold alphaKernelDeriv
        have hgt : 1 < a * t := by
          have := mul_lt_mul_of_pos_left ht ha
          rwa [mul_one_div_cancel hne] at this
        have hexp : 0 < Real.exp (-a * t) := Real.exp_pos _
        have h1 : 1 - a * t < 0 := by linarith
        have hAa : 0 < A * a := mul_pos hA ha
        nlinarith [mul_pos hAa hexp]
      refine ⟨hmono, hanti, ?_⟩
      intro t ht
      have hpeak : alphaKernel A a (1 / a) = A / Real.exp 1 := by
        unfold alphaKernel
        have h2 : -a * (1 / a) = -1 := by field_simp [hne]
        rw [h2, Real.exp_neg]
        field_simp [hne]
      rw [← hpeak]
      by_cases hle : t ≤ 1 / a
      · exact hmono.monotoneOn ⟨ht, hle⟩ ⟨by positivity, le_refl _⟩ hle
      · push Not at hle
        exact hanti.antitoneOn (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (le_of_lt hle)) (le_of_lt hle)
  · intro A a omega ha
    have hnorm : ‖freqResponse A a omega‖ = freqResponseMag A a omega := by
      unfold freqResponse freqResponseMag
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
      have hsq : ‖(a : ℂ) + Complex.I * (omega : ℂ)‖ ^ 2 = a ^ 2 + omega ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        ring
      rw [hsq]
    refine ⟨hnorm, ?_⟩
    intro hA
    have habs : 0 < |A| := abs_pos.mpr hA
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Set.mem_Ici] at hx hy
      unfold freqResponseMag
      have hnum : 0 < |A| * a := mul_pos habs ha
      have hx_pos : 0 < a ^ 2 + x ^ 2 := by positivity
      have hlt : a ^ 2 + x ^ 2 < a ^ 2 + y ^ 2 := by nlinarith
      exact div_lt_div_of_pos_left hnum hx_pos hlt
    · unfold freqResponseMag
      have hden : 0 < a ^ 2 + omega ^ 2 := by positivity
      have h0 : |A| * a / (a ^ 2 + 0 ^ 2) = |A| / a := by
        have hne : a ≠ 0 := ne_of_gt ha
        field_simp [hne]
        ring
      rw [h0]
      constructor
      · intro heq
        have h4 : (a ^ 2 + omega ^ 2) ^ 2 = 2 * a ^ 4 := by
          have hneA : |A| ≠ 0 := ne_of_gt habs
          have hnea : a ≠ 0 := ne_of_gt ha
          have hned : a ^ 2 + omega ^ 2 ≠ 0 := ne_of_gt hden
          field_simp [hnea, hned] at heq
          linarith
        have hsq2 : (a ^ 2 + omega ^ 2) ^ 2 = (Real.sqrt 2 * a ^ 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        have hposR : 0 ≤ Real.sqrt 2 * a ^ 2 := by positivity
        have hlin : a ^ 2 + omega ^ 2 = Real.sqrt 2 * a ^ 2 :=
          (sq_eq_sq₀ (le_of_lt hden) hposR).mp hsq2
        linarith
      · intro hsq
        have hlin : a ^ 2 + omega ^ 2 = Real.sqrt 2 * a ^ 2 := by linarith
        have h4 : (a ^ 2 + omega ^ 2) ^ 2 = 2 * a ^ 4 := by
          rw [hlin, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        have hnea : a ≠ 0 := ne_of_gt ha
        have hned : a ^ 2 + omega ^ 2 ≠ 0 := ne_of_gt hden
        field_simp [hnea, hned]
        nlinarith [h4]
  · dsimp only
    intro omega
    unfold table1LaNMM freqResponseMag
    have hA_abs : |(13 / 4 : ℝ)| = 13 / 4 := by norm_num
    have hGs_abs : |(-22 : ℝ)| = 22 := by norm_num
    have hGf_abs : |(-30 : ℝ)| = 30 := by norm_num
    rw [hA_abs, hGs_abs, hGf_abs]
    have hd1 : 0 < (100 : ℝ) ^ 2 + omega ^ 2 := by positivity
    have hd2 : 0 < (50 : ℝ) ^ 2 + omega ^ 2 := by positivity
    have hd3 : 0 < (220 : ℝ) ^ 2 + omega ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
    · rw [div_lt_div_iff₀ hd1 hd3]; nlinarith
    · rw [gt_iff_lt, div_lt_div_iff₀ hd2 hd3]; constructor <;> intro h <;> nlinarith
    · rw [gt_iff_lt, div_lt_div_iff₀ hd3 hd2]; constructor <;> intro h <;> nlinarith
  · intro phi0 r v0 v hphi hr
    refine ⟨sigma_pos hphi, sigma_lt_two_phi0 hphi, ?_, hasDerivAt_sigma phi0 r v0 v,
      sigmaDeriv_pos hphi hr, sigmaDeriv_le_max hphi hr, sigmaDeriv_at_v0 phi0 r v0, ?_⟩
    · unfold sigma; simp; ring
    · rw [sigmaDeriv_at_v0]
      constructor
      · intro h
        have hne : r ≠ 0 := ne_of_gt hr
        apply mul_right_cancel₀ hne
        linarith
      · intro h; rw [h]; ring
  · dsimp only
    unfold table1LaNMM
    rw [sigmaDeriv_at_v0]
    norm_num

/-! ### Theorem 2 Proof -/

private lemma eq_excit_iff {A a phi0 r v0 y v : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hphi : 0 < phi0) (hr : 0 < r)
    (hy0 : 0 < y) (hy1 : y < 2 * phi0 * A / a) :
    a * A * sigma phi0 r v0 v - a ^ 2 * y = 0 ↔
      v = invExcitatory A a phi0 r v0 y := by
  have hnea : a ≠ 0 := ne_of_gt ha
  have hneA : A ≠ 0 := ne_of_gt hA
  have hner : r ≠ 0 := ne_of_gt hr
  have hnum : 0 < 2 * phi0 * A - a * y := by
    have := (lt_div_iff₀ ha).mp hy1
    linarith
  have hden : 0 < a * y := mul_pos ha hy0
  have hfrac : 0 < (2 * phi0 * A - a * y) / (a * y) := div_pos hnum hden
  unfold sigma invExcitatory
  have hden_exp : 0 < 1 + Real.exp (r * (v0 - v)) := by positivity
  constructor
  · intro h
    have hexp : Real.exp (r * (v0 - v)) = (2 * phi0 * A - a * y) / (a * y) := by
      have h0 : a * A * (2 * phi0 / (1 + Real.exp (r * (v0 - v)))) = a ^ 2 * y := by linarith
      have hne := ne_of_gt hden_exp
      field_simp [hne] at h0
      have h2 : a * y * Real.exp (r * (v0 - v)) = 2 * phi0 * A - a * y := by nlinarith
      field_simp [ne_of_gt hden]
      linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    have hv : v0 - v = (1 / r) * Real.log ((2 * phi0 * A - a * y) / (a * y)) := by
      field_simp [hner]
      linarith
    linarith
  · intro hv
    have harg : r * (v0 - v) = Real.log ((2 * phi0 * A - a * y) / (a * y)) := by
      rw [hv]
      field_simp [hner]
      ring
    rw [harg, Real.exp_log hfrac]
    have h1 : 1 + (2 * phi0 * A - a * y) / (a * y) = 2 * phi0 * A / (a * y) := by
      field_simp [ne_of_gt hden]
      ring
    rw [h1]
    field_simp [hnea, hneA, ne_of_gt hphi, ne_of_gt hy0]
    ring

theorem solution_equilibrium_reduction_and_input_scaling_audit :
    StatementEquilibriumReductionAndInputScalingAudit := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hV
    rcases hV with ⟨hAA, hAGs, hAGf, haA, haGs, haGf, hC1, hC2, hC3, hC4, hC5,
      hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hphi, hr⟩
    have hAGf_div : P.AGf / P.aGf < 0 := div_neg_of_neg_of_pos hAGf haGf
    have hmono : ∀ y1 y4 : ℝ, StrictMono (pvEqResidual P y1 y4) := by
      intro y1 y4 u1 u2 hu
      unfold pvEqResidual
      have harg : P.C9 * y4 + P.C10 * u1 + P.C13 * y1 < P.C9 * y4 + P.C10 * u2 + P.C13 * y1 := by
        nlinarith
      have hsig := sigma_strictMono (v0 := P.v0) hphi hr harg
      nlinarith
    constructor
    · intro y1 y4
      set lo : ℝ := 2 * P.phi0 * P.AGf / P.aGf
      have hlo_neg : lo < 0 := by
        change 2 * P.phi0 * P.AGf / P.aGf < 0
        have : 2 * P.phi0 * P.AGf < 0 := by nlinarith
        exact div_neg_of_neg_of_pos this haGf
      have hflo : pvEqResidual P y1 y4 lo < 0 := by
        unfold pvEqResidual
        have hlt := sigma_lt_two_phi0 (v0 := P.v0) (v := P.C9 * y4 + P.C10 * lo + P.C13 * y1)
          (r := P.r) hphi
        have : (P.AGf / P.aGf) * (2 * P.phi0) <
            (P.AGf / P.aGf) * sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * lo + P.C13 * y1) :=
          mul_lt_mul_of_neg_left hlt hAGf_div
        have hlo_eq : lo = (P.AGf / P.aGf) * (2 * P.phi0) := by
          change 2 * P.phi0 * P.AGf / P.aGf = (P.AGf / P.aGf) * (2 * P.phi0)
          ring
        linarith
      have hfhi : 0 < pvEqResidual P y1 y4 0 := by
        unfold pvEqResidual
        have hpos := sigma_pos (v0 := P.v0) (v := P.C9 * y4 + P.C10 * 0 + P.C13 * y1)
          (r := P.r) hphi
        have : (P.AGf / P.aGf) * sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * 0 + P.C13 * y1) < 0 :=
          mul_neg_of_neg_of_pos hAGf_div hpos
        linarith
      have hcont : ContinuousOn (pvEqResidual P y1 y4) (Set.Icc lo 0) := by
        unfold pvEqResidual sigma
        refine Continuous.continuousOn ?_
        refine continuous_id.sub (continuous_const.mul ?_)
        refine continuous_const.div ?_ (fun u => ne_of_gt (by positivity))
        exact continuous_const.add (Real.continuous_exp.comp (by fun_prop))
      have hmem : (0 : ℝ) ∈ Set.Ioo (pvEqResidual P y1 y4 lo) (pvEqResidual P y1 y4 0) :=
        ⟨hflo, hfhi⟩
      obtain ⟨y5, hy5_mem, hy5_eq⟩ := intermediate_value_Ioo (le_of_lt hlo_neg) hcont hmem
      refine ⟨y5, ⟨hy5_eq, hy5_mem.1, hy5_mem.2⟩, ?_⟩
      intro y5' hy5'
      exact (hmono y1 y4).injective (hy5'.1.trans hy5_eq.symm)
    · intro y1 y4 y5 y1' y4' y5' h0 h0' hy1 hy4 hstrict
      by_contra hle
      push Not at hle
      have harg : P.C9 * y4 + P.C10 * y5 + P.C13 * y1 <
          P.C9 * y4' + P.C10 * y5' + P.C13 * y1' := by
        rcases hstrict with ⟨hlt1, hC13p⟩ | hlt4
        · nlinarith
        · nlinarith
      have hsig := sigma_strictMono (v0 := P.v0) hphi hr harg
      unfold pvEqResidual at h0 h0'
      have h1 : y5 = (P.AGf / P.aGf) * sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1) := by
        linarith
      have h2 : y5' = (P.AGf / P.aGf) * sigma P.phi0 P.r P.v0 (P.C9 * y4' + P.C10 * y5' + P.C13 * y1') := by
        linarith
      have : y5' < y5 := by rw [h1, h2]; exact mul_lt_mul_of_neg_left hsig hAGf_div
      linarith
  · intro P phie1 phie2 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 hV
    rcases hV with ⟨hAA, hAGs, hAGf, haA, haGs, haGf, hC1, hC2, hC3, hC4, hC5,
      hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hphi, hr⟩
    have hneaA : P.aA ≠ 0 := ne_of_gt haA
    have hneaGs : P.aGs ≠ 0 := ne_of_gt haGs
    have hneaGf : P.aGf ≠ 0 := ne_of_gt haGf
    have hneC3 : P.C3 ≠ 0 := ne_of_gt hC3
    have hneC8 : P.C8 ≠ 0 := ne_of_gt hC8
    unfold IsLaNMMEquilibrium yExcitMax eqY2 eqY3 pvEqResidual eqPhi1 eqPhi2
    constructor
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, he1, he2, he3, he4, he5⟩
      simp only [mul_zero, sub_zero] at he1 he2 he3 he4 he5
      have hy2 : y2 = (P.AA / P.aA) * sigma P.phi0 P.r P.v0 (P.C4 * y1) := by
        have h : P.aA ^ 2 * y2 = P.aA * P.AA * sigma P.phi0 P.r P.v0 (P.C4 * y1) := by linarith
        field_simp [hneaA]
        apply mul_left_cancel₀ hneaA
        linarith
      have hy3 : y3 = (P.AGs / P.aGs) * sigma P.phi0 P.r P.v0 (P.C5 * y1) := by
        have h : P.aGs ^ 2 * y3 = P.aGs * P.AGs * sigma P.phi0 P.r P.v0 (P.C5 * y1) := by linarith
        field_simp [hneaGs]
        apply mul_left_cancel₀ hneaGs
        linarith
      have hy5 : y5 - (P.AGf / P.aGf) * sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1) = 0 := by
        set S5 := sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1)
        have h : P.aGf ^ 2 * y5 = P.aGf * P.AGf * S5 := by linarith
        field_simp [hneaGf]
        apply mul_left_cancel₀ hneaGf
        linarith
      have hy1_eq : y1 = (P.AA / P.aA) *
          sigma P.phi0 P.r P.v0 (P.C1 * y2 + P.C2 * y3 + P.C3 * phie1 + P.C11 * y4) := by
        set S1 := sigma P.phi0 P.r P.v0 (P.C1 * y2 + P.C2 * y3 + P.C3 * phie1 + P.C11 * y4)
        have h : P.aA ^ 2 * y1 = P.aA * P.AA * S1 := by linarith
        field_simp [hneaA]
        apply mul_left_cancel₀ hneaA
        linarith
      have hy4_eq : y4 = (P.AA / P.aA) *
          sigma P.phi0 P.r P.v0P2 (P.C6 * y4 + P.C7 * y5 + P.C8 * phie2 + P.C12 * y1) := by
        set S4 := sigma P.phi0 P.r P.v0P2 (P.C6 * y4 + P.C7 * y5 + P.C8 * phie2 + P.C12 * y1)
        have h : P.aA ^ 2 * y4 = P.aA * P.AA * S4 := by linarith
        field_simp [hneaA]
        apply mul_left_cancel₀ hneaA
        linarith
      have hy1_pos : 0 < y1 := by
        rw [hy1_eq]; exact mul_pos (div_pos hAA haA) (sigma_pos hphi)
      have hy1_lt : y1 < 2 * P.phi0 * P.AA / P.aA := by
        rw [hy1_eq]
        have hlt := sigma_lt_two_phi0 (v0 := P.v0) (r := P.r)
          (v := P.C1 * y2 + P.C2 * y3 + P.C3 * phie1 + P.C11 * y4) hphi
        have hmul := mul_lt_mul_of_pos_left hlt (div_pos hAA haA)
        have heq_r : (P.AA / P.aA) * (2 * P.phi0) = 2 * P.phi0 * P.AA / P.aA := by ring
        linarith
      have hy4_pos : 0 < y4 := by
        rw [hy4_eq]; exact mul_pos (div_pos hAA haA) (sigma_pos hphi)
      have hy4_lt : y4 < 2 * P.phi0 * P.AA / P.aA := by
        rw [hy4_eq]
        have hlt := sigma_lt_two_phi0 (v0 := P.v0P2) (r := P.r)
          (v := P.C6 * y4 + P.C7 * y5 + P.C8 * phie2 + P.C12 * y1) hphi
        have hmul := mul_lt_mul_of_pos_left hlt (div_pos hAA haA)
        have heq_r : (P.AA / P.aA) * (2 * P.phi0) = 2 * P.phi0 * P.AA / P.aA := by ring
        linarith
      have hv1 := (eq_excit_iff hAA haA hphi hr hy1_pos hy1_lt).mp he1
      have hv4 := (eq_excit_iff hAA haA hphi hr hy4_pos hy4_lt).mp he4
      have hphi1 : phie1 = (invExcitatory P.AA P.aA P.phi0 P.r P.v0 y1 -
          (P.C1 * ((P.AA / P.aA) * sigma P.phi0 P.r P.v0 (P.C4 * y1)) +
           P.C2 * ((P.AGs / P.aGs) * sigma P.phi0 P.r P.v0 (P.C5 * y1)) +
           P.C11 * y4)) / P.C3 := by
        rw [← hy2, ← hy3]
        field_simp [hneC3]
        linarith
      have hphi2 : phie2 = (invExcitatory P.AA P.aA P.phi0 P.r P.v0P2 y4 -
          (P.C6 * y4 + P.C7 * y5 + P.C12 * y1)) / P.C8 := by
        field_simp [hneC8]
        linarith
      exact ⟨rfl, rfl, rfl, rfl, rfl, hy1_pos, hy1_lt, hy4_pos, hy4_lt, hy2, hy3, hy5, hphi1, hphi2⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, hy1_pos, hy1_lt, hy4_pos, hy4_lt, hy2, hy3, hy5, hphi1, hphi2⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mul_zero, sub_zero]
        refine (eq_excit_iff hAA haA hphi hr hy1_pos hy1_lt).mpr ?_
        unfold eqY2 eqY3 at hphi1
        set I1 := invExcitatory P.AA P.aA P.phi0 P.r P.v0 y1
        set S2 := sigma P.phi0 P.r P.v0 (P.C4 * y1)
        set S3 := sigma P.phi0 P.r P.v0 (P.C5 * y1)
        rw [hphi1, hy2, hy3]
        field_simp [hneC3]
        ring
      · simp only [mul_zero, sub_zero]; rw [hy2]; field_simp [hneaA]; ring
      · simp only [mul_zero, sub_zero]; rw [hy3]; field_simp [hneaGs]; ring
      · simp only [mul_zero, sub_zero]
        refine (eq_excit_iff hAA haA hphi hr hy4_pos hy4_lt).mpr ?_
        set I4 := invExcitatory P.AA P.aA P.phi0 P.r P.v0P2 y4
        rw [hphi2]
        field_simp [hneC8]
        ring
      · simp only [mul_zero, sub_zero]
        set S5 := sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1)
        have h : y5 = (P.AGf / P.aGf) * S5 := by linarith
        rw [h]; field_simp [hneaGf]; ring
  · refine ⟨by unfold yExcitMax table1LaNMM; norm_num, by unfold table1LaNMM; norm_num, ?_⟩
    intro phie1 phie2 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 h107 heq
    set P := table1LaNMM
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, he1, he2, he3, he4, _⟩
    simp only [mul_zero, sub_zero] at he1 he2 he3 he4
    have hP_vals : P.aA = 100 ∧ P.AA = 13 / 4 ∧ P.aGs = 50 ∧ P.AGs = -22 ∧
        P.C1 = 108 ∧ P.C2 = 337 / 10 ∧ P.C3 = 1 ∧ P.C4 = 135 ∧ P.C5 = 135 / 4 ∧
        P.C11 = 80 ∧ P.phi0 = 5 / 2 ∧ P.r = 14 / 25 ∧ P.v0 = 6 := by
      unfold P table1LaNMM; norm_num
    rcases hP_vals with ⟨haA, hAA, haGs, hAGs, hC1, hC2, hC3, hC4, hC5, hC11, hphi0, hr, hv0⟩
    have hy2_pos : 0 < y2 := by
      have hs : 0 < sigma P.phi0 P.r P.v0 (P.C4 * y1) := sigma_pos (by linarith)
      rw [haA, hAA] at he2
      nlinarith
    have hy4_pos : 0 < y4 := by
      have hs : 0 < sigma P.phi0 P.r P.v0P2 (P.C6 * y4 + P.C7 * y5 + P.C8 * phie2 + P.C12 * y1) :=
        sigma_pos (by linarith)
      rw [haA, hAA] at he4
      nlinarith
    have hy3_gt : -(11 / 5 : ℝ) < y3 := by
      have hs : sigma P.phi0 P.r P.v0 (P.C5 * y1) < 2 * P.phi0 := sigma_lt_two_phi0 (by linarith)
      rw [haGs, hAGs] at he3
      nlinarith
    set v1 := P.C1 * y2 + P.C2 * y3 + P.C3 * phie1 + P.C11 * y4
    have hv1 : 32 < v1 := by
      dsimp only [v1]
      rw [hC1, hC2, hC3, hC11]
      nlinarith
    have hs1_lt : sigmaDeriv P.phi0 P.r P.v0 v1 < (1 : ℝ) / 100000 := by
      unfold sigmaDeriv
      rw [hphi0, hr, hv0]
      set E := Real.exp ((14 / 25 : ℝ) * (6 - v1))
      have hE_pos : 0 < E := Real.exp_pos _
      have hden : 1 ≤ (1 + E) ^ 2 := by nlinarith only [hE_pos]
      have h1 : 2 * (5 / 2 : ℝ) * (14 / 25) * E / (1 + E) ^ 2 ≤ 2 * (5 / 2) * (14 / 25) * E :=
        div_le_self (by positivity) hden
      have harg : (14 / 25 : ℝ) * (6 - v1) < -14 := by linarith only [hv1]
      have hexp_lt : E < Real.exp (-14) := Real.exp_lt_exp.mpr harg
      have h27 : (27 / 10 : ℝ) < Real.exp 1 :=
        lt_trans (by norm_num : (27 / 10 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
      have he2_gt : (7 : ℝ) < Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]
        have h7 : (7 : ℝ) < (27 / 10 : ℝ) * (27 / 10 : ℝ) := by norm_num
        exact lt_trans h7 (mul_lt_mul'' h27 h27 (by norm_num) (by norm_num))
      have he14_gt : (7 : ℝ) ^ 7 < Real.exp 14 := by
        have hpow : (Real.exp 2) ^ 7 = Real.exp 14 := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
        rw [← hpow]
        exact pow_lt_pow_left₀ he2_gt (by norm_num) (by norm_num)
      have hexp_neg : Real.exp (-14) < 1 / (7 : ℝ) ^ 7 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by positivity) he14_gt
      have h2 : 2 * (5 / 2 : ℝ) * (14 / 25) * E < 2 * (5 / 2 : ℝ) * (14 / 25) * (1 / (7 : ℝ) ^ 7) :=
        mul_lt_mul_of_pos_left (hexp_lt.trans hexp_neg) (by norm_num)
      have hnum : 2 * (5 / 2 : ℝ) * (14 / 25) * (1 / (7 : ℝ) ^ 7) < (1 : ℝ) / 100000 := by
        norm_num
      exact lt_of_le_of_lt h1 (lt_trans h2 hnum)
    refine ⟨hv1, hs1_lt, ?_⟩
    unfold deepJRChar
    set s1 := sigmaDeriv P.phi0 P.r P.v0 v1
    set s2 := sigmaDeriv P.phi0 P.r P.v0 (P.C4 * y1)
    set s3 := sigmaDeriv P.phi0 P.r P.v0 (P.C5 * y1)
    have hs1_pos : 0 < s1 := sigmaDeriv_pos (by linarith) (by linarith)
    have hs2_pos : 0 < s2 := sigmaDeriv_pos (by linarith) (by linarith)
    have hs2_le : s2 ≤ 7 / 10 := by
      have h : s2 ≤ P.phi0 * P.r / 2 :=
        sigmaDeriv_le_max (v0 := P.v0) (v := P.C4 * y1) (by linarith only [hphi0])
          (by linarith only [hr])
      have hval : P.phi0 * P.r / 2 = 7 / 10 := by rw [hphi0, hr]; norm_num
      linarith only [h, hval]
    have hs3_pos : 0 < s3 := sigmaDeriv_pos (by linarith only [hphi0]) (by linarith only [hr])
    dsimp only
    rw [haA, hAA, haGs, hAGs, hC1, hC2, hC4, hC5]
    have hinh : 0 ≤ -(100 * (13 / 4) * s1 * ((337 / 10) * (135 / 4) * (50 * -22 * s3) * (0 + 100) ^ 2)) := by
      have hprod : 0 < s1 * s3 := mul_pos hs1_pos hs3_pos
      linarith only [hprod]
    have hexc : 100 * (13 / 4) * s1 * (108 * 135 * (100 * (13 / 4) * s2) * (0 + 50) ^ 2) <
        (0 + 100) ^ 2 ^ 2 * (0 + 50) ^ 2 / 2 := by
      have hprod : s1 * s2 < (1 / 100000 : ℝ) * (7 / 10) := by
        have hle1 : s1 * s2 ≤ s1 * (7 / 10) := mul_le_mul_of_nonneg_left hs2_le (le_of_lt hs1_pos)
        linarith only [hle1, hs1_lt]
      linarith only [hprod]
    have hlin : (0 + 100 : ℝ) ^ 2 ^ 2 * (0 + 50) ^ 2 = (100 : ℝ) ^ 4 * 50 ^ 2 := by norm_num
    linarith only [hinh, hexc, hlin]

/-! ### Theorem 3 Proof: 10D Block Jacobian Determinant & Degree-10 Polynomial -/

private lemma det_swap_block5 :
    (Matrix.fromBlocks (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 : Matrix (Fin 5) (Fin 5) ℝ)
      (-1 : Matrix (Fin 5) (Fin 5) ℝ) (0 : Matrix (Fin 5) (Fin 5) ℝ)).det = 1 := by
  have hfac :
      Matrix.fromBlocks (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 : Matrix (Fin 5) (Fin 5) ℝ)
        (-1 : Matrix (Fin 5) (Fin 5) ℝ) (0 : Matrix (Fin 5) (Fin 5) ℝ) =
      Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 (-1) 1 *
        Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 0 1 *
        Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 (-1) 1 := by
    simp [Matrix.fromBlocks_multiply]
  rw [hfac, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
  simp

private lemma det_block_second_order (M D : Matrix (Fin 5) (Fin 5) ℝ) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) -
      Matrix.fromBlocks 0 (1 : Matrix (Fin 5) (Fin 5) ℝ) (-M) (-((2 : ℝ) • D))).det =
      (lam • (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (2 : ℝ) • D) + M).det := by
  set L : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
    lam • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) -
      Matrix.fromBlocks 0 (1 : Matrix (Fin 5) (Fin 5) ℝ) (-M) (-((2 : ℝ) • D))
  have hL : L = Matrix.fromBlocks (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ)) (-1)
      M (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (2 : ℝ) • D) := by
    ext i j
    cases i <;> cases j <;> simp [L, Matrix.one_apply]
  set E1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ)) 1
  set S0 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 : Matrix (Fin 5) (Fin 5) ℝ) (-1) 0
  have hE1 : E1.det = 1 := by
    dsimp only [E1]; rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hS0 : S0.det = 1 := det_swap_block5
  have hprod : L * E1 * S0 =
      Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0
        (-(lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (2 : ℝ) • D))
        (lam • (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (2 : ℝ) • D) + M) := by
    rw [hL]
    dsimp only [E1, S0]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · ext i j
      simp
      ring
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hE1, hS0, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet
  exact hdet

private lemma det_fin5_sparse (pA ps pf b1 b2 b3 c1 c2 c4 c5 d44 d45 d54 : ℝ) :
    (!![pA,  0,  c1, 0,   0;
        0,   ps, c2, 0,   0;
        b1,  b2, pA, b3,  0;
        0,   0,  c4, d44, d45;
        0,   0,  c5, d54, pf] : Matrix (Fin 5) (Fin 5) ℝ).det =
      (pA ^ 2 * ps - b1 * c1 * ps - b2 * c2 * pA) * (d44 * pf - d45 * d54) -
        pA * ps * b3 * (c4 * pf - d45 * c5) := by
  -- Expand along row 0 (only cols 0 and 2 are nonzero), then row 0 of each 4x4 (only 2/1 nonzero), then det_fin_three!
  set A : Matrix (Fin 5) (Fin 5) ℝ :=
    !![pA,  0,  c1, 0,   0;
       0,   ps, c2, 0,   0;
       b1,  b2, pA, b3,  0;
       0,   0,  c4, d44, d45;
       0,   0,  c5, d54, pf]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hA00 : A 0 0 = pA := rfl
  have hA01 : A 0 1 = 0 := rfl
  have hA02 : A 0 2 = c1 := rfl
  have hA03 : A 0 3 = 0 := rfl
  have hA04 : A 0 4 = 0 := rfl
  rw [hA00, hA01, hA02, hA03, hA04]
  simp only [zero_mul, mul_zero, add_zero, Fin.val_zero, Fin.val_two, pow_zero, one_mul,
    show ((-1 : ℝ) ^ 2) = 1 by norm_num]
  have hM0 : A.submatrix Fin.succ (Fin.succAbove 0) =
      !![ps, c2, 0,   0;
         b2, pA, b3,  0;
         0,  c4, d44, d45;
         0,  c5, d54, pf] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM2 : A.submatrix Fin.succ (Fin.succAbove 2) =
      !![0,  ps, 0,   0;
         b1, b2, b3,  0;
         0,  0,  d44, d45;
         0,  0,  d54, pf] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hM0, hM2]
  -- Expand 4x4 M0 along row 0 (only cols 0 and 1 nonzero)
  have hdet0 : (!![ps, c2, 0,   0;
                   b2, pA, b3,  0;
                   0,  c4, d44, d45;
                   0,  c5, d54, pf] : Matrix (Fin 4) (Fin 4) ℝ).det =
      ps * (pA * (d44 * pf - d45 * d54) - b3 * (c4 * pf - d45 * c5)) -
        c2 * (b2 * (d44 * pf - d45 * d54)) := by
    set B : Matrix (Fin 4) (Fin 4) ℝ :=
      !![ps, c2, 0,   0;
         b2, pA, b3,  0;
         0,  c4, d44, d45;
         0,  c5, d54, pf]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hB0 : B 0 0 = ps := rfl
    have hB1 : B 0 1 = c2 := rfl
    have hB2 : B 0 2 = 0 := rfl
    have hB3 : B 0 3 = 0 := rfl
    rw [hB0, hB1, hB2, hB3]
    simp only [zero_mul, mul_zero, add_zero, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
    have hB00 : B.submatrix Fin.succ (Fin.succAbove 0) =
        !![pA, b3,  0;
           c4, d44, d45;
           c5, d54, pf] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hB01 : B.submatrix Fin.succ (Fin.succAbove 1) =
        !![b2, b3,  0;
           0,  d44, d45;
           0,  d54, pf] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hB00, hB01, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  -- Expand 4x4 M2 along row 0 (only col 1 is nonzero!)
  have hdet2 : (!![0,  ps, 0,   0;
                   b1, b2, b3,  0;
                   0,  0,  d44, d45;
                   0,  0,  d54, pf] : Matrix (Fin 4) (Fin 4) ℝ).det =
      -ps * (b1 * (d44 * pf - d45 * d54)) := by
    set C : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0,  ps, 0,   0;
         b1, b2, b3,  0;
         0,  0,  d44, d45;
         0,  0,  d54, pf]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hC0 : C 0 0 = 0 := rfl
    have hC1 : C 0 1 = ps := rfl
    have hC2 : C 0 2 = 0 := rfl
    have hC3 : C 0 3 = 0 := rfl
    rw [hC0, hC1, hC2, hC3]
    simp only [zero_mul, mul_zero, add_zero, zero_add, Fin.val_one, pow_one]
    have hC01 : C.submatrix Fin.succ (Fin.succAbove 1) =
        !![b1, b3,  0;
           0,  d44, d45;
           0,  d54, pf] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hC01, Matrix.det_fin_three]
    simp
    exact Or.inl (by ring)
  rw [hdet0, hdet2]
  ring

private lemma det_Q5_formula (P : LaNMMParams) (S : SlopeVec) (lam : ℝ) :
    (lam • (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (2 : ℝ) • rateDiag P) + stiffMatrix P S).det =
      deepJRChar P S lam * superficialPINGChar P S lam - crossLaminarTerm P S lam := by
  set pA := (lam + P.aA) ^ 2
  set ps := (lam + P.aGs) ^ 2
  set pf := (lam + P.aGf) ^ 2
  set g1 := P.aA * P.AA * S.s1
  set g2 := P.aA * P.AA * S.s2
  set g3 := P.aGs * P.AGs * S.s3
  set g4 := P.aA * P.AA * S.s4
  set g5 := P.aGf * P.AGf * S.s5
  -- Permute (0,1,2,3,4) <-> (1,2,0,3,4) symmetrically on rows & cols to put (SS, SST) first
  let e : Equiv.Perm (Fin 5) :=
    { toFun := ![1, 2, 0, 3, 4]
      invFun := ![2, 0, 1, 3, 4]
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  set Q := lam • (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (2 : ℝ) • rateDiag P) + stiffMatrix P S
  rw [← Matrix.det_submatrix_equiv_self e Q]
  have hQe : Q.submatrix e e =
      !![pA,       0,        -g2 * P.C4,  0,               0;
         0,        ps,       -g3 * P.C5,  0,               0;
         -g1 * P.C1, -g1 * P.C2, pA,      -g1 * P.C11,     0;
         0,        0,        -g4 * P.C12, pA - g4 * P.C6,  -g4 * P.C7;
         0,        0,        -g5 * P.C13, -g5 * P.C9,      pf - g5 * P.C10] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, e, rateDiag, stiffMatrix, pA, ps, pf, g1, g2, g3, g4, g5] <;> ring
  rw [hQe, det_fin5_sparse]
  unfold deepJRChar superficialPINGChar crossLaminarTerm
  dsimp only
  simp only [pA, ps, pf, g1, g2, g3, g4, g5]
  ring

private lemma degree_lt_of_natDegree_lt_monic {p q : Polynomial ℝ}
    (hq : q.Monic) (hlt : p.natDegree < q.natDegree) : p.degree < q.degree := by
  rw [Polynomial.degree_eq_natDegree hq.ne_zero]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)

private lemma laNMMCharPoly_monic_deg (P : LaNMMParams) (S : SlopeVec) :
    (laNMMCharPoly P S).Monic ∧ (laNMMCharPoly P S).natDegree = 10 := by
  set pA : Polynomial ℝ := (X + C P.aA) ^ 2
  set ps : Polynomial ℝ := (X + C P.aGs) ^ 2
  set pf : Polynomial ℝ := (X + C P.aGf) ^ 2
  set g1 := P.aA * P.AA * S.s1
  set g2 := P.aA * P.AA * S.s2
  set g3 := P.aGs * P.AGs * S.s3
  set g4 := P.aA * P.AA * S.s4
  set g5 := P.aGf * P.AGf * S.s5
  have hpA_m : pA.Monic := (monic_X_add_C P.aA).pow 2
  have hps_m : ps.Monic := (monic_X_add_C P.aGs).pow 2
  have hpf_m : pf.Monic := (monic_X_add_C P.aGf).pow 2
  have hpA_d : pA.natDegree = 2 := by
    dsimp only [pA]; rw [natDegree_pow, natDegree_X_add_C]
  have hps_d : ps.natDegree = 2 := by
    dsimp only [ps]; rw [natDegree_pow, natDegree_X_add_C]
  have hpf_d : pf.natDegree = 2 := by
    dsimp only [pf]; rw [natDegree_pow, natDegree_X_add_C]
  set leadJR : Polynomial ℝ := pA ^ 2 * ps
  set remJR : Polynomial ℝ := C g1 * (C (P.C1 * P.C4 * g2) * ps + C (P.C2 * P.C5 * g3) * pA)
  have hleadJR_m : leadJR.Monic := (hpA_m.pow 2).mul hps_m
  have hleadJR_d : leadJR.natDegree = 6 := by
    dsimp only [leadJR]
    rw [natDegree_mul (hpA_m.pow 2).ne_zero hps_m.ne_zero, natDegree_pow, hpA_d, hps_d]
  have hremJR_d : remJR.natDegree ≤ 2 := by
    dsimp only [remJR]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (le_of_eq hps_d)
    · exact (natDegree_C_mul_le _ _).trans (le_of_eq hpA_d)
  have hJR_m : (leadJR - remJR).Monic :=
    hleadJR_m.sub_of_left (degree_lt_of_natDegree_lt_monic hleadJR_m (by omega))
  have hJR_d : (leadJR - remJR).natDegree = 6 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), hleadJR_d]
  set f1 : Polynomial ℝ := pA - C (g4 * P.C6)
  set f2 : Polynomial ℝ := pf - C (g5 * P.C10)
  have hf1_m : f1.Monic :=
    hpA_m.sub_of_left (degree_lt_of_natDegree_lt_monic hpA_m (by rw [natDegree_C, hpA_d]; omega))
  have hf1_d : f1.natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hpA_d]; omega), hpA_d]
  have hf2_m : f2.Monic :=
    hpf_m.sub_of_left (degree_lt_of_natDegree_lt_monic hpf_m (by rw [natDegree_C, hpf_d]; omega))
  have hf2_d : f2.natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hpf_d]; omega), hpf_d]
  have hf12_m : (f1 * f2).Monic := hf1_m.mul hf2_m
  have hf12_d : (f1 * f2).natDegree = 4 := by
    rw [natDegree_mul hf1_m.ne_zero hf2_m.ne_zero, hf1_d, hf2_d]
  set dPING : Polynomial ℝ := f1 * f2 - C (g4 * g5 * P.C7 * P.C9)
  have hPING_m : dPING.Monic :=
    hf12_m.sub_of_left (degree_lt_of_natDegree_lt_monic hf12_m (by rw [natDegree_C, hf12_d]; omega))
  have hPING_d : dPING.natDegree = 4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hf12_d]; omega), hf12_d]
  set mainP : Polynomial ℝ := (leadJR - remJR) * dPING
  have hmain_m : mainP.Monic := hJR_m.mul hPING_m
  have hmain_d : mainP.natDegree = 10 := by
    rw [natDegree_mul hJR_m.ne_zero hPING_m.ne_zero, hJR_d, hPING_d]
  set crossP : Polynomial ℝ :=
    pA * ps * C (g1 * P.C11 * g4) * (C P.C12 * f2 + C (P.C7 * P.C13 * g5))
  have hcross_d : crossP.natDegree ≤ 6 := by
    dsimp only [crossP]
    refine (natDegree_mul_le).trans ?_
    have h1 : (pA * ps * C (g1 * P.C11 * g4)).natDegree ≤ 4 := by
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_C, add_zero]
      exact (natDegree_mul_le).trans (by rw [hpA_d, hps_d])
    have h2 : (C P.C12 * f2 + C (P.C7 * P.C13 * g5)).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (le_of_eq hf2_d)
      · rw [natDegree_C]; omega
    omega
  have hlt_cm : crossP.natDegree < mainP.natDegree := by omega
  have hgoal : laNMMCharPoly P S = mainP - crossP := rfl
  rw [hgoal]
  refine ⟨hmain_m.sub_of_left (degree_lt_of_natDegree_lt_monic hmain_m hlt_cm), ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt_cm, hmain_d]

private lemma trace_jacobian10D (P : LaNMMParams) (S : SlopeVec) :
    Matrix.trace (jacobian10D P S) = -(6 * P.aA + 2 * P.aGs + 2 * P.aGf) := by
  unfold jacobian10D rateDiag Matrix.trace Matrix.diag
  rw [Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Finset.sum_const_zero, zero_add, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply_eq, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem solution_jacobian_factorization_and_spectrum_audit :
    StatementJacobianFactorizationAndSpectrumAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P S
    refine ⟨trace_jacobian10D P S, ?_, ?_⟩
    · intro lam
      constructor
      · unfold jacobian10D
        rw [det_block_second_order, det_Q5_formula]
      · unfold laNMMCharPoly deepJRChar superficialPINGChar crossLaminarTerm
        simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
        ring
    · intro hdec lam
      unfold jacobian10D
      rw [det_block_second_order, det_Q5_formula]
      unfold crossLaminarTerm
      rcases hdec with h11 | ⟨h12, h13⟩
      · rw [h11]; ring
      · rw [h12, h13]; ring
  · intro P S hV hS
    rcases hV with ⟨hAA, hAGs, hAGf, haA, haGs, haGf, _, _, hC3, _, _, _, _, hC8, _, hC10, _, _, _, _, _⟩
    rcases hS with ⟨hs1, _, _, hs4, hs5⟩
    have hdPV : 1 < deltaPV P S.s5 := by
      unfold deltaPV
      have hneg : (P.AGf / P.aGf) * P.C10 * S.s5 < 0 := by
        have h1 : P.AGf / P.aGf < 0 := div_neg_of_neg_of_pos hAGf haGf
        have h2 : 0 < P.C10 * S.s5 := mul_pos hC10 hs5
        nlinarith
      linarith
    have hdet0 : (jacobian10D P S).det =
        deepJRChar P S 0 * superficialPINGChar P S 0 - crossLaminarTerm P S 0 := by
      have hneg : (0 : ℝ) • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) - jacobian10D P S =
          (-1 : ℝ) • jacobian10D P S := by
        simp
      have hcard : Fintype.card (Fin 5 ⊕ Fin 5) = 10 := by decide
      have h1 : ((0 : ℝ) • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) - jacobian10D P S).det =
          (jacobian10D P S).det := by
        rw [hneg, Matrix.det_smul, hcard]
        norm_num
      rw [← h1]
      unfold jacobian10D
      rw [det_block_second_order, det_Q5_formula]
    have hdet_eq : (jacobian10D P S).det =
        P.aA ^ 4 * P.AA ^ 2 * P.aGs ^ 2 * P.aGf ^ 2 * P.C3 * P.C8 *
          S.s1 * S.s4 * deltaPV P S.s5 * eqMapJacDet P S := by
      rw [hdet0]
      unfold deepJRChar superficialPINGChar crossLaminarTerm eqMapJacDet deltaPV
      simp only [zero_add]
      have hneaA : P.aA ≠ 0 := ne_of_gt haA
      have hneAA : P.AA ≠ 0 := ne_of_gt hAA
      have hneaGs : P.aGs ≠ 0 := ne_of_gt haGs
      have hneaGf : P.aGf ≠ 0 := ne_of_gt haGf
      have hneC3 : P.C3 ≠ 0 := ne_of_gt hC3
      have hneC8 : P.C8 ≠ 0 := ne_of_gt hC8
      have hnes1 : S.s1 ≠ 0 := ne_of_gt hs1
      have hnes4 : S.s4 ≠ 0 := ne_of_gt hs4
      have hnePV : 1 - P.AGf / P.aGf * P.C10 * S.s5 ≠ 0 := by
        unfold deltaPV at hdPV; linarith
      have hnePV2 : P.aGf - P.AGf * S.s5 * P.C10 ≠ 0 := by
        have hneg : 0 < -P.AGf := by linarith
        have hprod : 0 < (-P.AGf) * S.s5 * P.C10 := by positivity
        linarith
      field_simp [hneaA, hneAA, hneaGs, hneaGf, hneC3, hneC8, hnes1, hnes4, hnePV, hnePV2]
      ring
    refine ⟨hdPV, hdet_eq, ?_⟩
    rw [hdet_eq]
    have hfac_pos : 0 < P.aA ^ 4 * P.AA ^ 2 * P.aGs ^ 2 * P.aGf ^ 2 * P.C3 * P.C8 *
        S.s1 * S.s4 * deltaPV P S.s5 := by
      have hdPV_pos : 0 < deltaPV P S.s5 := by linarith
      positivity
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h0 | h1
      · linarith
      · exact h1
    · intro h; rw [h, mul_zero]
  · intro P S
    obtain ⟨hm, hd⟩ := laNMMCharPoly_monic_deg P S
    refine ⟨hm, hd, ?_⟩
    intro k m qs ls hqs hls hfac
    have hne : laNMMCharPoly P S ≠ 0 := hm.ne_zero
    rw [hfac] at hne
    have hne1 : (∏ i : Fin k, qs i) ≠ 0 := left_ne_zero_of_mul hne
    have hne2 : (∏ j : Fin m, ls j) ≠ 0 := right_ne_zero_of_mul hne
    have hq_ne : ∀ i ∈ (Finset.univ : Finset (Fin k)), qs i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne1
    have hl_ne : ∀ j ∈ (Finset.univ : Finset (Fin m)), ls j ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne2
    have hdeg_eq : (laNMMCharPoly P S).natDegree = 2 * k + m := by
      rw [hfac, natDegree_mul hne1 hne2, natDegree_prod _ _ hq_ne, natDegree_prod _ _ hl_ne]
      simp [hqs, hls, mul_comm]
    have hsum : 2 * k + m = 10 := by omega
    exact ⟨hsum, by omega⟩
  · rw [trace_jacobian10D]
    unfold table1LaNMM
    norm_num

/-! ### Theorem 4 Proof: Quartic Routh-Hurwitz & Verbatim Eq. (5j) Destabilization -/

private lemma monic_cubic_has_real_root (a b c : ℝ) :
    ∃ r : ℝ, r ^ 3 + a * r ^ 2 + b * r + c = 0 := by
  set f : ℝ → ℝ := fun x => x ^ 3 + a * x ^ 2 + b * x + c
  set M : ℝ := 1 + |a| + |b| + |c|
  have hM1 : 1 ≤ M := by
    dsimp only [M]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hb_le : |b| * M ≤ |b| * M ^ 2 := mul_le_mul_of_nonneg_left hM2 (abs_nonneg b)
  have hc_le : |c| ≤ |c| * M ^ 2 := by nlinarith [abs_nonneg c]
  have hsum : |a| * M ^ 2 + |b| * M + |c| ≤ (M - 1) * M ^ 2 := by
    have hMsub : M - 1 = |a| + |b| + |c| := by dsimp only [M]; ring
    rw [hMsub]; nlinarith
  have hfM : 0 < f M := by
    dsimp only [f]
    have h1 : -(|a| * M ^ 2) ≤ a * M ^ 2 := by
      have := neg_abs_le a; nlinarith [sq_nonneg M]
    have h2 : -(|b| * M) ≤ b * M := by
      have := neg_abs_le b; nlinarith
    have h3 : -|c| ≤ c := neg_abs_le c
    nlinarith
  have hfnegM : f (-M) < 0 := by
    dsimp only [f]
    have h1 : a * (-M) ^ 2 ≤ |a| * M ^ 2 := by
      have := le_abs_self a; nlinarith [sq_nonneg M]
    have h2 : b * (-M) ≤ |b| * M := by
      have := neg_le_abs b; nlinarith
    have h3 : c ≤ |c| := le_abs_self c
    nlinarith
  have hcont : ContinuousOn f (Set.Icc (-M) M) := (by fun_prop : Continuous f).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) := ⟨le_of_lt hfnegM, le_of_lt hfM⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont hmem
  exact ⟨r, hr⟩

private lemma real_quartic_factor (c3 c2 c1 c0 : ℝ) :
    ∃ p1 q1 p2 q2 : ℝ,
      c3 = p1 + p2 ∧
      c2 = q1 + q2 + p1 * p2 ∧
      c1 = p1 * q2 + p2 * q1 ∧
      c0 = q1 * q2 := by
  set PC : Polynomial ℂ :=
    X ^ 4 + C (c3 : ℂ) * X ^ 3 + C (c2 : ℂ) * X ^ 2 + C (c1 : ℂ) * X + C (c0 : ℂ)
  have hdeg : PC.degree ≠ 0 := by
    have hrem : (C (c3 : ℂ) * X ^ 3 + C (c2 : ℂ) * X ^ 2 + C (c1 : ℂ) * X + C (c0 : ℂ)).natDegree ≤ 3 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
        · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    have hnd : PC.natDegree = 4 := by
      have hrewrite : PC = X ^ 4 + (C (c3 : ℂ) * X ^ 3 + C (c2 : ℂ) * X ^ 2 + C (c1 : ℂ) * X + C (c0 : ℂ)) := by
        dsimp only [PC]; ring
      rw [hrewrite, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
    have hPC_ne : PC ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hnd; omega
    rw [Polynomial.degree_eq_natDegree hPC_ne, hnd]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC hdeg
  have hz_eval : quarticEvalC c3 c2 c1 c0 z = 0 := by
    rw [Polynomial.IsRoot] at hz
    dsimp only [PC] at hz
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hz
    exact hz
  by_cases him : z.im = 0
  · set r1 : ℝ := z.re
    have hz_eq : z = (r1 : ℂ) := Complex.ext rfl (by simp [him])
    have hr1 : r1 ^ 4 + c3 * r1 ^ 3 + c2 * r1 ^ 2 + c1 * r1 + c0 = 0 := by
      rw [hz_eq] at hz_eval
      unfold quarticEvalC at hz_eval
      have hcast : ((r1 ^ 4 + c3 * r1 ^ 3 + c2 * r1 ^ 2 + c1 * r1 + c0 : ℝ) : ℂ) = 0 := by
        push_cast; exact hz_eval
      exact Complex.ofReal_eq_zero.mp hcast
    set a := c3 + r1
    set b := c2 + r1 * a
    set d := c1 + r1 * b
    obtain ⟨r2, hr2⟩ := monic_cubic_has_real_root a b d
    set p2 := a + r2
    set q2 := b + r2 * p2
    refine ⟨-(r1 + r2), r1 * r2, p2, q2, ?_, ?_, ?_, ?_⟩
    · dsimp only [p2, a]; ring
    · dsimp only [q2, p2, b, a]; ring
    · dsimp only [q2, p2, b, a]
      have hd_eq : r2 ^ 3 + a * r2 ^ 2 + b * r2 + d = 0 := hr2
      dsimp only [d, b, a] at hd_eq ⊢
      linarith
    · dsimp only [q2, p2, b, a]
      have hd_eq : r2 ^ 3 + a * r2 ^ 2 + b * r2 + d = 0 := hr2
      dsimp only [d, b, a] at hd_eq
      have : r1 * (r2 ^ 3 + (c3 + r1) * r2 ^ 2 + (c2 + r1 * (c3 + r1)) * r2 +
          (c1 + r1 * (c2 + r1 * (c3 + r1)))) = 0 := by rw [hd_eq, mul_zero]
      linarith
  · set p1 : ℝ := -(2 * z.re)
    set q1 : ℝ := z.re ^ 2 + z.im ^ 2
    have hq1_root : z ^ 2 + (p1 : ℂ) * z + (q1 : ℂ) = 0 := by
      apply Complex.ext
      · simp [sq, p1, q1]; ring
      · simp [sq, p1, q1]; ring
    set p2 : ℝ := c3 - p1
    set q2 : ℝ := c2 - q1 - p1 * p2
    set u : ℝ := c1 - (p1 * q2 + p2 * q1)
    set v : ℝ := c0 - q1 * q2
    have hdiv : quarticEvalC c3 c2 c1 c0 z =
        (z ^ 2 + (p1 : ℂ) * z + (q1 : ℂ)) * (z ^ 2 + (p2 : ℂ) * z + (q2 : ℂ)) +
          (u : ℂ) * z + (v : ℂ) := by
      unfold quarticEvalC
      have hc3 : (c3 : ℂ) = (p1 : ℂ) + (p2 : ℂ) := by
        exact_mod_cast (show c3 = p1 + p2 by dsimp [p2]; ring)
      have hc2 : (c2 : ℂ) = (q1 : ℂ) + (q2 : ℂ) + (p1 : ℂ) * (p2 : ℂ) := by
        exact_mod_cast (show c2 = q1 + q2 + p1 * p2 by dsimp [q2]; ring)
      have hc1 : (c1 : ℂ) = (p1 : ℂ) * (q2 : ℂ) + (p2 : ℂ) * (q1 : ℂ) + (u : ℂ) := by
        exact_mod_cast (show c1 = p1 * q2 + p2 * q1 + u by dsimp [u]; ring)
      have hc0 : (c0 : ℂ) = (q1 : ℂ) * (q2 : ℂ) + (v : ℂ) := by
        exact_mod_cast (show c0 = q1 * q2 + v by dsimp [v]; ring)
      rw [hc3, hc2, hc1, hc0]
      ring
    rw [hz_eval, hq1_root, zero_mul, zero_add] at hdiv
    have hrem : (u : ℂ) * z + (v : ℂ) = 0 := hdiv.symm
    have hu_im : u * z.im = 0 := by
      have := congrArg Complex.im hrem; simpa using this
    have hu : u = 0 := (mul_eq_zero.mp hu_im).resolve_right him
    have hv_re : v = 0 := by
      have := congrArg Complex.re hrem; simpa [hu] using this
    refine ⟨p1, q1, p2, q2, ?_, ?_, ?_, ?_⟩
    · dsimp only [p2]; ring
    · dsimp only [q2]; ring
    · dsimp only [u] at hu; linarith
    · dsimp only [v] at hv_re; linarith

private lemma quad_hurwitz_iff (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → z.re < 0) ↔ (0 < p ∧ 0 < q) := by
  constructor
  · intro h
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
    · set d := Real.sqrt (p ^ 2 - 4 * q)
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
      set r1 : ℝ := (-p + d) / 2
      set r2 : ℝ := (-p - d) / 2
      have h1 : ((r1 : ℂ) ^ 2 + (p : ℂ) * (r1 : ℂ) + (q : ℂ)) = 0 := by
        have hr : r1 ^ 2 + p * r1 + q = 0 := by dsimp only [r1]; nlinarith
        exact_mod_cast hr
      have h2 : ((r2 : ℂ) ^ 2 + (p : ℂ) * (r2 : ℂ) + (q : ℂ)) = 0 := by
        have hr : r2 ^ 2 + p * r2 + q = 0 := by dsimp only [r2]; nlinarith
        exact_mod_cast hr
      have hr1_neg : r1 < 0 := by simpa using h (r1 : ℂ) h1
      have hr2_neg : r2 < 0 := by simpa using h (r2 : ℂ) h2
      have hp : 0 < p := by dsimp only [r1, r2] at hr1_neg hr2_neg; linarith
      have hq : 0 < q := by
        have hd_lt : d < p := by dsimp only [r1] at hr1_neg; linarith
        nlinarith
      exact ⟨hp, hq⟩
    · push Not at hdisc
      set d := Real.sqrt (4 * q - p ^ 2)
      have hd_sq : d ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
      set z : ℂ := ⟨-p / 2, d / 2⟩
      have hz : z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 := by
        apply Complex.ext
        · simp [sq, z]; nlinarith
        · simp [sq, z]; ring
      have hre : -p / 2 < 0 := h z hz
      exact ⟨by linarith, by nlinarith [sq_nonneg p]⟩
  · rintro ⟨hp, hq⟩ z hz
    by_cases him : z.im = 0
    · have hre : z.re ^ 2 + p * z.re + q = 0 := by
        have := congrArg Complex.re hz
        simp [sq, him] at this
        linarith
      by_contra hge
      push Not at hge
      nlinarith
    · have him_eq : (2 * z.re + p) * z.im = 0 := by
        have := congrArg Complex.im hz
        simp [sq] at this
        linarith
      have h2 : 2 * z.re + p = 0 := (mul_eq_zero.mp him_eq).resolve_right him
      linarith

private lemma quartic_imag_eval (c3 c2 c1 c0 w : ℝ) :
    quarticEvalC c3 c2 c1 c0 (Complex.I * (w : ℂ)) =
      ((w ^ 4 - c2 * w ^ 2 + c0 : ℝ) : ℂ) +
        Complex.I * ((c1 * w - c3 * w ^ 3 : ℝ) : ℂ) := by
  unfold quarticEvalC
  apply Complex.ext
  · simp [pow_succ]; ring
  · simp [pow_succ]; ring

private lemma ofReal_add_I_mul_eq_zero {a b : ℝ}
    (h : (a : ℂ) + Complex.I * (b : ℂ) = 0) : a = 0 ∧ b = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.zero_im, zero_add, mul_zero, one_mul] at him
  exact ⟨hre, him⟩

private lemma quartic_imag_root_eq (c3 c2 c1 c0 omega : ℝ) (hw : omega ≠ 0)
    (h : quarticEvalC c3 c2 c1 c0 (Complex.I * (omega : ℂ)) = 0) :
    c1 = c3 * omega ^ 2 ∧ quarticH3 c3 c2 c1 c0 = 0 := by
  rw [quartic_imag_eval] at h
  obtain ⟨hre0, him0⟩ := ofReal_add_I_mul_eq_zero h
  have hc1 : c1 = c3 * omega ^ 2 := by
    have : (c1 - c3 * omega ^ 2) * omega = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hw
    linarith
  refine ⟨hc1, ?_⟩
  unfold quarticH3
  rw [hc1]
  nlinarith [hre0]

private lemma quartic_routh_hurwitz (c3 c2 c1 c0 : ℝ) :
    ((∀ z : ℂ, quarticEvalC c3 c2 c1 c0 z = 0 → z.re < 0) ↔
      (0 < c3 ∧ 0 < c1 ∧ 0 < c0 ∧ 0 < quarticH3 c3 c2 c1 c0)) ∧
    (0 < c3 → 0 < c1 → 0 < c0 → quarticH3 c3 c2 c1 c0 < 0 →
      ∃ z : ℂ, quarticEvalC c3 c2 c1 c0 z = 0 ∧ 0 < z.re) := by
  obtain ⟨p1, q1, p2, q2, hc3, hc2, hc1, hc0⟩ := real_quartic_factor c3 c2 c1 c0
  have hfacC : ∀ z : ℂ, quarticEvalC c3 c2 c1 c0 z =
      (z ^ 2 + (p1 : ℂ) * z + (q1 : ℂ)) * (z ^ 2 + (p2 : ℂ) * z + (q2 : ℂ)) := by
    intro z
    unfold quarticEvalC
    rw [hc3, hc2, hc1, hc0]
    push_cast
    ring
  have hH3 : quarticH3 c3 c2 c1 c0 =
      p1 * p2 * ((q1 - q2) ^ 2 + (p1 + p2) * (p1 * q2 + p2 * q1)) := by
    unfold quarticH3
    rw [hc3, hc2, hc1, hc0]
    ring
  have hiff : (∀ z : ℂ, quarticEvalC c3 c2 c1 c0 z = 0 → z.re < 0) ↔
      (0 < c3 ∧ 0 < c1 ∧ 0 < c0 ∧ 0 < quarticH3 c3 c2 c1 c0) := by
    constructor
    · intro hall
      have h1 : 0 < p1 ∧ 0 < q1 := (quad_hurwitz_iff p1 q1).mp fun z hz =>
        hall z (by rw [hfacC, hz, zero_mul])
      have h2 : 0 < p2 ∧ 0 < q2 := (quad_hurwitz_iff p2 q2).mp fun z hz =>
        hall z (by rw [hfacC, hz, mul_zero])
      refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
      rw [hH3]
      have hpos1 : 0 < p1 * p2 := mul_pos h1.1 h2.1
      have hpos2 : 0 < (q1 - q2) ^ 2 + (p1 + p2) * (p1 * q2 + p2 * q1) := by
        have hp_sum : 0 < p1 + p2 := add_pos h1.1 h2.1
        have hcross : 0 < p1 * q2 + p2 * q1 := add_pos (mul_pos h1.1 h2.2) (mul_pos h2.1 h1.2)
        have hprod : 0 < (p1 + p2) * (p1 * q2 + p2 * q1) := mul_pos hp_sum hcross
        linarith [sq_nonneg (q1 - q2)]
      exact mul_pos hpos1 hpos2
    · rintro ⟨hc3p, hc1p, hc0p, hH3p⟩
      have hbr : 0 < (q1 - q2) ^ 2 + (p1 + p2) * (p1 * q2 + p2 * q1) := by
        rw [← hc3, ← hc1]; nlinarith [sq_nonneg (q1 - q2)]
      have hp12 : 0 < p1 * p2 := by
        rw [hH3] at hH3p
        by_contra hle
        push Not at hle
        have : p1 * p2 * ((q1 - q2) ^ 2 + (p1 + p2) * (p1 * q2 + p2 * q1)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hbr)
        linarith
      have hp1 : 0 < p1 := by
        by_contra hle; push Not at hle; nlinarith
      have hp2 : 0 < p2 := by
        by_contra hle; push Not at hle; nlinarith
      have hq12 : 0 < q1 * q2 := by rwa [← hc0]
      have hq1 : 0 < q1 := by
        by_contra hle; push Not at hle
        have hq2_le : q2 ≤ 0 := by nlinarith
        nlinarith
      have hq2 : 0 < q2 := by
        by_contra hle; push Not at hle; nlinarith
      intro z hz
      rw [hfacC, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · exact (quad_hurwitz_iff p1 q1).mpr ⟨hp1, hq1⟩ z h1
      · exact (quad_hurwitz_iff p2 q2).mpr ⟨hp2, hq2⟩ z h2
  refine ⟨hiff, ?_⟩
  intro hc3p hc1p hc0p hH3n
  by_contra hno
  push Not at hno
  have hlt : ∀ z : ℂ, quarticEvalC c3 c2 c1 c0 z = 0 → z.re < 0 := by
    intro z hz
    have hle := hno z hz
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hz_eq : z = Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [heq]
      rw [hz_eq] at hz
      by_cases hw : z.im = 0
      · rw [hw, Complex.ofReal_zero, mul_zero] at hz
        unfold quarticEvalC at hz
        have : c0 = 0 := by
          have := congrArg Complex.re hz; simpa using this
        linarith
      · have hH0 := (quartic_imag_root_eq c3 c2 c1 c0 z.im hw hz).2
        linarith
  have hpos := (hiff.mp hlt).2.2.2
  linarith

private lemma trace_jacobian10DVerbatim (P : LaNMMParams) (S : SlopeVec) :
    Matrix.trace (jacobian10DVerbatim P S) = -(6 * P.aA + 2 * P.aGs) := by
  unfold jacobian10DVerbatim rateDiagVerb Matrix.trace Matrix.diag
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Finset.sum_const_zero, zero_add, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply_eq, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma real_quartic_pos_root_of_neg_const (c3 c2 c1 c0 : ℝ) (hc0 : c0 < 0) :
    ∃ x : ℝ, 0 < x ∧ quarticEvalC c3 c2 c1 c0 (x : ℂ) = 0 := by
  set f : ℝ → ℝ := fun x => x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0
  set M : ℝ := 1 + |c3| + |c2| + |c1| + |c0|
  have hM1 : 1 ≤ M := by
    dsimp only [M]; linarith [abs_nonneg c3, abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hsum : |c3| * M ^ 3 + |c2| * M ^ 2 + |c1| * M + |c0| ≤ (M - 1) * M ^ 3 := by
    have hMsub : M - 1 = |c3| + |c2| + |c1| + |c0| := by dsimp only [M]; ring
    rw [hMsub]
    have h1 : |c2| * M ^ 2 ≤ |c2| * M ^ 3 := mul_le_mul_of_nonneg_left hM3 (abs_nonneg c2)
    have h2 : |c1| * M ≤ |c1| * M ^ 3 := mul_le_mul_of_nonneg_left (hM2.trans hM3) (abs_nonneg c1)
    have h3 : |c0| ≤ |c0| * M ^ 3 := by nlinarith [abs_nonneg c0]
    nlinarith
  have hfM : 0 < f M := by
    dsimp only [f]
    have h3 : -(|c3| * M ^ 3) ≤ c3 * M ^ 3 := by
      have := neg_abs_le c3; nlinarith [show 0 ≤ M ^ 3 by positivity]
    have h2 : -(|c2| * M ^ 2) ≤ c2 * M ^ 2 := by
      have := neg_abs_le c2; nlinarith [sq_nonneg M]
    have h1 : -(|c1| * M) ≤ c1 * M := by
      have := neg_abs_le c1; nlinarith
    have h0 : -|c0| ≤ c0 := neg_abs_le c0
    nlinarith [show 0 < M ^ 3 by positivity]
  have hf0 : f 0 < 0 := by dsimp only [f]; linarith
  have hcont : ContinuousOn f (Set.Icc 0 M) := (by fun_prop : Continuous f).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (f 0) (f M) := ⟨hf0, hfM⟩
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ M) hcont hmem
  refine ⟨x, hx_mem.1, ?_⟩
  unfold quarticEvalC
  exact_mod_cast hfx

theorem solution_verbatim_eq5j_destabilization_audit :
    StatementVerbatimEq5jDestabilizationAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c3 c2 c1 c0
    exact quartic_routh_hurwitz c3 c2 c1 c0
  · intro P S
    rw [trace_jacobian10DVerbatim, trace_jacobian10D]
    exact ⟨rfl, by ring⟩
  · intro P y5 y10 t hV hy5 hy10
    rcases hV with ⟨_, _, _, _, _, haGf, _, _, _, _, _, _, _, _, _, hC10, _, _, _, _, hr⟩
    have hterm1 : HasDerivAt (fun u => (1 + 2 * P.aGf) / 2 * (y10 u) ^ 2)
        ((1 + 2 * P.aGf) * y10 t *
          ((P.aGf * P.AGf * sigma P.phi0 P.r P.v0 (P.C10 * y5 t) - P.aGf ^ 2 * y5 t) /
            (1 + 2 * P.aGf))) t := by
      have hsq := hy10.pow 2
      refine hasDerivAt_eq (hsq.const_mul ((1 + 2 * P.aGf) / 2)) (fun _ => rfl) ?_
      ring
    have hterm2 : HasDerivAt (fun u => P.aGf ^ 2 / 2 * (y5 u) ^ 2)
        (P.aGf ^ 2 * y5 t * y10 t) t := by
      have hsq := hy5.pow 2
      refine hasDerivAt_eq (hsq.const_mul (P.aGf ^ 2 / 2)) (fun _ => rfl) ?_
      ring
    have hterm3 : HasDerivAt
        (fun u => P.aGf * P.AGf * (2 * P.phi0 / (P.r * P.C10)) *
          Real.log (1 + Real.exp (P.r * (P.C10 * y5 u - P.v0))))
        (P.aGf * P.AGf * sigma P.phi0 P.r P.v0 (P.C10 * y5 t) * y10 t) t := by
      have harg : HasDerivAt (fun u => P.r * (P.C10 * y5 u - P.v0))
          (P.r * P.C10 * y10 t) t := by
        have h1 : HasDerivAt (fun u => P.C10 * y5 u - P.v0) (P.C10 * y10 t) t :=
          hasDerivAt_eq ((hy5.const_mul P.C10).sub (hasDerivAt_const t P.v0)) (fun _ => rfl) (by ring)
        exact hasDerivAt_eq (h1.const_mul P.r) (fun _ => rfl) (by ring)
      have hden_d : HasDerivAt (fun u => 1 + Real.exp (P.r * (P.C10 * y5 u - P.v0)))
          (Real.exp (P.r * (P.C10 * y5 t - P.v0)) * (P.r * P.C10 * y10 t)) t :=
        hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).add harg.exp) (fun _ => rfl) (by ring)
      have hpos : 1 + Real.exp (P.r * (P.C10 * y5 t - P.v0)) ≠ 0 := ne_of_gt (by positivity)
      have hlog := hden_d.log hpos
      refine hasDerivAt_eq (hlog.const_mul (P.aGf * P.AGf * (2 * P.phi0 / (P.r * P.C10))))
        (fun _ => rfl) ?_
      unfold sigma
      have hner : P.r ≠ 0 := ne_of_gt hr
      have hneC10 : P.C10 ≠ 0 := ne_of_gt hC10
      have hneg_exp : Real.exp (P.r * (P.v0 - P.C10 * y5 t)) =
          (Real.exp (P.r * (P.C10 * y5 t - P.v0)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg_exp]
      have hexp_ne : Real.exp (P.r * (P.C10 * y5 t - P.v0)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hden2 : 1 + (Real.exp (P.r * (P.C10 * y5 t - P.v0)))⁻¹ ≠ 0 := ne_of_gt (by positivity)
      field_simp [hner, hneC10, hpos, hexp_ne, hden2]
      ring
    refine hasDerivAt_eq ((hterm1.add hterm2).sub hterm3) (fun _ => rfl) ?_
    have hd : 1 + 2 * P.aGf ≠ 0 := ne_of_gt (by linarith)
    field_simp [hd]
    ring
  · intro P s4 s5 hV hC7 hs4 hs5
    rcases hV with ⟨hAA, _, hAGf, haA, _, haGf, _, _, _, _, _, _, _, _, hC9, hC10, _, _, _, _, _⟩
    have hd_pos : 0 < 1 + 2 * P.aGf := by linarith
    have hd_ne : 1 + 2 * P.aGf ≠ 0 := ne_of_gt hd_pos
    have hH3 : quarticH3 (pingVerbC3 P) (pingVerbC2 P s4 s5) (pingVerbC1 P s5) (pingVerbC0 P s4 s5) =
        -(4 * P.aA ^ 2 * pingGamma P s4 s5 / (1 + 2 * P.aGf)) := by
      unfold quarticH3 pingVerbC3 pingVerbC2 pingVerbC1 pingVerbC0
      field_simp [hd_ne]
      ring
    have hgam_pos : 0 < pingGamma P s4 s5 := by
      unfold pingGamma
      have hAGf_pos : 0 < -P.AGf := by linarith
      positivity
    have hH3_neg : quarticH3 (pingVerbC3 P) (pingVerbC2 P s4 s5) (pingVerbC1 P s5) (pingVerbC0 P s4 s5) < 0 := by
      rw [hH3]
      have : 0 < 4 * P.aA ^ 2 * pingGamma P s4 s5 / (1 + 2 * P.aGf) := by positivity
      linarith
    have hc3_pos : 0 < pingVerbC3 P := by unfold pingVerbC3; linarith
    have hc1_pos : 0 < pingVerbC1 P s5 := by
      unfold pingVerbC1 pingBeta
      have hAGf_pos : 0 < -P.AGf := by linarith
      positivity
    have hstrict_of_ne : pingVerbC0 P s4 s5 ≠ 0 →
        ∃ z : ℂ, pingVerbCharC P s4 s5 z = 0 ∧ 0 < z.re := by
      intro hne0
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · obtain ⟨x, hx_pos, hx_rt⟩ := real_quartic_pos_root_of_neg_const
          (pingVerbC3 P) (pingVerbC2 P s4 s5) (pingVerbC1 P s5) (pingVerbC0 P s4 s5) hneg
        exact ⟨(x : ℂ), hx_rt, by simpa using hx_pos⟩
      · exact (quartic_routh_hurwitz _ _ _ _).2 hc3_pos hc1_pos hpos hH3_neg
    refine ⟨hH3, hH3_neg, ?_, hstrict_of_ne⟩
    by_cases h0 : pingVerbC0 P s4 s5 = 0
    · refine ⟨0, ?_, le_refl 0⟩
      unfold pingVerbCharC quarticEvalC
      simp [h0]
    · obtain ⟨z, hz, hre⟩ := hstrict_of_ne h0
      exact ⟨z, hz, le_of_lt hre⟩
  · refine ⟨by unfold table1LaNMM; norm_num, ?_, ?_, ?_⟩
    · rw [trace_jacobian10DVerbatim]; unfold table1LaNMM; norm_num
    · unfold pingCharC
      refine (quartic_routh_hurwitz _ _ _ _).1.mpr ?_
      unfold quarticH3 pingC3 pingC2 pingC1 pingC0 pingAlpha pingBeta pingGamma table1LaNMM
      norm_num
    · unfold pingVerbCharC
      refine (quartic_routh_hurwitz _ _ _ _).2 ?_ ?_ ?_ ?_
      · unfold pingVerbC3 table1LaNMM; norm_num
      · unfold pingVerbC1 pingBeta table1LaNMM; norm_num
      · unfold pingVerbC0 pingAlpha pingBeta pingGamma table1LaNMM; norm_num
      · unfold quarticH3 pingVerbC3 pingVerbC2 pingVerbC1 pingVerbC0
          pingAlpha pingBeta pingGamma table1LaNMM
        norm_num

/-! ### Theorem 5 Proof: PV Dysfunction Gamma Extinction & Alpha-Gamma Separation -/

private lemma ping_H3_sos (P : LaNMMParams) (s4 s5 : ℝ) :
    quarticH3 (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) =
      4 * P.aA * P.aGf * ((P.aA + P.aGf) ^ 2 - pingAlpha P s4 - pingBeta P s5) ^ 2 +
        4 * (P.aA + P.aGf) ^ 2 * P.aA * P.aGf * (-P.AGf) * s5 *
          (4 * P.aGf * P.C10 - P.AA * P.C7 * P.C9 * s4) := by
  unfold quarticH3 pingC3 pingC2 pingC1 pingC0 pingAlpha pingBeta pingGamma
  ring

theorem solution_pv_dysfunction_gamma_extinction_and_frequency_bands :
    StatementPVDysfunctionGammaExtinctionAndFrequencyBands := by
  refine ⟨ping_H3_sos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hV hC7lt v4 v5 omega
    rcases hV with ⟨hAA, _, hAGf, haA, _, haGf, _, _, _, _, _, _, hC7nn, _, hC9, hC10, _, _, _, hphi, hr⟩
    set s4 := sigmaDeriv P.phi0 P.r P.v0P2 v4
    set s5 := sigmaDeriv P.phi0 P.r P.v0 v5
    have hs4_pos : 0 < s4 := sigmaDeriv_pos hphi hr
    have hs5_pos : 0 < s5 := sigmaDeriv_pos hphi hr
    have hs4_le : s4 ≤ P.phi0 * P.r / 2 := sigmaDeriv_le_max hphi hr
    have hAGf_pos : 0 < -P.AGf := by linarith
    have hden_pos : 0 < P.phi0 * P.r * P.AA * P.C9 := by positivity
    unfold pingC7Extinct at hC7lt
    have hC7_mul : P.C7 * (P.phi0 * P.r * P.AA * P.C9) < 8 * P.aGf * P.C10 :=
      (lt_div_iff₀ hden_pos).mp hC7lt
    have hdiff_pos : 0 < 4 * P.aGf * P.C10 - P.AA * P.C7 * P.C9 * s4 := by
      have h1 : P.AA * P.C7 * P.C9 * s4 ≤ P.AA * P.C7 * P.C9 * (P.phi0 * P.r / 2) := by
        have hfac : 0 ≤ P.AA * P.C7 * P.C9 := by positivity
        exact mul_le_mul_of_nonneg_left hs4_le hfac
      linarith
    have hH3_pos : 0 < quarticH3 (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) := by
      rw [ping_H3_sos]
      have hsq : 0 ≤ 4 * P.aA * P.aGf * ((P.aA + P.aGf) ^ 2 - pingAlpha P s4 - pingBeta P s5) ^ 2 := by
        positivity
      have h2 : 0 < 4 * (P.aA + P.aGf) ^ 2 * P.aA * P.aGf * (-P.AGf) * s5 *
          (4 * P.aGf * P.C10 - P.AA * P.C7 * P.C9 * s4) := by positivity
      linarith
    refine ⟨hH3_pos, ?_⟩
    intro hw hroot
    have hH0 := (quartic_imag_root_eq _ _ _ _ omega hw hroot).2
    linarith
  · intro P hV hC7gt
    dsimp only
    intro hpos hle
    rcases hV with ⟨hAA, _, hAGf, haA, _, haGf, _, _, _, _, _, _, _, _, hC9, hC10, _, _, _, hphi, hr⟩
    have hAGf_pos : 0 < -P.AGf := by linarith
    set smax := sigmaSlopeMax P
    have hsmax_pos : 0 < smax := by unfold smax sigmaSlopeMax; positivity
    set s5 := ((P.aA + P.aGf) ^ 2 - pingAlpha P smax) / (P.aGf * (-P.AGf) * P.C10)
    have hden5 : 0 < P.aGf * (-P.AGf) * P.C10 := by positivity
    have hs5_pos : 0 < s5 := div_pos hpos hden5
    have hs5_le : s5 ≤ smax := by
      dsimp only [s5]
      rw [div_le_iff₀ hden5]
      have hbm : pingBeta P smax = P.aGf * (-P.AGf) * P.C10 * smax := rfl
      linarith
    refine ⟨smax, s5, hsmax_pos, le_refl _, hs5_pos, hs5_le, ?_⟩
    rw [ping_H3_sos]
    have hbeta : pingBeta P s5 = (P.aA + P.aGf) ^ 2 - pingAlpha P smax := by
      unfold pingBeta
      dsimp only [s5]
      exact mul_div_cancel₀ _ (ne_of_gt hden5)
    rw [hbeta]
    have hzero : (P.aA + P.aGf) ^ 2 - pingAlpha P smax - ((P.aA + P.aGf) ^ 2 - pingAlpha P smax) = 0 := by
      ring
    rw [hzero]
    unfold pingC7Extinct at hC7gt
    have hden_pos : 0 < P.phi0 * P.r * P.AA * P.C9 := by positivity
    have hmul := (div_lt_iff₀ hden_pos).mp hC7gt
    have hneg : 4 * P.aGf * P.C10 - P.AA * P.C7 * P.C9 * smax < 0 := by
      unfold smax sigmaSlopeMax; linarith
    have hfac : 0 < 4 * (P.aA + P.aGf) ^ 2 * P.aA * P.aGf * (-P.AGf) * s5 := by positivity
    nlinarith
  · intro P s4 s5 z hV hC7 hs4 hs5
    rcases hV with ⟨hAA, _, hAGf, haA, _, haGf, _, _, _, _, _, hC6, _, _, _, hC10, _, _, _, _, _⟩
    have hfac : pingCharC P s4 s5 z =
        ((z + (P.aA : ℂ)) ^ 2 - (pingAlpha P s4 : ℂ)) *
          ((z + (P.aGf : ℂ)) ^ 2 + (pingBeta P s5 : ℂ)) := by
      unfold pingCharC quarticEvalC pingC3 pingC2 pingC1 pingC0 pingGamma
      rw [hC7]
      push_cast
      ring
    refine ⟨hfac, ?_⟩
    intro hz
    rw [hfac, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · left
      have hal : 0 ≤ pingAlpha P s4 := by unfold pingAlpha; positivity
      have him : 2 * (z.re + P.aA) * z.im = 0 := by
        have := congrArg Complex.im h1; simp [sq] at this; linarith
      have hre : (z.re + P.aA) ^ 2 - z.im ^ 2 - pingAlpha P s4 = 0 := by
        have := congrArg Complex.re h1; simp [sq] at this; linarith
      by_cases hzm : z.im = 0
      · exact hzm
      · exfalso
        have hre0 : z.re + P.aA = 0 := by
          have := (mul_eq_zero.mp him).resolve_right hzm
          linarith
        have hsq_pos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzm
        rw [hre0] at hre
        nlinarith
    · right
      have hAGf_pos : 0 < -P.AGf := by linarith
      have hbe : 0 ≤ pingBeta P s5 := by unfold pingBeta; positivity
      have him : 2 * (z.re + P.aGf) * z.im = 0 := by
        have := congrArg Complex.im h2; simp [sq] at this; linarith
      have hre : (z.re + P.aGf) ^ 2 - z.im ^ 2 + pingBeta P s5 = 0 := by
        have := congrArg Complex.re h2; simp [sq] at this; linarith
      by_cases hzm : z.im = 0
      · rw [hzm] at hre
        have : (z.re + P.aGf) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re + P.aGf)]
        have : z.re + P.aGf = 0 := sq_eq_zero_iff.mp this
        linarith
      · have := (mul_eq_zero.mp him).resolve_right hzm
        linarith
  · intro P s4 s5 omega hV hroot hw
    rcases hV with ⟨_, _, _, haA, _, haGf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    obtain ⟨hc1, hH0⟩ := quartic_imag_root_eq _ _ _ _ omega hw hroot
    have hc3_ne : pingC3 P ≠ 0 := by unfold pingC3; linarith
    refine ⟨?_, hH0⟩
    field_simp [hc3_ne]
    linarith
  · intro P s1 s2 s3 omega hV hs1 hs2 hs3
    rcases hV with ⟨hAA, hAGs, _, haA, haGs, _, hC1, hC2, _, hC4, hC5, _, _, _, _, _, _, _, _, _, _⟩
    have hps_ne : (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 ≠ 0 := by
      intro h0
      have h1 := sq_eq_zero_iff.mp h0
      have hre : P.aGs = 0 := by
        have := congrArg Complex.re h1; simpa using this
      linarith
    have hpA_ne : (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2 ≠ 0 := by
      intro h0
      have h1 := sq_eq_zero_iff.mp h0
      have hre : P.aA = 0 := by
        have := congrArg Complex.re h1; simpa using this
      linarith
    constructor
    · intro hC25 hw hroot
      unfold deepJRCharC at hroot
      dsimp only at hroot
      rw [hC25] at hroot
      set E : ℝ := P.C1 * P.C4 * (P.aA * P.AA * s1) * (P.aA * P.AA * s2)
      have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
      have hfac : ((Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2) ^ 2 *
          (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 -
          ((P.aA * P.AA * s1 : ℝ) : ℂ) *
            (((P.C1 * P.C4 : ℝ) : ℂ) * ((P.aA * P.AA * s2 : ℝ) : ℂ) *
              (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 +
            ((0 : ℝ) : ℂ) * ((P.aGs * P.AGs * s3 : ℝ) : ℂ) *
              (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2) =
          (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 *
            ((Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 4 - (E : ℂ)) := by
        dsimp only [E]; push_cast; ring
      rw [hfac, mul_eq_zero] at hroot
      have h4 : (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 4 - (E : ℂ) = 0 :=
        hroot.resolve_left hps_ne
      have hexp : (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 4 - (E : ℂ) =
          ((P.aA ^ 4 - 6 * P.aA ^ 2 * omega ^ 2 + omega ^ 4 - E : ℝ) : ℂ) +
            Complex.I * ((4 * P.aA * omega * (P.aA ^ 2 - omega ^ 2) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [pow_succ]; ring
        · simp [pow_succ]; ring
      rw [hexp] at h4
      obtain ⟨hre0, him0⟩ := ofReal_add_I_mul_eq_zero h4
      have hw2 : P.aA ^ 2 - omega ^ 2 = 0 := by
        have hne : 4 * P.aA * omega ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt haA)) hw
        exact (mul_eq_zero.mp him0).resolve_left hne
      have : omega ^ 2 = P.aA ^ 2 := by linarith
      rw [this] at hre0
      have ha4 : 0 < P.aA ^ 4 := by positivity
      nlinarith
    · intro hC14 hw
      unfold deepJRCharC
      dsimp only
      rw [hC14]
      set I_val : ℝ := P.C2 * P.C5 * P.aA * P.AA * P.aGs * (-P.AGs) * s1 * s3
      have hfac : ((Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2) ^ 2 *
          (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 -
          ((P.aA * P.AA * s1 : ℝ) : ℂ) *
            (((0 : ℝ) : ℂ) * ((P.aA * P.AA * s2 : ℝ) : ℂ) *
              (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 +
            ((P.C2 * P.C5 : ℝ) : ℂ) * ((P.aGs * P.AGs * s3 : ℝ) : ℂ) *
              (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2) =
          (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2 *
            ((Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2 *
              (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 + (I_val : ℂ)) := by
        dsimp only [I_val]; push_cast; ring
      rw [hfac, mul_eq_zero, or_iff_right hpA_ne]
      have hexp : (Complex.I * (omega : ℂ) + (P.aA : ℂ)) ^ 2 *
          (Complex.I * (omega : ℂ) + (P.aGs : ℂ)) ^ 2 + (I_val : ℂ) =
          (((P.aA ^ 2 - omega ^ 2) * (P.aGs ^ 2 - omega ^ 2) -
              4 * P.aA * P.aGs * omega ^ 2 + I_val : ℝ) : ℂ) +
            Complex.I * ((2 * omega * (P.aA + P.aGs) * (P.aA * P.aGs - omega ^ 2) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [sq]; ring
        · simp [sq]; ring
      rw [hexp]
      constructor
      · intro h0
        obtain ⟨hre0, him0⟩ := ofReal_add_I_mul_eq_zero h0
        have hne : 2 * omega * (P.aA + P.aGs) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hw) (by linarith)
        have hw2 : omega ^ 2 = P.aA * P.aGs := by
          have := (mul_eq_zero.mp him0).resolve_left hne; linarith
        refine ⟨hw2, ?_⟩
        rw [hw2] at hre0
        dsimp only [I_val] at hre0
        linarith
      · rintro ⟨hw2, hI⟩
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero]
          rw [hw2]
          dsimp only [I_val]
          linarith
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.zero_im, zero_add, mul_zero, one_mul]
          rw [hw2]
          ring
  · refine ⟨by unfold pingC7Extinct table1LaNMM; norm_num,
      by unfold pingAlpha sigmaSlopeMax table1LaNMM; norm_num, ?_,
      by unfold table1LaNMM; norm_num,
      by unfold table1LaNMM; norm_num,
      by unfold table1LaNMM; norm_num⟩
    intro s4 s5 hs4_0 hs4_m hs5_0 hs5_m
    unfold sigmaSlopeMax table1LaNMM at hs4_m hs5_m
    unfold pingC1 pingC3 pingAlpha pingBeta table1LaNMM
    constructor <;> linarith

end BioProblems.LaminarNeuralMassMultifrequency
