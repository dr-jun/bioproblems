import BioProblems.Statements.ParkinsonSTNDBSQuantitativeTheory

/-!
# Proofs for Quantitative Theory of Deep Brain Stimulation of the Subthalamic Nucleus for the Suppression of Pathological Rhythms in Parkinson's Disease

Complete machine-checked Lean 4 proofs for Eli J. Müller and Peter A. Robinson (2018),
*PLoS Computational Biology* 14(5): e1006217
(DOI:10.1371/journal.pcbi.1006217, PMC5993558, PMID:29813060).
-/

namespace BioProblems.ParkinsonSTNDBSQuantitativeTheory

/-! ## Elementary calculus, improper-integral, and monotone fixed-point helpers -/

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id)

private lemma tendsto_pow_mul_exp_neg_mul_atTop (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => t ^ n * Real.exp (-a * t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => (a * t) ^ n * Real.exp (-(a * t))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (Filter.tendsto_id.const_mul_atTop ha)
  have h2 := h1.const_mul (a ^ n)⁻¹
  simp only [mul_zero] at h2
  refine h2.congr (fun t => ?_)
  have hane : a ^ n ≠ 0 := pow_ne_zero n (ne_of_gt ha)
  rw [mul_pow, show -(a * t) = -a * t by ring]
  field_simp [hane]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hsub : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a / 2) * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    integrableOn_exp_neg_mul_Ioi (half_pos ha)
  have hlim : Filter.Tendsto (fun t : ℝ => t ^ n * Real.exp (-(a / 2) * t)) Filter.atTop (nhds 0) :=
    tendsto_pow_mul_exp_neg_mul_atTop n (half_pos ha)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let M0 : ℝ := max M 0
  have hcont : Continuous (fun t : ℝ => t ^ n * Real.exp (-(a / 2) * t)) :=
    (continuous_pow n).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn : ContinuousOn (fun t : ℝ => t ^ n * Real.exp (-(a / 2) * t)) (Set.Icc 0 M0))
  let B : ℝ := max (max C 1) 1
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => t ^ n * Real.exp (-a * t))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((continuous_pow n).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  refine (hsub.const_mul B).mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hexp_eq : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnorm : ‖t ^ n * Real.exp (-a * t)‖ =
      ‖t ^ n * Real.exp (-(a / 2) * t)‖ * Real.exp (-(a / 2) * t) := by
    rw [hexp_eq, ← mul_assoc, norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  rw [hnorm]
  have hfac : ‖t ^ n * Real.exp (-(a / 2) * t)‖ ≤ B := by
    by_cases hle : t ≤ M0
    · exact le_trans (hC t ⟨ht0, hle⟩) (le_trans (le_max_left C 1) (le_max_left _ 1))
    · have hge : M ≤ t := le_trans (le_max_left M 0) (le_of_not_ge hle)
      have hb := hM t hge
      rw [dist_zero_right] at hb
      exact le_trans (le_of_lt hb) (le_max_right _ 1)
  exact mul_le_mul_of_nonneg_right hfac (le_of_lt (Real.exp_pos _))

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  let F : ℝ → ℝ := fun u => -(1 / a) * Real.exp (-a * u)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-a * t)) t := by
    intro t _
    exact ((hasDerivAt_exp_mul (-a) t).const_mul (-(1 / a))).congr_deriv (by field_simp [ha0])
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h := (tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a))
    rw [mul_zero] at h
    exact h
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_exp_neg_mul_Ioi ha) htop
  have hF0 : F 0 = -(1 / a) := by simp [F]
  rw [hF0] at h
  linarith

private lemma integral_id_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-a * t) = 1 / a ^ 2 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  let F : ℝ → ℝ := fun u => -(u / a + 1 / a ^ 2) * Real.exp (-a * u)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -(u / a + 1 / a ^ 2)) (-(1 / a)) t := by
      have hu : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := (hasDerivAt_id' t).div_const a
      exact (hu.add_const (1 / a ^ 2)).neg
    exact (h1.fun_mul (hasDerivAt_exp_mul (-a) t)).congr_deriv (by field_simp [ha0]; ring)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => -(1 / a) * (u ^ 1 * Real.exp (-a * u)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_mul_exp_neg_mul_atTop 1 ha).const_mul (-(1 / a))
      rw [mul_zero] at h
      exact h
    have h2 : Filter.Tendsto (fun u : ℝ => -(1 / a ^ 2) * Real.exp (-a * u))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a ^ 2))
      rw [mul_zero] at h
      exact h
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr (fun u => by simp only [F, pow_one]; ring)
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    simpa [pow_one] using integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  have hF0 : F 0 = -(1 / a ^ 2) := by simp [F]
  rw [hF0] at h
  linarith

private lemma integral_sq_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-a * t) = 2 / a ^ 3 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  let F : ℝ → ℝ := fun u => -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * u)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t ^ 2 * Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3))
        (-(2 * t / a + 2 / a ^ 2)) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / a) (2 * t / a) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const a
      have hlin : HasDerivAt (fun u : ℝ => 2 * u / a ^ 2) (2 / a ^ 2) t := by
        exact (((hasDerivAt_id' t).const_mul 2).div_const (a ^ 2)).congr_deriv (by ring)
      exact ((hsq.fun_add hlin).add_const (2 / a ^ 3)).neg
    exact (h1.fun_mul (hasDerivAt_exp_mul (-a) t)).congr_deriv (by field_simp [ha0]; ring)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => -(1 / a) * (u ^ 2 * Real.exp (-a * u)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_mul_exp_neg_mul_atTop 2 ha).const_mul (-(1 / a))
      rw [mul_zero] at h; exact h
    have h2 : Filter.Tendsto (fun u : ℝ => -(2 / a ^ 2) * (u ^ 1 * Real.exp (-a * u)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_mul_exp_neg_mul_atTop 1 ha).const_mul (-(2 / a ^ 2))
      rw [mul_zero] at h; exact h
    have h3 : Filter.Tendsto (fun u : ℝ => -(2 / a ^ 3) * Real.exp (-a * u))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_exp_neg_mul_atTop ha).const_mul (-(2 / a ^ 3))
      rw [mul_zero] at h; exact h
    have hadd := (h1.add h2).add h3
    rw [add_zero, add_zero] at hadd
    exact hadd.congr (fun u => by simp only [F, pow_one]; ring)
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_pow_mul_exp_neg_mul_Ioi 2 ha) htop
  have hF0 : F 0 = -(2 / a ^ 3) := by simp [F]
  rw [hF0] at h
  linarith

/-! ## Elementary sigmoid properties & monotone fixed-point lemmas -/

private lemma sigmoid_pos_lt {Qmax theta sigp : ℝ} (hQ : 0 < Qmax) (V : ℝ) :
    0 < sigmoid Qmax theta sigp V ∧ sigmoid Qmax theta sigp V < Qmax := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-(V - theta) / sigp) := Real.exp_pos _
  have hden : 1 < 1 + Real.exp (-(V - theta) / sigp) := by linarith
  have hden_pos : 0 < 1 + Real.exp (-(V - theta) / sigp) := by linarith
  constructor
  · exact div_pos hQ hden_pos
  · rw [div_lt_iff₀ hden_pos]
    nlinarith

private lemma sigmoid_strictMono {Qmax theta sigp : ℝ} (hQ : 0 < Qmax) (hs : 0 < sigp) :
    StrictMono (sigmoid Qmax theta sigp) := by
  intro V1 V2 hlt
  unfold sigmoid
  have harg : -(V2 - theta) / sigp < -(V1 - theta) / sigp := by
    apply div_lt_div_of_pos_right _ hs
    linarith
  have hexp : Real.exp (-(V2 - theta) / sigp) < Real.exp (-(V1 - theta) / sigp) :=
    Real.exp_lt_exp.mpr harg
  have hden2 : 0 < 1 + Real.exp (-(V2 - theta) / sigp) := by
    linarith [Real.exp_pos (-(V2 - theta) / sigp)]
  exact div_lt_div_of_pos_left hQ hden2 (by linarith)

private lemma sigmoid_continuous (Qmax theta sigp : ℝ) :
    Continuous (sigmoid Qmax theta sigp) := by
  unfold sigmoid
  refine continuous_const.div ?_
    (fun V => ne_of_gt (by linarith [Real.exp_pos (-(V - theta) / sigp)]))
  exact continuous_const.add
    (Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const sigp))

private lemma exists_unique_fixed_point_of_antitone {Q : ℝ} (hQ : 0 < Q)
    {F : ℝ → ℝ} (hcont : Continuous F) (hanti : Antitone F)
    (hbnd : ∀ x : ℝ, 0 < F x ∧ F x < Q) :
    ∃! x : ℝ, x = F x := by
  let h : ℝ → ℝ := fun x => x - F x
  have h_cont : Continuous h := continuous_id.sub hcont
  have h_strict : StrictMono h := by
    intro x y hxy
    have hFy : F y ≤ F x := hanti (le_of_lt hxy)
    show x - F x < y - F y
    linarith
  have h0 : h 0 ≤ 0 := by
    show 0 - F 0 ≤ 0
    linarith [(hbnd 0).1]
  have hQ_ge : 0 ≤ h Q := by
    show 0 ≤ Q - F Q
    linarith [(hbnd Q).2]
  have hmem : (0 : ℝ) ∈ Set.Icc (h 0) (h Q) := ⟨h0, hQ_ge⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (le_of_lt hQ) h_cont.continuousOn hmem
  refine ⟨x, by linarith [hx], ?_⟩
  intro y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h_strict hlt
    have hy0 : h y = 0 := by show y - F y = 0; linarith
    linarith
  · have := h_strict hgt
    have hy0 : h y = 0 := by show y - F y = 0; linarith
    linarith

private lemma continuous_unique_root_of_antitone
    {G : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    (hG_param : ∀ x : ℝ, Continuous (fun p => G p x))
    (hG_anti : ∀ p : ℝ, Antitone (G p))
    (hr : ∀ p : ℝ, r p = G p (r p)) :
    Continuous r := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let x0 := r p
  have h1_cont := (Metric.continuous_iff.mp (hG_param (x0 - ε / 2))) p (ε / 4) (by linarith)
  have h2_cont := (Metric.continuous_iff.mp (hG_param (x0 + ε / 2))) p (ε / 4) (by linarith)
  obtain ⟨δ1, hδ1, h1⟩ := h1_cont
  obtain ⟨δ2, hδ2, h2⟩ := h2_cont
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro q hq
  have hq1 : dist q p < δ1 := lt_of_lt_of_le hq (min_le_left _ _)
  have hq2 : dist q p < δ2 := lt_of_lt_of_le hq (min_le_right _ _)
  have hd1 := h1 q hq1
  have hd2 := h2 q hq2
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hlo : x0 - ε / 2 < r q := by
    by_contra hle
    push Not at hle
    have hGq_ge : G q (x0 - ε / 2) ≤ G q (r q) := hG_anti q hle
    have hGp_ge : G p x0 ≤ G p (x0 - ε / 2) := hG_anti p (by linarith)
    have hrp : x0 = G p x0 := hr p
    have hrq : r q = G q (r q) := hr q
    have hclose : G p (x0 - ε / 2) - ε / 4 < G q (x0 - ε / 2) := by
      linarith [(abs_lt.mp hd1).1]
    linarith
  have hhi : r q < x0 + ε / 2 := by
    by_contra hge
    push Not at hge
    have hGq_le : G q (r q) ≤ G q (x0 + ε / 2) := hG_anti q hge
    have hGp_le : G p (x0 + ε / 2) ≤ G p x0 := hG_anti p (by linarith)
    have hrp : x0 = G p x0 := hr p
    have hrq : r q = G q (r q) := hr q
    have hclose : G q (x0 + ε / 2) < G p (x0 + ε / 2) + ε / 4 := by
      linarith [(abs_lt.mp hd2).2]
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-! ## Proof of Statement 1: Sigmoid Transfer, Eq. (22) Gain, Logistic Density & Wave Mixing -/

theorem solution_sigmoid_gain_and_nonlinear_wave_mixing :
    StatementSigmoidGainAndNonlinearWaveMixing := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Bounds, inflection value, symmetry, strict monotonicity
    intro Qmax theta sigp hQ hs
    refine ⟨fun V => sigmoid_pos_lt hQ V, ?_, ?_, sigmoid_strictMono hQ hs⟩
    · unfold sigmoid
      simp [sub_self, zero_div, Real.exp_zero]
      ring
    · intro u
      unfold sigmoid
      have he : Real.exp (-((theta - u) - theta) / sigp) =
          (Real.exp (-((theta + u) - theta) / sigp))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [he]
      have hexp_pos : 0 < Real.exp (-((theta + u) - theta) / sigp) := Real.exp_pos _
      have hexp_ne : Real.exp (-((theta + u) - theta) / sigp) ≠ 0 := ne_of_gt hexp_pos
      have hd1 : 1 + Real.exp (-((theta + u) - theta) / sigp) ≠ 0 := by linarith
      have hd2 : 1 + (Real.exp (-((theta + u) - theta) / sigp))⁻¹ ≠ 0 := by
        have := inv_pos.mpr hexp_pos; linarith
      field_simp [hexp_ne, hd1, hd2]
      ring
  · -- Part 2: 1st, 2nd, 3rd derivatives, Eq. (22), max gain, concavity/convexity
    intro Qmax theta sigp V hQ hs
    have hQne : Qmax ≠ 0 := ne_of_gt hQ
    have hsne : sigp ≠ 0 := ne_of_gt hs
    have hderiv1 : ∀ v : ℝ,
        HasDerivAt (sigmoid Qmax theta sigp) (sigmoidGain Qmax sigp (sigmoid Qmax theta sigp v)) v := by
      intro v
      have harg : HasDerivAt (fun x : ℝ => -(x - theta) / sigp) (-(1 / sigp)) v := by
        have h1 : HasDerivAt (fun x : ℝ => -(x - theta)) (-1) v :=
          ((hasDerivAt_id' v).sub_const theta).neg
        exact (h1.div_const sigp).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(x - theta) / sigp))
          (-(1 / sigp) * Real.exp (-(v - theta) / sigp)) v := by
        exact (((Real.hasDerivAt_exp _).comp v harg).const_add 1).congr_deriv (by ring)
      have hden_ne : 1 + Real.exp (-(v - theta) / sigp) ≠ 0 :=
        ne_of_gt (by linarith [Real.exp_pos (-(v - theta) / sigp)])
      have hdiv := (hasDerivAt_const v Qmax).fun_div hexp hden_ne
      refine hdiv.congr_deriv ?_
      unfold sigmoidGain sigmoid
      field_simp [hQne, hsne, hden_ne]
      ring
    have hderiv2 : ∀ v : ℝ,
        HasDerivAt (fun x => sigmoidGain Qmax sigp (sigmoid Qmax theta sigp x))
          (sigmoidDeriv2 Qmax theta sigp v) v := by
      intro v
      let q := sigmoid Qmax theta sigp v
      have hdq := hderiv1 v
      have hg : HasDerivAt (fun x : ℝ => (x / sigp) * (1 - x / Qmax))
          ((1 / sigp) * (1 - 2 * q / Qmax)) q := by
        have h1 : HasDerivAt (fun x : ℝ => x / sigp) (1 / sigp) q :=
          (hasDerivAt_id' q).div_const sigp
        have h2 : HasDerivAt (fun x : ℝ => 1 - x / Qmax) (-(1 / Qmax)) q := by
          exact ((hasDerivAt_const q (1 : ℝ)).fun_sub
            ((hasDerivAt_id' q).div_const Qmax)).congr_deriv (by ring)
        exact (h1.fun_mul h2).congr_deriv (by field_simp [hQne, hsne]; ring)
      have hcomp := hg.comp v hdq
      refine hcomp.congr_deriv ?_
      unfold sigmoidDeriv2 sigmoidGain
      field_simp [hQne, hsne]
      ring
    have hderiv3 : HasDerivAt (sigmoidDeriv2 Qmax theta sigp) (sigmoidDeriv3 Qmax theta sigp V) V := by
      let q := sigmoid Qmax theta sigp V
      have hdq := hderiv1 V
      have hpoly : HasDerivAt
          (fun x : ℝ => (x / sigp ^ 2) * (1 - x / Qmax) * (1 - 2 * x / Qmax))
          ((1 / sigp ^ 2) * (1 - 6 * (q / Qmax) + 6 * (q / Qmax) ^ 2)) q := by
        have h1 : HasDerivAt (fun x : ℝ => x / sigp ^ 2) (1 / sigp ^ 2) q :=
          (hasDerivAt_id' q).div_const (sigp ^ 2)
        have h2 : HasDerivAt (fun x : ℝ => 1 - x / Qmax) (-(1 / Qmax)) q := by
          exact ((hasDerivAt_const q (1 : ℝ)).fun_sub
            ((hasDerivAt_id' q).div_const Qmax)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun x : ℝ => 1 - 2 * x / Qmax) (-(2 / Qmax)) q := by
          have hlin : HasDerivAt (fun x : ℝ => 2 * x / Qmax) (2 / Qmax) q :=
            (((hasDerivAt_id' q).const_mul 2).div_const Qmax).congr_deriv (by ring)
          exact ((hasDerivAt_const q (1 : ℝ)).fun_sub hlin).congr_deriv (by ring)
        exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by field_simp [hQne, hsne]; ring)
      have hcomp := hpoly.comp V hdq
      refine hcomp.congr_deriv ?_
      unfold sigmoidDeriv3 sigmoidGain
      field_simp [hQne, hsne]
      ring
    have hq_bnd := sigmoid_pos_lt (theta := theta) (sigp := sigp) hQ V
    have hq_pos : 0 < sigmoid Qmax theta sigp V := hq_bnd.1
    have hq_lt : sigmoid Qmax theta sigp V < Qmax := hq_bnd.2
    have hgain_pos : 0 < sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V) := by
      unfold sigmoidGain
      have h1 : 0 < sigmoid Qmax theta sigp V / sigp := div_pos hq_pos hs
      have h2 : 0 < 1 - sigmoid Qmax theta sigp V / Qmax := by
        rw [sub_pos, div_lt_one hQ]; exact hq_lt
      exact mul_pos h1 h2
    have hgain_le : sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V) ≤ Qmax / (4 * sigp) := by
      unfold sigmoidGain
      have hdiff : Qmax / (4 * sigp) - (sigmoid Qmax theta sigp V / sigp) *
          (1 - sigmoid Qmax theta sigp V / Qmax) =
          (sigmoid Qmax theta sigp V - Qmax / 2) ^ 2 / (Qmax * sigp) := by
        field_simp [hQne, hsne]; ring
      have hsq : 0 ≤ (sigmoid Qmax theta sigp V - Qmax / 2) ^ 2 / (Qmax * sigp) :=
        div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hQ hs))
      linarith
    have hgain_eq : sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V) = Qmax / (4 * sigp) ↔
        V = theta := by
      constructor
      · intro heq
        unfold sigmoidGain at heq
        have hdiff : (sigmoid Qmax theta sigp V - Qmax / 2) ^ 2 / (Qmax * sigp) = 0 := by
          have : Qmax / (4 * sigp) - (sigmoid Qmax theta sigp V / sigp) *
              (1 - sigmoid Qmax theta sigp V / Qmax) =
              (sigmoid Qmax theta sigp V - Qmax / 2) ^ 2 / (Qmax * sigp) := by
            field_simp [hQne, hsne]; ring
          linarith
        have hsq0 : (sigmoid Qmax theta sigp V - Qmax / 2) ^ 2 = 0 := by
          have hpos : Qmax * sigp ≠ 0 := ne_of_gt (mul_pos hQ hs)
          exact (div_eq_zero_iff.mp hdiff).resolve_right hpos
        have hq_half : sigmoid Qmax theta sigp V = Qmax / 2 := by
          nlinarith [sq_eq_zero_iff.mp hsq0]
        have hth : sigmoid Qmax theta sigp theta = Qmax / 2 := by
          unfold sigmoid; simp [sub_self, zero_div, Real.exp_zero]; ring
        exact (sigmoid_strictMono hQ hs).injective (hq_half.trans hth.symm)
      · intro hV
        subst hV
        unfold sigmoidGain sigmoid
        simp [sub_self, zero_div, Real.exp_zero]
        field_simp [hQne, hsne]
        ring
    have hd2_pos : V < theta → 0 < sigmoidDeriv2 Qmax theta sigp V := by
      intro hlt
      have hq_lt_half : sigmoid Qmax theta sigp V < Qmax / 2 := by
        have hth : sigmoid Qmax theta sigp theta = Qmax / 2 := by
          unfold sigmoid; simp [sub_self, zero_div, Real.exp_zero]; ring
        rw [← hth]
        exact sigmoid_strictMono hQ hs hlt
      unfold sigmoidDeriv2
      have h1 : 0 < sigmoid Qmax theta sigp V / sigp ^ 2 := div_pos hq_pos (sq_pos_of_pos hs)
      have h2 : 0 < 1 - sigmoid Qmax theta sigp V / Qmax := by
        rw [sub_pos, div_lt_one hQ]; exact hq_lt
      have h3 : 0 < 1 - 2 * sigmoid Qmax theta sigp V / Qmax := by
        rw [sub_pos, div_lt_one hQ]; linarith
      exact mul_pos (mul_pos h1 h2) h3
    have hd2_neg : theta < V → sigmoidDeriv2 Qmax theta sigp V < 0 := by
      intro hgt
      have hq_gt_half : Qmax / 2 < sigmoid Qmax theta sigp V := by
        have hth : sigmoid Qmax theta sigp theta = Qmax / 2 := by
          unfold sigmoid; simp [sub_self, zero_div, Real.exp_zero]; ring
        rw [← hth]
        exact sigmoid_strictMono hQ hs hgt
      unfold sigmoidDeriv2
      have h1 : 0 < sigmoid Qmax theta sigp V / sigp ^ 2 := div_pos hq_pos (sq_pos_of_pos hs)
      have h2 : 0 < 1 - sigmoid Qmax theta sigp V / Qmax := by
        rw [sub_pos, div_lt_one hQ]; exact hq_lt
      have h3 : 1 - 2 * sigmoid Qmax theta sigp V / Qmax < 0 := by
        rw [sub_neg, one_lt_div hQ]; linarith
      exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
    have hd3_pos : sigmoid Qmax theta sigp V / Qmax < (3 - Real.sqrt 3) / 6 →
        0 < sigmoidDeriv3 Qmax theta sigp V := by
      intro hp
      unfold sigmoidDeriv3
      set p := sigmoid Qmax theta sigp V / Qmax
      have h1 : 0 < sigmoid Qmax theta sigp V / sigp ^ 3 := div_pos hq_pos (pow_pos hs 3)
      have h2 : 0 < 1 - p := by rw [sub_pos]; exact (div_lt_one hQ).mpr hq_lt
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hfac : 1 - 6 * p + 6 * p ^ 2 =
          6 * (p - (3 - Real.sqrt 3) / 6) * (p - (3 + Real.sqrt 3) / 6) := by
        nlinarith [hsq3]
      have h3 : 0 < 1 - 6 * p + 6 * p ^ 2 := by
        rw [hfac]
        have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have ha : p - (3 - Real.sqrt 3) / 6 < 0 := by linarith
        have hb : p - (3 + Real.sqrt 3) / 6 < 0 := by linarith
        nlinarith
      exact mul_pos (mul_pos h1 h2) h3
    exact ⟨hderiv1 V, hderiv2 V, hderiv3, hgain_pos, hgain_le, hgain_eq, hd2_pos, hd2_neg, hd3_pos⟩
  · -- Part 3: Logistic PDF integrals over (-infty, V] and ℝ
    intro theta sigp hs
    have hsne : sigp ≠ 0 := ne_of_gt hs
    have hderiv_p : ∀ v : ℝ, HasDerivAt (sigmoid 1 theta sigp) (logisticPDF theta sigp v) v := by
      intro v
      have harg : HasDerivAt (fun x : ℝ => -(x - theta) / sigp) (-(1 / sigp)) v :=
        ((((hasDerivAt_id' v).sub_const theta).neg).div_const sigp).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(x - theta) / sigp))
          (-(1 / sigp) * Real.exp (-(v - theta) / sigp)) v :=
        (((Real.hasDerivAt_exp _).comp v harg).const_add 1).congr_deriv (by ring)
      have hden_ne : 1 + Real.exp (-(v - theta) / sigp) ≠ 0 :=
        ne_of_gt (by linarith [Real.exp_pos (-(v - theta) / sigp)])
      have hdiv := (hasDerivAt_const v (1 : ℝ)).fun_div hexp hden_ne
      refine hdiv.congr_deriv ?_
      unfold logisticPDF sigmoid
      field_simp [hsne, hden_ne]
      ring
    have hbot : Filter.Tendsto (sigmoid 1 theta sigp) Filter.atBot (nhds 0) := by
      have hlin : Filter.Tendsto (fun v : ℝ => -(v - theta) / sigp) Filter.atBot Filter.atTop := by
        have h1 : Filter.Tendsto (fun v : ℝ => -v + theta) Filter.atBot Filter.atTop :=
          (Filter.tendsto_neg_atBot_atTop).atTop_add tendsto_const_nhds
        have h2 : Filter.Tendsto (fun v : ℝ => (-v + theta) * sigp⁻¹) Filter.atBot Filter.atTop :=
          Filter.Tendsto.atTop_mul_const (inv_pos.mpr hs) h1
        exact h2.congr (fun v => by ring)
      have hexp : Filter.Tendsto (fun v : ℝ => 1 + Real.exp (-(v - theta) / sigp))
          Filter.atBot Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hlin)
      have hdiv : Filter.Tendsto (fun v : ℝ => (1 : ℝ) / (1 + Real.exp (-(v - theta) / sigp)))
          Filter.atBot (nhds 0) := tendsto_const_nhds.div_atTop hexp
      exact hdiv
    have htop : Filter.Tendsto (sigmoid 1 theta sigp) Filter.atTop (nhds 1) := by
      have hlin : Filter.Tendsto (fun v : ℝ => -(v - theta) / sigp) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun v : ℝ => -v + theta) Filter.atTop Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot).atBot_add tendsto_const_nhds
        have h2 : Filter.Tendsto (fun v : ℝ => (-v + theta) * sigp⁻¹) Filter.atTop Filter.atBot :=
          Filter.Tendsto.atBot_mul_const (inv_pos.mpr hs) h1
        exact h2.congr (fun v => by ring)
      have hexp : Filter.Tendsto (fun v : ℝ => 1 + Real.exp (-(v - theta) / sigp))
          Filter.atTop (nhds 1) := by
        have h : Filter.Tendsto (fun v : ℝ => (1 : ℝ) + Real.exp (-(v - theta) / sigp))
            Filter.atTop (nhds ((1 : ℝ) + 0)) :=
          tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hlin)
        rwa [add_zero] at h
      have hdiv : Filter.Tendsto (fun v : ℝ => (1 : ℝ) / (1 + Real.exp (-(v - theta) / sigp)))
          Filter.atTop (nhds ((1 : ℝ) / 1)) := tendsto_const_nhds.div hexp one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hpdf_nonneg : ∀ v : ℝ, 0 ≤ logisticPDF theta sigp v := by
      intro v
      unfold logisticPDF
      have hb := sigmoid_pos_lt (by norm_num : (0 : ℝ) < 1) (theta := theta) (sigp := sigp) v
      exact mul_nonneg (mul_nonneg (le_of_lt (div_pos one_pos hs)) (le_of_lt hb.1))
        (by linarith [hb.2])
    have hpdf_cont : Continuous (logisticPDF theta sigp) := by
      unfold logisticPDF
      exact (continuous_const.mul (sigmoid_continuous 1 theta sigp)).mul
        (continuous_const.sub (sigmoid_continuous 1 theta sigp))
    have hpdf_eq : ∀ v : ℝ, logisticPDF theta sigp v =
        (1 / sigp) * Real.exp (-(v - theta) / sigp) / (1 + Real.exp (-(v - theta) / sigp)) ^ 2 := by
      intro v
      unfold logisticPDF sigmoid
      have hd : 1 + Real.exp (-(v - theta) / sigp) ≠ 0 :=
        ne_of_gt (by linarith [Real.exp_pos (-(v - theta) / sigp)])
      field_simp [hsne, hd]
      ring
    have hint_Ioi : MeasureTheory.IntegrableOn (logisticPDF theta sigp)
        (Set.Ioi theta) MeasureTheory.volume := by
      have hdom : MeasureTheory.IntegrableOn
          (fun v : ℝ => ((1 / sigp) * Real.exp (theta / sigp)) * Real.exp (-(1 / sigp) * v))
          (Set.Ioi theta) MeasureTheory.volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos one_pos hs)) theta).const_mul _
      refine hdom.mono' hpdf_cont.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v _
      rw [Real.norm_of_nonneg (hpdf_nonneg v), hpdf_eq v]
      have hexp_pos : 0 < Real.exp (-(v - theta) / sigp) := Real.exp_pos _
      have hden_ge1 : (1 : ℝ) ≤ (1 + Real.exp (-(v - theta) / sigp)) ^ 2 := by nlinarith
      have h1 : (1 / sigp) * Real.exp (-(v - theta) / sigp) /
          (1 + Real.exp (-(v - theta) / sigp)) ^ 2 ≤ (1 / sigp) * Real.exp (-(v - theta) / sigp) :=
        div_le_self (mul_nonneg (le_of_lt (div_pos one_pos hs)) (le_of_lt hexp_pos)) hden_ge1
      have h2 : (1 / sigp) * Real.exp (-(v - theta) / sigp) =
          (1 / sigp) * Real.exp (theta / sigp) * Real.exp (-(1 / sigp) * v) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
    have hint_Iic : MeasureTheory.IntegrableOn (logisticPDF theta sigp)
        (Set.Iic theta) MeasureTheory.volume := by
      have hdom : MeasureTheory.IntegrableOn
          (fun v : ℝ => ((1 / sigp) * Real.exp (-(theta / sigp))) * Real.exp ((1 / sigp) * v))
          (Set.Iic theta) MeasureTheory.volume :=
        (integrableOn_exp_mul_Iic (div_pos one_pos hs) theta).const_mul _
      refine hdom.mono' hpdf_cont.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with v _
      rw [Real.norm_of_nonneg (hpdf_nonneg v), hpdf_eq v]
      have hexp_pos : 0 < Real.exp (-(v - theta) / sigp) := Real.exp_pos _
      have hden_ge : Real.exp (-(v - theta) / sigp) ^ 2 ≤ (1 + Real.exp (-(v - theta) / sigp)) ^ 2 := by
        nlinarith
      have h1 : (1 / sigp) * Real.exp (-(v - theta) / sigp) /
          (1 + Real.exp (-(v - theta) / sigp)) ^ 2 ≤
          (1 / sigp) * Real.exp ((v - theta) / sigp) := by
        rw [div_le_iff₀ (by positivity)]
        have hprod : Real.exp ((v - theta) / sigp) * Real.exp (-(v - theta) / sigp) = 1 := by
          rw [← Real.exp_add]; convert Real.exp_zero; ring
        have hsq_ge : Real.exp (-(v - theta) / sigp) ≤
            Real.exp ((v - theta) / sigp) * (1 + Real.exp (-(v - theta) / sigp)) ^ 2 := by
          calc Real.exp (-(v - theta) / sigp)
              = Real.exp ((v - theta) / sigp) * Real.exp (-(v - theta) / sigp) ^ 2 := by
                rw [sq, ← mul_assoc, hprod, one_mul]
            _ ≤ Real.exp ((v - theta) / sigp) * (1 + Real.exp (-(v - theta) / sigp)) ^ 2 :=
                mul_le_mul_of_nonneg_left hden_ge (le_of_lt (Real.exp_pos _))
        have hcs : 0 < 1 / sigp := div_pos one_pos hs
        nlinarith
      have h2 : (1 / sigp) * Real.exp ((v - theta) / sigp) =
          (1 / sigp) * Real.exp (-(theta / sigp)) * Real.exp ((1 / sigp) * v) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
    have hint_all : MeasureTheory.Integrable (logisticPDF theta sigp) MeasureTheory.volume := by
      rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := theta)]
      exact hint_Iic.union hint_Ioi
    constructor
    · intro V
      have h := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := V)
        (fun v _ => hderiv_p v) hint_all.integrableOn hbot
      linarith
    · have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv_p hint_all hbot htop
      linarith
  · -- Part 4: Exact quadratic, cubic, and 5th-order wave-wave intermodulation identities
    intro A1 A2 x y
    have hcos_sq : ∀ u : ℝ, Real.cos u ^ 2 = (1 + Real.cos (2 * u)) / 2 := fun u => by
      have := Real.cos_two_mul u
      linarith
    have hcos_mul : ∀ u v : ℝ, Real.cos u * Real.cos v =
        (Real.cos (u + v) + Real.cos (u - v)) / 2 := fun u v => by
      have h1 := Real.cos_add u v
      have h2 := Real.cos_sub u v
      linarith
    have hcos_cube : ∀ u : ℝ, Real.cos u ^ 3 = (3 * Real.cos u + Real.cos (3 * u)) / 4 := fun u => by
      have h3 : Real.cos (3 * u) = Real.cos (2 * u + u) := by congr 1; ring
      rw [h3, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have hss : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq u]
      linear_combination (Real.cos u) * hss / 2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination A1 ^ 2 * hcos_sq x + A2 ^ 2 * hcos_sq y + 2 * A1 * A2 * hcos_mul x y
    · have h2x : Real.cos (2 * x) * Real.cos y =
          (Real.cos (2 * x + y) + Real.cos (2 * x - y)) / 2 := hcos_mul (2 * x) y
      have h2y : Real.cos (2 * y) * Real.cos x =
          (Real.cos (2 * y + x) + Real.cos (2 * y - x)) / 2 := hcos_mul (2 * y) x
      linear_combination A1 ^ 3 * hcos_cube x + A2 ^ 3 * hcos_cube y +
        3 * A1 ^ 2 * A2 * Real.cos y * hcos_sq x +
        3 * A1 * A2 ^ 2 * Real.cos x * hcos_sq y +
        (3 / 2) * A1 ^ 2 * A2 * h2x + (3 / 2) * A1 * A2 ^ 2 * h2y
    · have hm3 : Real.cos (3 * x) * Real.cos (2 * y) =
          (Real.cos (3 * x + 2 * y) + Real.cos (3 * x - 2 * y)) / 2 := hcos_mul (3 * x) (2 * y)
      have hm1 : Real.cos x * Real.cos (2 * y) =
          (Real.cos (x + 2 * y) + Real.cos (x - 2 * y)) / 2 := hcos_mul x (2 * y)
      linear_combination 10 * A1 ^ 3 * A2 ^ 2 * Real.cos y ^ 2 * hcos_cube x +
        (5 / 2) * A1 ^ 3 * A2 ^ 2 * (3 * Real.cos x + Real.cos (3 * x)) * hcos_sq y +
        (5 / 4) * A1 ^ 3 * A2 ^ 2 * hm3 + (15 / 4) * A1 ^ 3 * A2 ^ 2 * hm1

/-! ## Proof of Statement 2: Synaptodendritic/Axonal Kernels, DBS Pulse Train & Fig. 2(a) Erratum -/

theorem solution_synaptodendritic_kernel_and_dbs_pulse_train :
    StatementSynaptodendriticKernelAndDBSPulseTrain := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: synKernel ODE, moments, peak time & global max
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    have hba : 0 < b - a := sub_pos.mpr hab
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hba0 : b - a ≠ 0 := ne_of_gt hba
    have hab0 : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
    have h0 : synKernel a b 0 = 0 := by
      unfold synKernel; simp
    have hderiv_all : ∀ t : ℝ,
        let f' := fun u => (a * b / (b - a)) * (-a * Real.exp (-a * u) + b * Real.exp (-b * u))
        let f'' := fun u => (a * b / (b - a)) * (a ^ 2 * Real.exp (-a * u) - b ^ 2 * Real.exp (-b * u))
        HasDerivAt (synKernel a b) (f' t) t ∧
        HasDerivAt f' (f'' t) t ∧
        f'' t / (a * b) + (1 / a + 1 / b) * f' t + synKernel a b t = 0 := by
      intro t
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · have h1 := (hasDerivAt_exp_mul (-a) t).fun_sub (hasDerivAt_exp_mul (-b) t)
        exact (h1.const_mul (a * b / (b - a))).congr_deriv (by ring)
      · have h1 := ((hasDerivAt_exp_mul (-a) t).const_mul (-a)).fun_add
          ((hasDerivAt_exp_mul (-b) t).const_mul b)
        exact (h1.const_mul (a * b / (b - a))).congr_deriv (by ring)
      · unfold synKernel
        field_simp [ha0, hb0, hba0]
        ring
    have hderiv0 : HasDerivAt (synKernel a b) (a * b) 0 := by
      refine (hderiv_all 0).1.congr_deriv ?_
      simp [mul_zero, Real.exp_zero]
      field_simp [hba0]
      ring
    have hpos : ∀ t : ℝ, 0 < t → 0 < synKernel a b t := by
      intro t ht
      unfold synKernel
      have hcoef : 0 < a * b / (b - a) := div_pos (mul_pos ha hb) hba
      have hdiff : Real.exp (-b * t) < Real.exp (-a * t) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact mul_pos hcoef (sub_pos.mpr hdiff)
    have hm0 : ∫ t in Set.Ioi (0 : ℝ), synKernel a b t = 1 := by
      unfold synKernel
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub (integrableOn_exp_neg_mul_Ioi ha) (integrableOn_exp_neg_mul_Ioi hb),
        integral_exp_neg_mul_Ioi ha, integral_exp_neg_mul_Ioi hb]
      field_simp [ha0, hb0, hba0]
    have hm1 : ∫ t in Set.Ioi (0 : ℝ), t * synKernel a b t = 1 / a + 1 / b := by
      have hrew : (fun t : ℝ => t * synKernel a b t) =
          (fun t : ℝ => (a * b / (b - a)) * (t * Real.exp (-a * t) - t * Real.exp (-b * t))) := by
        funext t; unfold synKernel; ring
      rw [hrew, MeasureTheory.integral_const_mul]
      have hia : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-a * t))
          (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
        simpa [pow_one] using integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha
      have hib : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-b * t))
          (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
        simpa [pow_one] using integrableOn_pow_mul_exp_neg_mul_Ioi 1 hb
      rw [MeasureTheory.integral_sub hia hib,
        integral_id_mul_exp_neg_mul_Ioi ha, integral_id_mul_exp_neg_mul_Ioi hb]
      field_simp [ha0, hb0, hba0]
      ring
    have hm2 : ∫ t in Set.Ioi (0 : ℝ), (synKernel a b t) ^ 2 = a * b / (2 * (a + b)) := by
      have hrew : (fun t : ℝ => (synKernel a b t) ^ 2) =
          (fun t : ℝ => (a * b / (b - a)) ^ 2 *
            ((Real.exp (-(2 * a) * t) + Real.exp (-(2 * b) * t)) -
              2 * Real.exp (-(a + b) * t))) := by
        funext t
        unfold synKernel
        have h1 : Real.exp (-a * t) ^ 2 = Real.exp (-(2 * a) * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-b * t) ^ 2 = Real.exp (-(2 * b) * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-a * t) * Real.exp (-b * t) = Real.exp (-(a + b) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [h1, h2, h3]
      rw [hrew, MeasureTheory.integral_const_mul]
      have hia := integrableOn_exp_neg_mul_Ioi (show 0 < 2 * a by linarith)
      have hib := integrableOn_exp_neg_mul_Ioi (show 0 < 2 * b by linarith)
      have hiab := (integrableOn_exp_neg_mul_Ioi (add_pos ha hb)).const_mul 2
      have hsub : ∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-(2 * a) * t) + Real.exp (-(2 * b) * t)) - 2 * Real.exp (-(a + b) * t) =
          (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * a) * t) + Real.exp (-(2 * b) * t))) -
            ∫ t in Set.Ioi (0 : ℝ), 2 * Real.exp (-(a + b) * t) :=
        MeasureTheory.integral_sub (hia.add hib) hiab
      have hadd : ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * a) * t) + Real.exp (-(2 * b) * t)) =
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * a) * t)) +
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * b) * t) :=
        MeasureTheory.integral_add hia hib
      rw [hsub, hadd, MeasureTheory.integral_const_mul,
        integral_exp_neg_mul_Ioi (show 0 < 2 * a by linarith),
        integral_exp_neg_mul_Ioi (show 0 < 2 * b by linarith),
        integral_exp_neg_mul_Ioi (add_pos ha hb)]
      field_simp [ha0, hb0, hba0, hab0]
      ring
    have htp_pos : 0 < synPeakTime a b := by
      unfold synPeakTime
      exact div_pos (Real.log_pos ((one_lt_div ha).mpr hab)) hba
    have hexp_ratio : Real.exp (-b * synPeakTime a b) = (a / b) * Real.exp (-a * synPeakTime a b) := by
      have h1 : Real.exp ((a - b) * synPeakTime a b) = a / b := by
        unfold synPeakTime
        have harg : (a - b) * (Real.log (b / a) / (b - a)) = -Real.log (b / a) := by
          field_simp [hba0]; ring
        rw [harg, Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div]
      have h2 : Real.exp (-b * synPeakTime a b) =
          Real.exp ((a - b) * synPeakTime a b) * Real.exp (-a * synPeakTime a b) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2, h1]
    have hderiv_tp : HasDerivAt (synKernel a b) 0 (synPeakTime a b) := by
      refine (hderiv_all (synPeakTime a b)).1.congr_deriv ?_
      dsimp only
      rw [hexp_ratio]
      field_simp [hb0, hba0]
      ring
    have hval_tp : synKernel a b (synPeakTime a b) = a * Real.exp (-a * synPeakTime a b) := by
      unfold synKernel
      rw [hexp_ratio]
      field_simp [hb0, hba0]
    have hmax : ∀ t : ℝ, 0 ≤ t → synKernel a b t ≤ synKernel a b (synPeakTime a b) := by
      intro t ht
      let tp := synPeakTime a b
      have h_inc : MonotoneOn (synKernel a b) (Set.Icc 0 tp) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tp)
          (fun x _ => (hderiv_all x).1.continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_all x).1.differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [(hderiv_all x).1.deriv]
        dsimp only
        have hxtp : x < tp := (by simpa [interior_Icc] using hx : 0 < x ∧ x < tp).2
        have hcoef : 0 < a * b / (b - a) := div_pos (mul_pos ha hb) hba
        have harg : (b - a) * x < Real.log (b / a) := by
          have : x * (b - a) < Real.log (b / a) := (lt_div_iff₀ hba).mp hxtp
          linarith
        have hexp_lt : Real.exp ((b - a) * x) < b / a := by
          calc Real.exp ((b - a) * x) < Real.exp (Real.log (b / a)) := Real.exp_lt_exp.mpr harg
            _ = b / a := Real.exp_log (div_pos hb ha)
        have hmul : a * Real.exp (-a * x) < b * Real.exp (-b * x) := by
          have hrew : Real.exp (-a * x) = Real.exp ((b - a) * x) * Real.exp (-b * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hrew, ← mul_assoc]
          have h1 : a * Real.exp ((b - a) * x) < b := by
            have := (lt_div_iff₀ ha).mp hexp_lt; linarith
          exact mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        exact mul_nonneg (le_of_lt hcoef) (by linarith)
      have h_dec : AntitoneOn (synKernel a b) (Set.Ici tp) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici tp)
          (fun x _ => (hderiv_all x).1.continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_all x).1.differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [(hderiv_all x).1.deriv]
        dsimp only
        have htpx : tp < x := by simpa [interior_Ici] using hx
        have hcoef : 0 < a * b / (b - a) := div_pos (mul_pos ha hb) hba
        have harg : Real.log (b / a) < (b - a) * x := by
          have : Real.log (b / a) < x * (b - a) := (div_lt_iff₀ hba).mp htpx
          linarith
        have hexp_gt : b / a < Real.exp ((b - a) * x) := by
          calc b / a = Real.exp (Real.log (b / a)) := (Real.exp_log (div_pos hb ha)).symm
            _ < Real.exp ((b - a) * x) := Real.exp_lt_exp.mpr harg
        have hmul : b * Real.exp (-b * x) < a * Real.exp (-a * x) := by
          have hrew : Real.exp (-a * x) = Real.exp ((b - a) * x) * Real.exp (-b * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hrew, ← mul_assoc]
          have h1 : b < a * Real.exp ((b - a) * x) := by
            have := (div_lt_iff₀ ha).mp hexp_gt; linarith
          exact mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcoef) (by linarith)
      by_cases hle : t ≤ tp
      · exact h_inc ⟨ht, hle⟩ ⟨le_of_lt htp_pos, le_refl tp⟩ hle
      · exact h_dec (Set.mem_Ici.mpr (le_refl tp)) (Set.mem_Ici.mpr (le_of_not_ge hle))
          (le_of_not_ge hle)
    exact ⟨h0, hderiv0, hpos, hderiv_all, hm0, hm1, hm2, htp_pos, hderiv_tp, hval_tp, hmax⟩
  · -- Part 2: Table 1 peak latency 1/130 < ln(4)/150 < 1/100
    unfold synPeakTime
    have h4 : (200 : ℝ) / 50 = 4 := by norm_num
    rw [h4]
    have hlog_gt : (6 / 5 : ℝ) < Real.log 4 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : Real.exp (6 / 5) < 4 := by
        have h5 : (Real.exp (6 / 5)) ^ 5 = (Real.exp 1) ^ 6 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have hlt : (Real.exp (6 / 5)) ^ 5 < (4 : ℝ) ^ 5 := by
          rw [h5]
          calc (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 :=
                pow_lt_pow_left₀ he3 (le_of_lt (Real.exp_pos 1)) (by norm_num)
            _ < (4 : ℝ) ^ 5 := by norm_num
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hge 5
        linarith
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hpow
    have hlog_lt : Real.log 4 < 3 / 2 := by
      have hgt : (4 : ℝ) < Real.exp (3 / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 5
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hgt
    constructor <;> linarith
  · -- Part 3: Axonal kernel ODE and moments
    intro g hg
    have hg0 : g ≠ 0 := ne_of_gt hg
    have h0 : axonalKernel g 0 = 0 := by unfold axonalKernel; simp
    have hderiv_all : ∀ t : ℝ,
        let g' := fun u => g ^ 2 * (1 - g * u) * Real.exp (-g * u)
        let g'' := fun u => g ^ 3 * (g * u - 2) * Real.exp (-g * u)
        HasDerivAt (axonalKernel g) (g' t) t ∧
        HasDerivAt g' (g'' t) t ∧
        g'' t / g ^ 2 + (2 / g) * g' t + axonalKernel g t = 0 := by
      intro t
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · have hlin : HasDerivAt (fun u : ℝ => g ^ 2 * u) (g ^ 2) t :=
          ((hasDerivAt_id' t).const_mul (g ^ 2)).congr_deriv (by ring)
        exact (hlin.fun_mul (hasDerivAt_exp_mul (-g) t)).congr_deriv (by ring)
      · have hlin : HasDerivAt (fun u : ℝ => g ^ 2 * (1 - g * u)) (-(g ^ 3)) t := by
          have h1 : HasDerivAt (fun u : ℝ => 1 - g * u) (-g) t :=
            ((hasDerivAt_const t (1 : ℝ)).fun_sub
              ((hasDerivAt_id' t).const_mul g)).congr_deriv (by ring)
          exact (h1.const_mul (g ^ 2)).congr_deriv (by ring)
        exact (hlin.fun_mul (hasDerivAt_exp_mul (-g) t)).congr_deriv (by ring)
      · unfold axonalKernel
        field_simp [hg0]
        ring
    have hderiv0 : HasDerivAt (axonalKernel g) (g ^ 2) 0 := by
      refine (hderiv_all 0).1.congr_deriv ?_
      dsimp only; simp [mul_zero, Real.exp_zero]
    have hm0 : ∫ t in Set.Ioi (0 : ℝ), axonalKernel g t = 1 := by
      have hrew : axonalKernel g = fun t : ℝ => g ^ 2 * (t * Real.exp (-g * t)) := by
        funext t; unfold axonalKernel; ring
      rw [hrew, MeasureTheory.integral_const_mul, integral_id_mul_exp_neg_mul_Ioi hg]
      field_simp [hg0]
    have hm1 : ∫ t in Set.Ioi (0 : ℝ), t * axonalKernel g t = 2 / g := by
      have hrew : (fun t : ℝ => t * axonalKernel g t) =
          fun t : ℝ => g ^ 2 * (t ^ 2 * Real.exp (-g * t)) := by
        funext t; unfold axonalKernel; ring
      rw [hrew, MeasureTheory.integral_const_mul, integral_sq_mul_exp_neg_mul_Ioi hg]
      field_simp [hg0]
    exact ⟨h0, hderiv0, hderiv_all, hm0, hm1⟩
  · -- Part 4: Exact C^1-periodic steady-state DBS pulse-train response & DC average
    intro a b T w A ha hab hw hwT
    dsimp only
    have hb : 0 < b := lt_trans ha hab
    have hT : 0 < T := lt_trans hw hwT
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hba0 : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hT0 : T ≠ 0 := ne_of_gt hT
    have heaT : 1 - Real.exp (-a * T) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    have hebT : 1 - Real.exp (-b * T) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    set Ca := (b / (b - a)) * ((1 - Real.exp (-a * (T - w))) / (1 - Real.exp (-a * T)))
    set Cb := (a / (b - a)) * ((1 - Real.exp (-b * (T - w))) / (1 - Real.exp (-b * T)))
    set Da := (b / (b - a)) * ((Real.exp (a * w) - 1) / (1 - Real.exp (-a * T)))
    set Db := (a / (b - a)) * ((Real.exp (b * w) - 1) / (1 - Real.exp (-b * T)))
    have h1_ode : ∀ t : ℝ,
        HasDerivAt (dbsPeriodicOn a b T w A)
          (A * (a * Ca * Real.exp (-a * t) - b * Cb * Real.exp (-b * t))) t ∧
        HasDerivAt (fun t => A * (a * Ca * Real.exp (-a * t) - b * Cb * Real.exp (-b * t)))
          (A * (-a ^ 2 * Ca * Real.exp (-a * t) + b ^ 2 * Cb * Real.exp (-b * t))) t ∧
        A * (-a ^ 2 * Ca * Real.exp (-a * t) + b ^ 2 * Cb * Real.exp (-b * t)) / (a * b) +
          (1 / a + 1 / b) * (A * (a * Ca * Real.exp (-a * t) - b * Cb * Real.exp (-b * t))) +
          dbsPeriodicOn a b T w A t = A := by
      intro t
      have hfn : dbsPeriodicOn a b T w A =
          fun u => A * (1 - Ca * Real.exp (-a * u) + Cb * Real.exp (-b * u)) := by
        funext u; unfold dbsPeriodicOn; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hfn]
        have hd1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_exp_mul (-a) t).const_mul Ca)).fun_add
            ((hasDerivAt_exp_mul (-b) t).const_mul Cb)
        exact (hd1.const_mul A).congr_deriv (by ring)
      · have hd2 := (((hasDerivAt_exp_mul (-a) t).const_mul (a * Ca)).fun_sub
            ((hasDerivAt_exp_mul (-b) t).const_mul (b * Cb))).const_mul A
        exact hd2.congr_deriv (by ring)
      · rw [hfn]
        field_simp [ha0, hb0]
        ring
    have h2_ode : ∀ t : ℝ,
        HasDerivAt (dbsPeriodicOff a b T w A)
          (A * (-a * Da * Real.exp (-a * t) + b * Db * Real.exp (-b * t))) t ∧
        HasDerivAt (fun t => A * (-a * Da * Real.exp (-a * t) + b * Db * Real.exp (-b * t)))
          (A * (a ^ 2 * Da * Real.exp (-a * t) - b ^ 2 * Db * Real.exp (-b * t))) t ∧
        A * (a ^ 2 * Da * Real.exp (-a * t) - b ^ 2 * Db * Real.exp (-b * t)) / (a * b) +
          (1 / a + 1 / b) * (A * (-a * Da * Real.exp (-a * t) + b * Db * Real.exp (-b * t))) +
          dbsPeriodicOff a b T w A t = 0 := by
      intro t
      have hfn : dbsPeriodicOff a b T w A =
          fun u => A * (Da * Real.exp (-a * u) - Db * Real.exp (-b * u)) := by
        funext u; unfold dbsPeriodicOff; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hfn]
        have hd1 := (((hasDerivAt_exp_mul (-a) t).const_mul Da).fun_sub
            ((hasDerivAt_exp_mul (-b) t).const_mul Db)).const_mul A
        exact hd1.congr_deriv (by ring)
      · have hd2 := (((hasDerivAt_exp_mul (-a) t).const_mul (-a * Da)).fun_add
            ((hasDerivAt_exp_mul (-b) t).const_mul (b * Db))).const_mul A
        exact hd2.congr_deriv (by ring)
      · rw [hfn]
        field_simp [ha0, hb0]
        ring
    -- Helper exponential identities at t = w and t = T
    have hCa_Da : (Ca + Da) * Real.exp (-a * w) = b / (b - a) := by
      have he1 : Real.exp (-a * (T - w)) * Real.exp (-a * w) = Real.exp (-a * T) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (a * w) * Real.exp (-a * w) = 1 := by
        rw [← Real.exp_add]; simp
      have hnum : ((1 - Real.exp (-a * (T - w))) + (Real.exp (a * w) - 1)) * Real.exp (-a * w) =
          1 - Real.exp (-a * T) := by linear_combination -he1 + he2
      have hrew : (Ca + Da) * Real.exp (-a * w) =
          (b / (b - a)) *
            ((((1 - Real.exp (-a * (T - w))) + (Real.exp (a * w) - 1)) * Real.exp (-a * w)) /
              (1 - Real.exp (-a * T))) := by simp only [Ca, Da]; ring
      rw [hrew, hnum, div_self heaT, mul_one]
    have hCb_Db : (Cb + Db) * Real.exp (-b * w) = a / (b - a) := by
      have he1 : Real.exp (-b * (T - w)) * Real.exp (-b * w) = Real.exp (-b * T) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (b * w) * Real.exp (-b * w) = 1 := by
        rw [← Real.exp_add]; simp
      have hnum : ((1 - Real.exp (-b * (T - w))) + (Real.exp (b * w) - 1)) * Real.exp (-b * w) =
          1 - Real.exp (-b * T) := by linear_combination -he1 + he2
      have hrew : (Cb + Db) * Real.exp (-b * w) =
          (a / (b - a)) *
            ((((1 - Real.exp (-b * (T - w))) + (Real.exp (b * w) - 1)) * Real.exp (-b * w)) /
              (1 - Real.exp (-b * T))) := by simp only [Cb, Db]; ring
      rw [hrew, hnum, div_self hebT, mul_one]
    have hCa_DaT : Ca + Da * Real.exp (-a * T) = b / (b - a) := by
      have he : Real.exp (a * w) * Real.exp (-a * T) = Real.exp (-a * (T - w)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnum : (1 - Real.exp (-a * (T - w))) + (Real.exp (a * w) - 1) * Real.exp (-a * T) =
          1 - Real.exp (-a * T) := by linear_combination he
      have hrew : Ca + Da * Real.exp (-a * T) =
          (b / (b - a)) *
            (((1 - Real.exp (-a * (T - w))) + (Real.exp (a * w) - 1) * Real.exp (-a * T)) /
              (1 - Real.exp (-a * T))) := by simp only [Ca, Da]; ring
      rw [hrew, hnum, div_self heaT, mul_one]
    have hCb_DbT : Cb + Db * Real.exp (-b * T) = a / (b - a) := by
      have he : Real.exp (b * w) * Real.exp (-b * T) = Real.exp (-b * (T - w)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnum : (1 - Real.exp (-b * (T - w))) + (Real.exp (b * w) - 1) * Real.exp (-b * T) =
          1 - Real.exp (-b * T) := by linear_combination he
      have hrew : Cb + Db * Real.exp (-b * T) =
          (a / (b - a)) *
            (((1 - Real.exp (-b * (T - w))) + (Real.exp (b * w) - 1) * Real.exp (-b * T)) /
              (1 - Real.exp (-b * T))) := by simp only [Cb, Db]; ring
      rw [hrew, hnum, div_self hebT, mul_one]
    have hsub : b / (b - a) - a / (b - a) = 1 := by field_simp [hba0]
    have hzero : a * (b / (b - a)) - b * (a / (b - a)) = 0 := by field_simp [hba0]; ring
    have hmatch_w : dbsPeriodicOn a b T w A w = dbsPeriodicOff a b T w A w := by
      unfold dbsPeriodicOn dbsPeriodicOff
      change A * (1 - Ca * Real.exp (-a * w) + Cb * Real.exp (-b * w)) =
        A * (Da * Real.exp (-a * w) - Db * Real.exp (-b * w))
      linear_combination -A * hCa_Da + A * hCb_Db - A * hsub
    have hmatch_w' : A * (a * Ca * Real.exp (-a * w) - b * Cb * Real.exp (-b * w)) =
        A * (-a * Da * Real.exp (-a * w) + b * Db * Real.exp (-b * w)) := by
      linear_combination A * a * hCa_Da - A * b * hCb_Db - A * hzero
    have hmatch_0T : dbsPeriodicOn a b T w A 0 = dbsPeriodicOff a b T w A T := by
      unfold dbsPeriodicOn dbsPeriodicOff
      change A * (1 - Ca * Real.exp (-a * 0) + Cb * Real.exp (-b * 0)) =
        A * (Da * Real.exp (-a * T) - Db * Real.exp (-b * T))
      simp only [mul_zero, Real.exp_zero, mul_one]
      linear_combination -A * hCa_DaT + A * hCb_DbT - A * hsub
    have hmatch_0T' : A * (a * Ca * Real.exp (-a * 0) - b * Cb * Real.exp (-b * 0)) =
        A * (-a * Da * Real.exp (-a * T) + b * Db * Real.exp (-b * T)) := by
      simp only [mul_zero, Real.exp_zero, mul_one]
      linear_combination A * a * hCa_DaT - A * b * hCb_DbT - A * hzero
    have havg : ((∫ t in (0 : ℝ)..w, dbsPeriodicOn a b T w A t) +
        (∫ t in w..T, dbsPeriodicOff a b T w A t)) / T = A * (w / T) := by
      let F1 : ℝ → ℝ := fun t => A * (t + (Ca / a) * Real.exp (-a * t) - (Cb / b) * Real.exp (-b * t))
      let F2 : ℝ → ℝ := fun t => A * (-(Da / a) * Real.exp (-a * t) + (Db / b) * Real.exp (-b * t))
      have hF1 : ∀ t ∈ Set.uIcc (0 : ℝ) w, HasDerivAt F1 (dbsPeriodicOn a b T w A t) t := by
        intro t _
        have hd := (((hasDerivAt_id' t).fun_add
            ((hasDerivAt_exp_mul (-a) t).const_mul (Ca / a))).fun_sub
            ((hasDerivAt_exp_mul (-b) t).const_mul (Cb / b))).const_mul A
        refine hd.congr_deriv ?_
        unfold dbsPeriodicOn
        change A * (1 + Ca / a * (-a * Real.exp (-a * t)) - Cb / b * (-b * Real.exp (-b * t))) =
          A * (1 - Ca * Real.exp (-a * t) + Cb * Real.exp (-b * t))
        field_simp [ha0, hb0]
        ring
      have hF2 : ∀ t ∈ Set.uIcc w T, HasDerivAt F2 (dbsPeriodicOff a b T w A t) t := by
        intro t _
        have hd := (((hasDerivAt_exp_mul (-a) t).const_mul (-(Da / a))).fun_add
            ((hasDerivAt_exp_mul (-b) t).const_mul (Db / b))).const_mul A
        refine hd.congr_deriv ?_
        unfold dbsPeriodicOff
        change A * (-(Da / a) * (-a * Real.exp (-a * t)) + Db / b * (-b * Real.exp (-b * t))) =
          A * (Da * Real.exp (-a * t) - Db * Real.exp (-b * t))
        field_simp [ha0, hb0]
        ring
      have hint1 : IntervalIntegrable (dbsPeriodicOn a b T w A) MeasureTheory.volume 0 w :=
        (Continuous.intervalIntegrable
          (by
            have hfn : dbsPeriodicOn a b T w A =
                fun u => A * (1 - Ca * Real.exp (-a * u) + Cb * Real.exp (-b * u)) := by
              funext u; unfold dbsPeriodicOn; rfl
            rw [hfn]
            exact continuous_const.mul
              ((continuous_const.sub (continuous_const.mul
                (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).add
                (continuous_const.mul
                  (Real.continuous_exp.comp (continuous_const.mul continuous_id))))) 0 w)
      have hint2 : IntervalIntegrable (dbsPeriodicOff a b T w A) MeasureTheory.volume w T :=
        (Continuous.intervalIntegrable
          (by
            have hfn : dbsPeriodicOff a b T w A =
                fun u => A * (Da * Real.exp (-a * u) - Db * Real.exp (-b * u)) := by
              funext u; unfold dbsPeriodicOff; rfl
            rw [hfn]
            exact continuous_const.mul
              ((continuous_const.mul
                (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
                (continuous_const.mul
                  (Real.continuous_exp.comp (continuous_const.mul continuous_id))))) w T)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1 hint1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 hint2]
      simp only [F1, F2, mul_zero, Real.exp_zero, mul_one, zero_add]
      have htot : (Ca + Da) * Real.exp (-a * w) - (Ca + Da * Real.exp (-a * T)) = 0 := by
        linarith [hCa_Da, hCa_DaT]
      have htotb : (Cb + Db) * Real.exp (-b * w) - (Cb + Db * Real.exp (-b * T)) = 0 := by
        linarith [hCb_Db, hCb_DbT]
      have hsum_eq : A * (w + Ca / a * Real.exp (-a * w) - Cb / b * Real.exp (-b * w)) -
          A * (Ca / a - Cb / b) +
          (A * (-(Da / a) * Real.exp (-a * T) + Db / b * Real.exp (-b * T)) -
            A * (-(Da / a) * Real.exp (-a * w) + Db / b * Real.exp (-b * w))) =
          A * w + (A / a) * ((Ca + Da) * Real.exp (-a * w) - (Ca + Da * Real.exp (-a * T))) -
            (A / b) * ((Cb + Db) * Real.exp (-b * w) - (Cb + Db * Real.exp (-b * T))) := by
        field_simp [ha0, hb0]; ring
      rw [hsum_eq, htot, htotb]
      field_simp [hT0]
      ring
    exact ⟨h1_ode, h2_ode, hmatch_w, hmatch_w', hmatch_0T, hmatch_0T', havg⟩
  · -- Part 5: Harmonic transfer attenuation |H(n omega)|^2 < (a b / omega^2)^2
    intro a b fStim ha hb hf n hn
    dsimp only
    unfold synTransferMagSq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hom : 0 < 2 * Real.pi * (n : ℝ) * fStim := by
      have := Real.pi_pos; positivity
    have hnum : 0 < a ^ 2 * b ^ 2 := by positivity
    have hden1 : (2 * Real.pi * (n : ℝ) * fStim) ^ 4 <
        (a ^ 2 + (2 * Real.pi * (n : ℝ) * fStim) ^ 2) *
          (b ^ 2 + (2 * Real.pi * (n : ℝ) * fStim) ^ 2) := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
      have ho2 : 0 < (2 * Real.pi * (n : ℝ) * fStim) ^ 2 := sq_pos_of_pos hom
      nlinarith
    have hrew : (a * b / (2 * Real.pi * (n : ℝ) * fStim) ^ 2) ^ 2 =
        a ^ 2 * b ^ 2 / (2 * Real.pi * (n : ℝ) * fStim) ^ 4 := by
      field_simp [ne_of_gt hom]
    rw [hrew]
    exact div_lt_div_of_pos_left hnum (by positivity) hden1
  · -- Part 6: Frequency-amplitude trade-off invariance
    intro nuAx phiMax w fStim c hc
    unfold dbsMeanVoltage
    field_simp [hc]
  · -- Part 7: Fig. 2(a) t_width = 130 ms pulse-overlap & 1000x DC inflation erratum
    dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro t
      let k0 : ℤ := ⌈130 * t⌉ - 1
      let S : Finset ℤ := Finset.Icc (k0 - 15) k0
      refine ⟨S, ?_, ?_⟩
      · simp only [S, Int.card_Icc]
        omega
      · intro j hj
        have hj_mem := Finset.mem_Icc.mp hj
        have hj_le : (j : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hj_mem.2
        have hj_ge : (k0 : ℝ) - 15 ≤ (j : ℝ) := by exact_mod_cast hj_mem.1
        have hceil_lt : (k0 : ℝ) < 130 * t := by
          have : (⌈130 * t⌉ : ℝ) - 1 < 130 * t := by
            linarith [Int.ceil_lt_add_one (130 * t)]
          simpa [k0, Int.cast_sub] using this
        have hceil_ge : 130 * t - 1 ≤ (k0 : ℝ) := by
          have : 130 * t ≤ (⌈130 * t⌉ : ℝ) := Int.le_ceil (130 * t)
          simpa [k0, Int.cast_sub] using this
        unfold topHat
        rw [if_pos]
        constructor <;> linarith
    · intro nuAx phiMax
      unfold dbsMeanVoltage
      ring

/-! ## Proof of Statement 3: 8-Population CTBG Reduction, Uniqueness & Global Existence -/

theorem solution_ctbg_steady_state_exact_reduction_and_existence :
    StatementCTBGSteadyStateExactReductionAndExistence := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact bijective equivalence Eqs. (8)-(15) <-> Eqs. (16)-(20)
    intro P
    constructor
    · intro st h8
      rcases h8 with ⟨he, hr, hs, hd1, hd2, hp1, hp2, hz⟩
      unfold IsCTBGSteadyState5
      dsimp only
      refine ⟨by linarith, ?_, by linarith, by linarith, ?_⟩
      · rw [← hr, ← hz, ← hp1]; linarith
      · rw [← hz]
        have hcomm : P.nu_p2d2 * st.pd2 + P.nu_p2p2 * st.pp2 + P.nu_p2z * st.pz + P.dVp2 =
            P.nu_p2z * st.pz + P.nu_p2d2 * st.pd2 + P.nu_p2p2 * st.pp2 + P.dVp2 := by ring
        rw [hcomm]; linarith [hp2]
    · intro pe ps pd1 pd2 pp2 h5
      unfold IsCTBGSteadyState5 at h5
      dsimp only at h5
      rcases h5 with ⟨h16, h17, h18, h19, h20⟩
      let pr0 := sigmoid P.Qr P.thr P.sigp (P.nu_re * pe + P.nu_rs * ps)
      let pz0 := sigmoid P.Qz P.thz P.sigp (P.nu_ze * pe + P.nu_zp2 * pp2 + P.dVz)
      let pp10 := sigmoid P.Qp1 P.thp1 P.sigp
        (P.nu_p1z * pz0 + P.nu_p1d1 * pd1 + P.nu_p1p2 * pp2 + P.dVp1)
      refine ⟨⟨pe, pr0, ps, pd1, pd2, pp10, pp2, pz0⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
      · refine ⟨by linarith, rfl, by linarith, by linarith, by linarith, rfl, ?_, rfl⟩
        have hcomm : P.nu_p2z * pz0 + P.nu_p2d2 * pd2 + P.nu_p2p2 * pp2 + P.dVp2 =
            P.nu_p2d2 * pd2 + P.nu_p2p2 * pp2 + P.nu_p2z * pz0 + P.dVp2 := by ring
        rw [hcomm]; linarith
      · rintro ⟨pe', pr', ps', pd1', pd2', pp1', pp2', pz'⟩
          ⟨hpe, hps, hpd1, hpd2, hpp2, ⟨_, hpr', _, _, _, hpp1', _, hpz'⟩⟩
        dsimp only at hpe hps hpd1 hpd2 hpp2 hpr' hpp1' hpz'
        subst hpe hps hpd1 hpd2 hpp2
        have hpr_eq : pr' = pr0 := hpr'
        have hpz_eq : pz' = pz0 := hpz'
        have hpp1_eq : pp1' = pp10 := by rw [hpz_eq] at hpp1'; exact hpp1'
        rw [hpr_eq, hpp1_eq, hpz_eq]
  · -- Part 2: Sub-equilibrium uniqueness & global 8-pop positive steady-state existence
    intro P hAdm
    rcases hAdm with ⟨hsig, hQe, hQr, hQs, hQd1, hQd2, hQp1, hQp2, hQz,
      hee, hd1d1, hd2d2, hp2z, hzp2, hp2p2⟩
    have h_pe_uniq : ∀ ps : ℝ, ∃! pe : ℝ,
        pe = sigmoid P.Qe P.the P.sigp ((P.nu_ee + P.nu_ei) * pe + P.nu_es * ps) := by
      intro ps
      refine exists_unique_fixed_point_of_antitone hQe ?_ ?_ (fun x => sigmoid_pos_lt hQe _)
      · exact (sigmoid_continuous P.Qe P.the P.sigp).comp
          ((continuous_const.mul continuous_id).add continuous_const)
      · intro x y hxy
        exact (sigmoid_strictMono hQe hsig).monotone (by nlinarith)
    have h_pd1_uniq : ∀ pe ps : ℝ, ∃! pd1 : ℝ,
        pd1 = sigmoid P.Qd1 P.thd1 P.sigp (P.nu_d1e * pe + P.nu_d1s * ps + P.nu_d1d1 * pd1) := by
      intro pe ps
      refine exists_unique_fixed_point_of_antitone hQd1 ?_ ?_ (fun x => sigmoid_pos_lt hQd1 _)
      · exact (sigmoid_continuous P.Qd1 P.thd1 P.sigp).comp
          (continuous_const.add (continuous_const.mul continuous_id))
      · intro x y hxy
        exact (sigmoid_strictMono hQd1 hsig).monotone (by nlinarith)
    have h_pd2_uniq : ∀ pe ps : ℝ, ∃! pd2 : ℝ,
        pd2 = sigmoid P.Qd2 P.thd2 P.sigp (P.nu_d2e * pe + P.nu_d2s * ps + P.nu_d2d2 * pd2) := by
      intro pe ps
      refine exists_unique_fixed_point_of_antitone hQd2 ?_ ?_ (fun x => sigmoid_pos_lt hQd2 _)
      · exact (sigmoid_continuous P.Qd2 P.thd2 P.sigp).comp
          (continuous_const.add (continuous_const.mul continuous_id))
      · intro x y hxy
        exact (sigmoid_strictMono hQd2 hsig).monotone (by nlinarith)
    have h_gpestn_uniq : ∀ pe pd2 : ℝ, ∃! p : ℝ × ℝ,
        IsGPeSTNEq P.Qz P.Qp2 P.thz P.thp2 P.sigp P.nu_p2z P.nu_zp2 P.nu_p2p2
          (P.nu_ze * pe) (P.nu_p2d2 * pd2) P.dVz P.dVp2 p.1 p.2 := by
      intro pe pd2
      let Fp2 : ℝ → ℝ := fun pp2 =>
        sigmoid P.Qp2 P.thp2 P.sigp
          (P.nu_p2d2 * pd2 + P.nu_p2z *
            sigmoid P.Qz P.thz P.sigp (P.nu_ze * pe + P.nu_zp2 * pp2 + P.dVz) +
            P.nu_p2p2 * pp2 + P.dVp2)
      have hFp2_cont : Continuous Fp2 :=
        (sigmoid_continuous P.Qp2 P.thp2 P.sigp).comp
          ((((continuous_const.add (continuous_const.mul
            ((sigmoid_continuous P.Qz P.thz P.sigp).comp
              ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)))).add
            (continuous_const.mul continuous_id)).add continuous_const))
      have hFp2_anti : Antitone Fp2 := by
        intro x y hxy
        have hz_le : sigmoid P.Qz P.thz P.sigp (P.nu_ze * pe + P.nu_zp2 * y + P.dVz) ≤
            sigmoid P.Qz P.thz P.sigp (P.nu_ze * pe + P.nu_zp2 * x + P.dVz) :=
          (sigmoid_strictMono hQz hsig).monotone (by nlinarith)
        exact (sigmoid_strictMono hQp2 hsig).monotone (by nlinarith)
      obtain ⟨pp2Star, hpp2Star, hpp2_u⟩ :=
        exists_unique_fixed_point_of_antitone hQp2 hFp2_cont hFp2_anti
          (fun x => sigmoid_pos_lt hQp2 _)
      let pzStar := sigmoid P.Qz P.thz P.sigp (P.nu_ze * pe + P.nu_zp2 * pp2Star + P.dVz)
      refine ⟨(pzStar, pp2Star), ⟨rfl, hpp2Star⟩, ?_⟩
      rintro ⟨pz', pp2'⟩ ⟨hpz', hpp2'⟩
      have hpp2_eq : pp2' = pp2Star := hpp2_u pp2' (by dsimp only [Fp2]; rw [← hpz']; exact hpp2')
      subst hpp2_eq
      exact Prod.ext hpz' rfl
    -- Construct continuous 1D reduction functions of ps
    let peFun : ℝ → ℝ := fun ps => (h_pe_uniq ps).choose
    have hpe_eq : ∀ ps, peFun ps =
        sigmoid P.Qe P.the P.sigp ((P.nu_ee + P.nu_ei) * peFun ps + P.nu_es * ps) :=
      fun ps => (h_pe_uniq ps).choose_spec.1
    have hpe_cont : Continuous peFun := by
      refine continuous_unique_root_of_antitone
        (G := fun ps x => sigmoid P.Qe P.the P.sigp ((P.nu_ee + P.nu_ei) * x + P.nu_es * ps))
        (fun x => (sigmoid_continuous P.Qe P.the P.sigp).comp
          (continuous_const.add (continuous_const.mul continuous_id)))
        (fun ps x y hxy => (sigmoid_strictMono hQe hsig).monotone (by nlinarith)) hpe_eq
    let pd1Fun : ℝ → ℝ := fun ps => (h_pd1_uniq (peFun ps) ps).choose
    have hpd1_eq : ∀ ps, pd1Fun ps =
        sigmoid P.Qd1 P.thd1 P.sigp (P.nu_d1e * peFun ps + P.nu_d1s * ps + P.nu_d1d1 * pd1Fun ps) :=
      fun ps => (h_pd1_uniq (peFun ps) ps).choose_spec.1
    have hpd1_cont : Continuous pd1Fun := by
      refine continuous_unique_root_of_antitone
        (G := fun ps x => sigmoid P.Qd1 P.thd1 P.sigp
          (P.nu_d1e * peFun ps + P.nu_d1s * ps + P.nu_d1d1 * x))
        (fun x => (sigmoid_continuous P.Qd1 P.thd1 P.sigp).comp
          (((continuous_const.mul hpe_cont).add (continuous_const.mul continuous_id)).add continuous_const))
        (fun ps x y hxy => (sigmoid_strictMono hQd1 hsig).monotone (by nlinarith)) hpd1_eq
    let pd2Fun : ℝ → ℝ := fun ps => (h_pd2_uniq (peFun ps) ps).choose
    have hpd2_eq : ∀ ps, pd2Fun ps =
        sigmoid P.Qd2 P.thd2 P.sigp (P.nu_d2e * peFun ps + P.nu_d2s * ps + P.nu_d2d2 * pd2Fun ps) :=
      fun ps => (h_pd2_uniq (peFun ps) ps).choose_spec.1
    have hpd2_cont : Continuous pd2Fun := by
      refine continuous_unique_root_of_antitone
        (G := fun ps x => sigmoid P.Qd2 P.thd2 P.sigp
          (P.nu_d2e * peFun ps + P.nu_d2s * ps + P.nu_d2d2 * x))
        (fun x => (sigmoid_continuous P.Qd2 P.thd2 P.sigp).comp
          (((continuous_const.mul hpe_cont).add (continuous_const.mul continuous_id)).add continuous_const))
        (fun ps x y hxy => (sigmoid_strictMono hQd2 hsig).monotone (by nlinarith)) hpd2_eq
    let pp2Fun : ℝ → ℝ := fun ps => (h_gpestn_uniq (peFun ps) (pd2Fun ps)).choose.2
    let pzFun : ℝ → ℝ := fun ps =>
      sigmoid P.Qz P.thz P.sigp (P.nu_ze * peFun ps + P.nu_zp2 * pp2Fun ps + P.dVz)
    have hpp2_eq : ∀ ps, pp2Fun ps =
        sigmoid P.Qp2 P.thp2 P.sigp
          (P.nu_p2d2 * pd2Fun ps + P.nu_p2z *
            sigmoid P.Qz P.thz P.sigp (P.nu_ze * peFun ps + P.nu_zp2 * pp2Fun ps + P.dVz) +
            P.nu_p2p2 * pp2Fun ps + P.dVp2) := by
      intro ps
      have hspec := (h_gpestn_uniq (peFun ps) (pd2Fun ps)).choose_spec.1
      rw [← hspec.1]
      exact hspec.2
    have hpp2_cont : Continuous pp2Fun := by
      refine continuous_unique_root_of_antitone
        (G := fun ps x => sigmoid P.Qp2 P.thp2 P.sigp
          (P.nu_p2d2 * pd2Fun ps + P.nu_p2z *
            sigmoid P.Qz P.thz P.sigp (P.nu_ze * peFun ps + P.nu_zp2 * x + P.dVz) +
            P.nu_p2p2 * x + P.dVp2))
        (fun x => (sigmoid_continuous P.Qp2 P.thp2 P.sigp).comp
          ((((continuous_const.mul hpd2_cont).add (continuous_const.mul
            ((sigmoid_continuous P.Qz P.thz P.sigp).comp
              (((continuous_const.mul hpe_cont).add continuous_const).add continuous_const)))).add
            continuous_const).add continuous_const))
        (fun ps x y hxy => by
          have hz_le : sigmoid P.Qz P.thz P.sigp (P.nu_ze * peFun ps + P.nu_zp2 * y + P.dVz) ≤
              sigmoid P.Qz P.thz P.sigp (P.nu_ze * peFun ps + P.nu_zp2 * x + P.dVz) :=
            (sigmoid_strictMono hQz hsig).monotone (by nlinarith)
          exact (sigmoid_strictMono hQp2 hsig).monotone (by nlinarith))
        hpp2_eq
    have hpz_cont : Continuous pzFun :=
      (sigmoid_continuous P.Qz P.thz P.sigp).comp
        (((continuous_const.mul hpe_cont).add (continuous_const.mul hpp2_cont)).add continuous_const)
    let prFun : ℝ → ℝ := fun ps => sigmoid P.Qr P.thr P.sigp (P.nu_re * peFun ps + P.nu_rs * ps)
    have hpr_cont : Continuous prFun :=
      (sigmoid_continuous P.Qr P.thr P.sigp).comp
        ((continuous_const.mul hpe_cont).add (continuous_const.mul continuous_id))
    let pp1Fun : ℝ → ℝ := fun ps =>
      sigmoid P.Qp1 P.thp1 P.sigp
        (P.nu_p1z * pzFun ps + P.nu_p1d1 * pd1Fun ps + P.nu_p1p2 * pp2Fun ps + P.dVp1)
    have hpp1_cont : Continuous pp1Fun :=
      (sigmoid_continuous P.Qp1 P.thp1 P.sigp).comp
        ((((continuous_const.mul hpz_cont).add (continuous_const.mul hpd1_cont)).add
          (continuous_const.mul hpp2_cont)).add continuous_const)
    let gFun : ℝ → ℝ := fun ps =>
      ps - sigmoid P.Qs P.ths P.sigp
        (P.nu_se * peFun ps + P.nu_sr * prFun ps + P.nu_sp1 * pp1Fun ps + P.nu_sn * P.phi_n)
    have hg_cont : Continuous gFun :=
      continuous_id.sub ((sigmoid_continuous P.Qs P.ths P.sigp).comp
        ((((continuous_const.mul hpe_cont).add (continuous_const.mul hpr_cont)).add
          (continuous_const.mul hpp1_cont)).add continuous_const))
    have hg0 : gFun 0 ≤ 0 := by
      simp only [gFun]
      linarith [(sigmoid_pos_lt (theta := P.ths) (sigp := P.sigp) hQs
        (P.nu_se * peFun 0 + P.nu_sr * prFun 0 + P.nu_sp1 * pp1Fun 0 + P.nu_sn * P.phi_n)).1]
    have hgQ : 0 ≤ gFun P.Qs := by
      simp only [gFun]
      linarith [(sigmoid_pos_lt (theta := P.ths) (sigp := P.sigp) hQs
        (P.nu_se * peFun P.Qs + P.nu_sr * prFun P.Qs + P.nu_sp1 * pp1Fun P.Qs + P.nu_sn * P.phi_n)).2]
    obtain ⟨psStar, _, hpsStar⟩ :=
      intermediate_value_Icc (le_of_lt hQs) hg_cont.continuousOn ⟨hg0, hgQ⟩
    let st : CTBGState :=
      ⟨peFun psStar, prFun psStar, psStar, pd1Fun psStar, pd2Fun psStar,
        pp1Fun psStar, pp2Fun psStar, pzFun psStar⟩
    have hst8 : IsCTBGSteadyState8 P st := by
      refine ⟨hpe_eq psStar, rfl, ?_, hpd1_eq psStar, hpd2_eq psStar, rfl, ?_, rfl⟩
      · simp only [gFun] at hpsStar; linarith
      · have h2 := hpp2_eq psStar
        dsimp only [st, pzFun]
        convert h2 using 2
        ring
    refine ⟨h_pe_uniq, h_pd1_uniq, h_pd2_uniq, h_gpestn_uniq, st, hst8, ?_⟩
    rcases hst8 with ⟨he, hr, hs, hd1, hd2, hp1, hp2, hz⟩
    rw [he, hr, hs, hd1, hd2, hp1, hp2, hz]
    exact ⟨(sigmoid_pos_lt hQe _).1, (sigmoid_pos_lt hQe _).2,
      (sigmoid_pos_lt hQr _).1, (sigmoid_pos_lt hQr _).2,
      (sigmoid_pos_lt hQs _).1, (sigmoid_pos_lt hQs _).2,
      (sigmoid_pos_lt hQd1 _).1, (sigmoid_pos_lt hQd1 _).2,
      (sigmoid_pos_lt hQd2 _).1, (sigmoid_pos_lt hQd2 _).2,
      (sigmoid_pos_lt hQp1 _).1, (sigmoid_pos_lt hQp1 _).2,
      (sigmoid_pos_lt hQp2 _).1, (sigmoid_pos_lt hQp2 _).2,
      (sigmoid_pos_lt hQz _).1, (sigmoid_pos_lt hQz _).2⟩
  · -- Part 3: Table 1 satisfies admissibility for any Qs > 0 and arbitrary DBS offsets
    intro QsVal dVzVal dVp1Val dVp2Val hQs
    unfold CTBGAdmissible table1Params
    refine ⟨by norm_num, by norm_num, by norm_num, hQs, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  · -- Part 4: Audit of Table 1's omitted Q_s^max scaling Eq. (17)
    intro Qs1 Qs2 ths sigp Vs h1 _ _ hne
    unfold sigmoid
    have hden_pos : 0 < 1 + Real.exp (-(Vs - ths) / sigp) := by
      linarith [Real.exp_pos (-(Vs - ths) / sigp)]
    have hden_ne : 1 + Real.exp (-(Vs - ths) / sigp) ≠ 0 := ne_of_gt hden_pos
    constructor
    · intro heq
      apply hne
      exact (div_left_inj' hden_ne).mp heq
    · field_simp [ne_of_gt h1, hden_ne]

/-! ## Proof of Statement 4: GPe-STN Quartic Routh-Hurwitz & Hopf Bifurcation -/

theorem solution_gpe_stn_hopf_bifurcation_and_beta_frequency :
    StatementGPeSTNHopfBifurcationAndBetaFrequency := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Quartic expansion, Routh-Hurwitz minors, K_crit factorization & lower bound
    intro a b B K ha hb hB hK
    dsimp only
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hab_pos : 0 < a * b := mul_pos ha hb
    refine ⟨?_, by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · intro s
      unfold gpeSTNCharPoly
      push_cast
      ring
    · have hH2 : 2 * (a + b) * (a ^ 2 + b ^ 2 + (B + 4) * a * b) - a * b * (B + 2) * (a + b) =
          (a + b) * (2 * a ^ 2 + 2 * b ^ 2 + (B + 6) * a * b) := by ring
      rw [hH2]; positivity
    · unfold gpeSTNHopfThreshold
      field_simp [ha0, hb0]
      ring
    · unfold gpeSTNHopfThreshold
      field_simp [ha0, hb0]
      ring
    · unfold gpeSTNHopfThreshold
      have ham : 4 ≤ (a + b) ^ 2 / (a * b) := by
        rw [le_div_iff₀ hab_pos]
        nlinarith [sq_nonneg (a - b)]
      nlinarith
  · -- Part 2: Monotonicity of K_crit and omega_H in GPe self-inhibition B
    intro a b B1 B2 ha hb hB1 hB12
    have hab_pos : 0 < a * b := mul_pos ha hb
    constructor
    · unfold gpeSTNHopfThreshold
      have hratio : 0 < (a + b) ^ 2 / (a * b) :=
        div_pos (sq_pos_of_pos (add_pos ha hb)) hab_pos
      nlinarith
    · unfold gpeSTNHopfOmega
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  · -- Part 3: Exact necessary & sufficient complex-root stability equivalence
    intro a b B K ha hb hB hK
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hab_pos : 0 < a * b := mul_pos ha hb
    have hab2_pos : 0 < (a * b) ^ 2 := sq_pos_of_pos hab_pos
    -- Core complex-root real-part characterization
    have h_root_ge : ∀ s : ℂ, gpeSTNCharPoly a b B K s = 0 → 0 ≤ s.re →
        gpeSTNHopfThreshold a b B ≤ K ∧
        (0 < s.re → gpeSTNHopfThreshold a b B < K) := by
      intro s hs hx
      set x := s.re
      set y := s.im
      set D : ℂ := s ^ 2 + ((a + b : ℝ) : ℂ) * s + ((a * b : ℝ) : ℂ)
      set U := (x + a) * (x + b) - y ^ 2
      set V := y * (2 * x + a + b)
      have hD_re : D.re = U := by
        simp only [D, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          U, x, y]
        ring
      have hD_im : D.im = V := by
        simp only [D, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          V, x, y]
        ring
      have hP_re : U ^ 2 - V ^ 2 + B * a * b * U + K * a ^ 2 * b ^ 2 = 0 := by
        have h : (D ^ 2 + ((B * a * b : ℝ) : ℂ) * D + ((K * a ^ 2 * b ^ 2 : ℝ) : ℂ)).re = 0 := by
          simpa [gpeSTNCharPoly, D] using congr_arg Complex.re hs
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h
        rw [hD_re, hD_im] at h
        linarith
      have hP_im : V * (2 * U + B * a * b) = 0 := by
        have h : (D ^ 2 + ((B * a * b : ℝ) : ℂ) * D + ((K * a ^ 2 * b ^ 2 : ℝ) : ℂ)).im = 0 := by
          simpa [gpeSTNCharPoly, D] using congr_arg Complex.im hs
        simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
        rw [hD_re, hD_im] at h
        linarith
      have hV_ne : V ≠ 0 := by
        intro hV0
        have hpos : 0 < 2 * x + a + b := by linarith
        have hy0 : y = 0 := (mul_eq_zero.mp hV0).resolve_right (ne_of_gt hpos)
        have hU_pos : 0 < U := by
          simp only [U, hy0]
          have hx1 : 0 < x + a := by linarith
          have hx2 : 0 < x + b := by linarith
          nlinarith
        have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
        have hBU : 0 ≤ B * a * b * U := by positivity
        have hKab : 0 < K * a ^ 2 * b ^ 2 := by positivity
        rw [hV0] at hP_re
        linarith
      have hU_eq : U = -(B * a * b) / 2 := by
        have h2U := (mul_eq_zero.mp hP_im).resolve_left hV_ne
        linarith
      have hy2 : y ^ 2 = (x + a) * (x + b) + B * a * b / 2 := by
        simp only [U] at hU_eq; linarith
      have hV2_eq : V ^ 2 = (K - B ^ 2 / 4) * (a * b) ^ 2 := by
        linear_combination -hP_re + (U + B * a * b / 2) * hU_eq
      have hV2_form : V ^ 2 = ((x + a) * (x + b) + B * a * b / 2) * (2 * x + a + b) ^ 2 := by
        simp only [V]; rw [mul_pow, hy2]
      have hKc_id : (gpeSTNHopfThreshold a b B - B ^ 2 / 4) * (a * b) ^ 2 =
          (a * b + B * a * b / 2) * (a + b) ^ 2 := by
        unfold gpeSTNHopfThreshold; field_simp [ha0, hb0]; ring
      have hf1_pos : 0 < a * b + B * a * b / 2 := by positivity
      have hf2_pos : 0 < (a + b) ^ 2 := sq_pos_of_pos (add_pos ha hb)
      have h_ge : (gpeSTNHopfThreshold a b B - B ^ 2 / 4) * (a * b) ^ 2 ≤
          (K - B ^ 2 / 4) * (a * b) ^ 2 := by
        rw [hKc_id, ← hV2_eq, hV2_form]
        have hf1 : a * b + B * a * b / 2 ≤ (x + a) * (x + b) + B * a * b / 2 := by
          have : 0 ≤ x * (x + a + b) := by positivity
          linarith
        have hf2 : (a + b) ^ 2 ≤ (2 * x + a + b) ^ 2 := by
          have : 0 ≤ 4 * x * (x + a + b) := by positivity
          linarith
        exact mul_le_mul hf1 hf2 (le_of_lt hf2_pos) (by linarith)
      have hK_ge : gpeSTNHopfThreshold a b B ≤ K := by
        have := le_of_mul_le_mul_right h_ge hab2_pos
        linarith
      refine ⟨hK_ge, ?_⟩
      intro hx_pos
      have h_gt : (gpeSTNHopfThreshold a b B - B ^ 2 / 4) * (a * b) ^ 2 <
          (K - B ^ 2 / 4) * (a * b) ^ 2 := by
        rw [hKc_id, ← hV2_eq, hV2_form]
        have hf1 : a * b + B * a * b / 2 < (x + a) * (x + b) + B * a * b / 2 := by
          have : 0 < x * (x + a + b) := by positivity
          linarith
        have hf2 : (a + b) ^ 2 < (2 * x + a + b) ^ 2 := by
          have : 0 < 4 * x * (x + a + b) := by positivity
          linarith
        exact mul_lt_mul'' hf1 hf2 (le_of_lt hf1_pos) (le_of_lt hf2_pos)
      have := lt_of_mul_lt_mul_right h_gt (le_of_lt hab2_pos)
      linarith
    -- Construct an unstable root when K_crit < K
    have h_unstable : gpeSTNHopfThreshold a b B < K →
        ∃ s : ℂ, gpeSTNCharPoly a b B K s = 0 ∧ 0 < s.re := by
      intro hK_gt
      let phi : ℝ → ℝ := fun x =>
        ((x + a) * (x + b) + B * a * b / 2) * (2 * x + a + b) ^ 2 - (K - B ^ 2 / 4) * (a * b) ^ 2
      have hphi_cont : Continuous phi := by fun_prop
      have hphi0 : phi 0 < 0 := by
        have hKc_id : (gpeSTNHopfThreshold a b B - B ^ 2 / 4) * (a * b) ^ 2 =
            (a * b + B * a * b / 2) * (a + b) ^ 2 := by
          unfold gpeSTNHopfThreshold; field_simp [ha0, hb0]; ring
        have h0eq : phi 0 = (gpeSTNHopfThreshold a b B - K) * (a * b) ^ 2 := by
          simp only [phi, zero_add, mul_zero]; linarith [hKc_id]
        rw [h0eq]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hK_gt) hab2_pos
      let x1 : ℝ := 1 + K * (a * b) ^ 2
      have hx1_ge1 : 1 ≤ x1 := by simp only [x1]; linarith [mul_pos hK hab2_pos]
      have hx1_pos : 0 < x1 := by linarith
      have hphi1 : 0 < phi x1 := by
        have h1 : x1 ^ 2 < (x1 + a) * (x1 + b) + B * a * b / 2 := by
          have hpos : 0 < (a + b) * x1 + a * b + B * a * b / 2 := by positivity
          have heq : (x1 + a) * (x1 + b) + B * a * b / 2 =
              x1 ^ 2 + ((a + b) * x1 + a * b + B * a * b / 2) := by ring
          linarith
        have h2 : 4 * x1 ^ 2 < (2 * x1 + a + b) ^ 2 := by
          have hpos : 0 < 4 * x1 * (a + b) + (a + b) ^ 2 := by positivity
          have heq : (2 * x1 + a + b) ^ 2 = 4 * x1 ^ 2 + (4 * x1 * (a + b) + (a + b) ^ 2) := by ring
          linarith
        have h4 : x1 ≤ x1 ^ 4 := by
          have hsq : x1 ≤ x1 ^ 2 := by
            have := mul_le_mul_of_nonneg_left hx1_ge1 (le_of_lt hx1_pos)
            linarith [sq x1]
          have hq : x1 ^ 2 ≤ x1 ^ 4 := by
            have := mul_le_mul_of_nonneg_left (le_trans hx1_ge1 hsq) (sq_nonneg x1)
            have : x1 ^ 4 = x1 ^ 2 * x1 ^ 2 := by ring
            linarith
          linarith
        have h3 : 4 * x1 ^ 4 < ((x1 + a) * (x1 + b) + B * a * b / 2) * (2 * x1 + a + b) ^ 2 := by
          have hmul := mul_lt_mul'' h1 h2 (sq_nonneg x1) (by positivity)
          have : x1 ^ 2 * (4 * x1 ^ 2) = 4 * x1 ^ 4 := by ring
          linarith
        have h5 : (K - B ^ 2 / 4) * (a * b) ^ 2 < x1 := by
          have hsub : 0 ≤ (B ^ 2 / 4) * (a * b) ^ 2 := by positivity
          have heq : (K - B ^ 2 / 4) * (a * b) ^ 2 = K * (a * b) ^ 2 - (B ^ 2 / 4) * (a * b) ^ 2 := by ring
          simp only [x1]; linarith
        simp only [phi]
        linarith
      obtain ⟨xStar, hxStar_mem, hphi_xStar⟩ :=
        intermediate_value_Icc (by linarith : (0 : ℝ) ≤ x1) hphi_cont.continuousOn
          ⟨le_of_lt hphi0, le_of_lt hphi1⟩
      have hxStar_pos : 0 < xStar := by
        rcases eq_or_lt_of_le hxStar_mem.1 with h0 | hpos
        · exfalso; rw [← h0] at hphi_xStar; linarith
        · exact hpos
      let yStar : ℝ := Real.sqrt ((xStar + a) * (xStar + b) + B * a * b / 2)
      have hyStar_sq : yStar ^ 2 = (xStar + a) * (xStar + b) + B * a * b / 2 :=
        Real.sq_sqrt (by positivity)
      let sStar : ℂ := ⟨xStar, yStar⟩
      refine ⟨sStar, ?_, hxStar_pos⟩
      set D : ℂ := sStar ^ 2 + ((a + b : ℝ) : ℂ) * sStar + ((a * b : ℝ) : ℂ)
      have hU : D.re = -(B * a * b) / 2 := by
        simp only [D, sStar, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        linarith [hyStar_sq]
      have hV : D.im = yStar * (2 * xStar + a + b) := by
        simp only [D, sStar, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hV_sq : (yStar * (2 * xStar + a + b)) ^ 2 = (K - B ^ 2 / 4) * (a * b) ^ 2 := by
        rw [mul_pow, hyStar_sq]
        simp only [phi] at hphi_xStar
        linarith
      apply Complex.ext
      · change (D ^ 2 + ((B * a * b : ℝ) : ℂ) * D + ((K * a ^ 2 * b ^ 2 : ℝ) : ℂ)).re = 0
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hU, hV]
        linear_combination -hV_sq
      · change (D ^ 2 + ((B * a * b : ℝ) : ℂ) * D + ((K * a ^ 2 * b ^ 2 : ℝ) : ℂ)).im = 0
        simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hU, hV]
        ring
    constructor
    · constructor
      · intro hall
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with hEq | hLt
        · let wH := gpeSTNHopfOmega a b B
          have hwH_sq : wH ^ 2 = a * b * (1 + B / 2) := Real.sq_sqrt (by positivity)
          have hcoef : ((a + b) ^ 2 / (a * b) * (1 + B / 2) + B ^ 2 / 4) * a ^ 2 * b ^ 2 =
              (a + b) ^ 2 * a * b * (1 + B / 2) + B ^ 2 * a ^ 2 * b ^ 2 / 4 := by
            field_simp [ha0, hb0]
          have hroot : gpeSTNCharPoly a b B K (Complex.I * (wH : ℂ)) = 0 := by
            rw [← hEq]
            unfold gpeSTNCharPoly gpeSTNHopfThreshold
            have hI2 : (Complex.I * (wH : ℂ)) ^ 2 = -((a * b * (1 + B / 2) : ℝ) : ℂ) := by
              rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hwH_sq]; ring
            have hcoefC : (((a + b : ℂ) ^ 2 / ((a : ℂ) * (b : ℂ)) * (1 + (B : ℂ) / 2) +
                (B : ℂ) ^ 2 / 4) * (a : ℂ) ^ 2 * (b : ℂ) ^ 2) =
                (a + b : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 + (B : ℂ) / 2) +
                  (B : ℂ) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / 4 := by
              exact_mod_cast hcoef
            have hIw2 : (Complex.I : ℂ) ^ 2 * (wH : ℂ) ^ 2 = -((a : ℂ) * (b : ℂ) * (1 + (B : ℂ) / 2)) := by
              rw [Complex.I_sq, ← Complex.ofReal_pow, hwH_sq]
              push_cast
              ring
            rw [hI2]
            push_cast
            linear_combination hcoefC + ((a + b : ℂ) ^ 2) * hIw2
          have := hall (Complex.I * (wH : ℂ)) hroot
          simp at this
        · obtain ⟨s, hs, hre⟩ := h_unstable hLt
          linarith [hall s hs]
      · intro hK_lt s hs
        by_contra hge
        push Not at hge
        linarith [(h_root_ge s hs hge).1]
    · constructor
      · rintro ⟨s, hs, hre⟩
        exact (h_root_ge s hs (le_of_lt hre)).2 hre
      · exact h_unstable
  · -- Part 4: Exact factorization at K = K_crit and strict Hopf transversality
    intro a b B ha hb hB
    dsimp only
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    let wH := gpeSTNHopfOmega a b B
    have hwH_sq : wH ^ 2 = a * b * (1 + B / 2) := Real.sq_sqrt (by positivity)
    have hfact : ∀ s : ℂ, gpeSTNCharPoly a b B (gpeSTNHopfThreshold a b B) s =
        (s ^ 2 + ((wH ^ 2 : ℝ) : ℂ)) *
          (s ^ 2 + ((2 * (a + b) : ℝ) : ℂ) * s +
            ((a ^ 2 + b ^ 2 + (3 + B / 2) * a * b : ℝ) : ℂ)) := by
      intro s
      unfold gpeSTNCharPoly gpeSTNHopfThreshold
      rw [hwH_sq]
      have hcoef : ((a + b) ^ 2 / (a * b) * (1 + B / 2) + B ^ 2 / 4) * a ^ 2 * b ^ 2 =
          (a + b) ^ 2 * a * b * (1 + B / 2) + B ^ 2 * a ^ 2 * b ^ 2 / 4 := by
        field_simp [ha0, hb0]
      push_cast
      have hcoefC : (((a + b : ℂ) ^ 2 / ((a : ℂ) * (b : ℂ)) * (1 + (B : ℂ) / 2) +
          (B : ℂ) ^ 2 / 4) * (a : ℂ) ^ 2 * (b : ℂ) ^ 2) =
          (a + b : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 + (B : ℂ) / 2) +
            (B : ℂ) ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / 4 := by
        exact_mod_cast hcoef
      linear_combination hcoefC
    have hr1 : gpeSTNCharPoly a b B (gpeSTNHopfThreshold a b B) (Complex.I * (wH : ℂ)) = 0 := by
      rw [hfact]
      have : (Complex.I * (wH : ℂ)) ^ 2 + ((wH ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast; rw [mul_pow, Complex.I_sq]; ring
      rw [this, zero_mul]
    have hr2 : gpeSTNCharPoly a b B (gpeSTNHopfThreshold a b B) (-(Complex.I * (wH : ℂ))) = 0 := by
      rw [hfact]
      have : (-(Complex.I * (wH : ℂ))) ^ 2 + ((wH ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast; rw [neg_sq, mul_pow, Complex.I_sq]; ring
      rw [this, zero_mul]
    have htrans : (gpeSTNCharPolyDeriv a b B (Complex.I * (wH : ℂ))).re =
        -2 * a * b * (B + 2) * (a + b) := by
      unfold gpeSTNCharPolyDeriv
      simp [sq]
      nlinarith [hwH_sq]
    have htrans_neg : (gpeSTNCharPolyDeriv a b B (Complex.I * (wH : ℂ))).re < 0 := by
      rw [htrans]
      have : 0 < 2 * a * b * (B + 2) * (a + b) := by positivity
      linarith
    exact ⟨hfact, hr1, hr2, htrans, htrans_neg⟩
  · -- Part 5: Table 1 ~26 Hz beta-band frequency and K_crit bracket
    intro B hB_lo hB_hi
    have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hw_lo : (161 : ℝ) < gpeSTNHopfOmega 50 200 B := by
      unfold gpeSTNHopfOmega
      have hsq : (161 : ℝ) ^ 2 < 50 * 200 * (1 + B / 2) := by nlinarith
      calc (161 : ℝ) = Real.sqrt (161 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (50 * 200 * (1 + B / 2)) := Real.sqrt_lt_sqrt (by norm_num) hsq
    have hw_hi : gpeSTNHopfOmega 50 200 B < (164 : ℝ) := by
      unfold gpeSTNHopfOmega
      have hsq : 50 * 200 * (1 + B / 2) < (164 : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt (50 * 200 * (1 + B / 2)) < Real.sqrt (164 ^ 2) :=
            Real.sqrt_lt_sqrt (by nlinarith) hsq
        _ = 164 := Real.sqrt_sq (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith : 0 < 2 * Real.pi)]; linarith
    · rw [div_lt_iff₀ (by linarith : 0 < 2 * Real.pi)]; linarith
    · unfold gpeSTNHopfThreshold; nlinarith
    · unfold gpeSTNHopfThreshold; nlinarith

/-! ## Elementary `Real.exp` Taylor-bracket helpers for Theorem 5 -/

private lemma exp_bounds_via_div8 {x rLo rHi lo hi : ℝ}
    (hx : |x / 8| ≤ 1)
    (hrLo_nn : 0 ≤ rLo)
    (hS_lo : rLo ≤ (1 + x / 8 + (x / 8) ^ 2 / 2 + (x / 8) ^ 3 / 6 +
      (x / 8) ^ 4 / 24 + (x / 8) ^ 5 / 120) - |x / 8| ^ 6 * (7 / 4320))
    (hS_hi : (1 + x / 8 + (x / 8) ^ 2 / 2 + (x / 8) ^ 3 / 6 +
      (x / 8) ^ 4 / 24 + (x / 8) ^ 5 / 120) + |x / 8| ^ 6 * (7 / 4320) ≤ rHi)
    (hpow_lo : lo ≤ rLo ^ 8)
    (hpow_hi : rHi ^ 8 ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi := by
  have hb := Real.exp_bound hx (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, (x / 8) ^ m / (m.factorial : ℝ) =
      1 + x / 8 + (x / 8) ^ 2 / 2 + (x / 8) ^ 3 / 6 + (x / 8) ^ 4 / 24 + (x / 8) ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    ring
  have herr : ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ))) = 7 / 4320 := by
    simp only [Nat.succ_eq_add_one, Nat.factorial]
    norm_num
  rw [hsum, herr, abs_sub_le_iff] at hb
  have hexp8 : Real.exp x = (Real.exp (x / 8)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp8]
  constructor
  · exact le_trans hpow_lo (pow_le_pow_left₀ hrLo_nn (by linarith [hb.2]) 8)
  · exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (by linarith [hb.1]) 8) hpow_hi

private lemma table1_exp_main_brackets :
    ((738 / 10 : ℝ) ≤ Real.exp (142 / 33) ∧ Real.exp (142 / 33) ≤ 741 / 10) ∧
    ((343 / 100 : ℝ) ≤ Real.exp (68 / 55) ∧ Real.exp (68 / 55) ≤ 346 / 100) ∧
    ((76 : ℝ) ≤ Real.exp (13 / 3) ∧ Real.exp (13 / 3) ≤ 764 / 10) ∧
    ((394 / 100 : ℝ) ≤ Real.exp (227 / 165) ∧ Real.exp (227 / 165) ≤ 398 / 100) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exp_bounds_via_div8 (rLo := 8561 / 5000) (rHi := 4281 / 2500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_bounds_via_div8 (rLo := 11671 / 10000) (rHi := 1459 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_bounds_via_div8 (rLo := 17187 / 10000) (rHi := 17189 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_bounds_via_div8 (rLo := 2969 / 2500) (rHi := 11877 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma table1_exp_fig5b_brackets :
    ((497 / 10 : ℝ) ≤ Real.exp (43 / 11) ∧ Real.exp (43 / 11) ≤ 50) ∧
    ((264 / 100 : ℝ) ≤ Real.exp (161 / 165) ∧ Real.exp (161 / 165) ≤ 267 / 100) ∧
    ((512 / 10 : ℝ) ≤ Real.exp (130 / 33) ∧ Real.exp (130 / 33) ≤ 516 / 10) ∧
    ((315 / 100 : ℝ) ≤ Real.exp (38 / 33) ∧ Real.exp (38 / 33) ≤ 318 / 100) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exp_bounds_via_div8 (rLo := 163 / 100) (rHi := 16301 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_bounds_via_div8 (rLo := 11297 / 10000) (rHi := 5649 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_bounds_via_div8 (rLo := 8181 / 5000) (rHi := 16363 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_bounds_via_div8 (rLo := 2887 / 2500) (rHi := 11549 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma table1_gpestn_bracket (dVz dVp2 lo hi : ℝ)
    (hlo : lo < sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * lo + dVz) +
        -(1 / 5) * lo + dVp2))
    (hhi : sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * hi + dVz) +
        -(1 / 5) * hi + dVp2) < hi) :
    ∃ pz pp2 : ℝ,
      IsGPeSTNEq 500 300 10 9 (33 / 10) (12 / 5) (-(1 / 5)) (-(1 / 5)) (53 / 5) (-(6 / 25))
        dVz dVp2 pz pp2 ∧
      lo < pp2 ∧ pp2 < hi := by
  let F : ℝ → ℝ := fun pp2 =>
    sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * pp2 + dVz) +
        -(1 / 5) * pp2 + dVp2)
  have hcont : Continuous F :=
    (sigmoid_continuous 300 9 (33 / 10)).comp
      ((((continuous_const.add (continuous_const.mul
        ((sigmoid_continuous 500 10 (33 / 10)).comp
          ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)))).add
        (continuous_const.mul continuous_id)).add continuous_const))
  have hanti : Antitone F := by
    intro x y hxy
    have hz : sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * y + dVz) ≤
        sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * x + dVz) :=
      (sigmoid_strictMono (theta := 10) (by norm_num) (by norm_num)).monotone (by nlinarith)
    exact (sigmoid_strictMono (theta := 9) (by norm_num) (by norm_num)).monotone (by nlinarith)
  obtain ⟨pp2, hpp2, _⟩ := exists_unique_fixed_point_of_antitone (by norm_num : (0 : ℝ) < 300)
    hcont hanti (fun x => sigmoid_pos_lt (by norm_num) _)
  have hlo_lt : lo < pp2 := by
    by_contra hle; push Not at hle
    have := hanti hle; linarith
  have hhi_lt : pp2 < hi := by
    by_contra hge; push Not at hge
    have := hanti hge; linarith
  exact ⟨sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * pp2 + dVz), pp2,
    ⟨rfl, hpp2⟩, hlo_lt, hhi_lt⟩

private lemma table1_main_eq_box :
    ∃ pzMain pp2Main : ℝ,
      IsGPeSTNEq 500 300 10 9 (33 / 10) (12 / 5) (-(1 / 5)) (-(1 / 5)) (53 / 5) (-(6 / 25))
        (-2) 2 pzMain pp2Main ∧
      0 < pzMain ∧ pzMain ≤ 67 / 10 ∧ 64 < pp2Main ∧ pp2Main < 129 / 2 := by
  obtain ⟨hexp_m_lo_z, hexp_m_lo_p, hexp_m_hi_z, hexp_m_hi_p⟩ := table1_exp_main_brackets
  have hSz_m64_lo : (665 / 100 : ℝ) ≤ sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 64 + -2) := by
    unfold sigmoid
    have harg : -((53 / 5 + -(1 / 5) * 64 + -2 : ℝ) - 10) / (33 / 10) = 142 / 33 := by norm_num
    rw [harg, le_div_iff₀ (by linarith [hexp_m_lo_z.1])]
    linarith [hexp_m_lo_z.2]
  have hSz_m64_hi : sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 64 + -2) ≤ 67 / 10 := by
    unfold sigmoid
    have harg : -((53 / 5 + -(1 / 5) * 64 + -2 : ℝ) - 10) / (33 / 10) = 142 / 33 := by norm_num
    rw [harg, div_le_iff₀ (by linarith [hexp_m_lo_z.1])]
    linarith [hexp_m_lo_z.1]
  have hF_m64 : (64 : ℝ) < sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 64 + -2) +
        -(1 / 5) * 64 + 2) := by
    have hV_ge : (492 / 100 : ℝ) ≤ -(6 / 25) + (12 / 5) *
        sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 64 + -2) + -(1 / 5) * 64 + 2 := by
      linarith [hSz_m64_lo]
    have hS_ge := (sigmoid_strictMono (theta := 9) (by norm_num : (0 : ℝ) < 300)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone hV_ge
    have hS_gt : (64 : ℝ) < sigmoid 300 9 (33 / 10) (492 / 100) := by
      unfold sigmoid
      have harg : -((492 / 100 : ℝ) - 9) / (33 / 10) = 68 / 55 := by norm_num
      rw [harg, lt_div_iff₀ (by linarith [hexp_m_lo_p.1])]
      linarith [hexp_m_lo_p.2]
    linarith
  have hSz_m645_hi : sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (129 / 2) + -2) ≤ 65 / 10 := by
    unfold sigmoid
    have harg : -((53 / 5 + -(1 / 5) * (129 / 2) + -2 : ℝ) - 10) / (33 / 10) = 13 / 3 := by norm_num
    rw [harg, div_le_iff₀ (by linarith [hexp_m_hi_z.1])]
    linarith [hexp_m_hi_z.1]
  have hF_m645 : sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (129 / 2) + -2) +
        -(1 / 5) * (129 / 2) + 2) < 129 / 2 := by
    have hV_le : -(6 / 25) + (12 / 5) *
        sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (129 / 2) + -2) +
        -(1 / 5) * (129 / 2) + 2 ≤ 446 / 100 := by
      linarith [hSz_m645_hi]
    have hS_le := (sigmoid_strictMono (theta := 9) (by norm_num : (0 : ℝ) < 300)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone hV_le
    have hS_lt : sigmoid 300 9 (33 / 10) (446 / 100) < 129 / 2 := by
      unfold sigmoid
      have harg : -((446 / 100 : ℝ) - 9) / (33 / 10) = 227 / 165 := by norm_num
      rw [harg, div_lt_iff₀ (by linarith [hexp_m_hi_p.1])]
      linarith [hexp_m_hi_p.1]
    linarith
  obtain ⟨pzMain, pp2Main, hEqMain, hpp_lo, hpp_hi⟩ :=
    table1_gpestn_bracket (-2) 2 64 (129 / 2) hF_m64 hF_m645
  have hpz_pos : 0 < pzMain := by
    rw [hEqMain.1]; exact (sigmoid_pos_lt (theta := 10) (sigp := 33 / 10) (by norm_num) _).1
  have hpz_le : pzMain ≤ 67 / 10 := by
    rw [hEqMain.1]
    have hle := (sigmoid_strictMono (theta := 10) (by norm_num : (0 : ℝ) < 500)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone
      (show 53 / 5 + -(1 / 5) * pp2Main + -2 ≤ 53 / 5 + -(1 / 5) * 64 + -2 by linarith)
    linarith [hSz_m64_hi]
  exact ⟨pzMain, pp2Main, hEqMain, hpz_pos, hpz_le, hpp_lo, hpp_hi⟩

private lemma table1_fig5b_eq_box :
    ∃ pzFig5b pp2Fig5b : ℝ,
      IsGPeSTNEq 500 300 10 9 (33 / 10) (12 / 5) (-(1 / 5)) (-(1 / 5)) (53 / 5) (-(6 / 25))
        2 (-2) pzFig5b pp2Fig5b ∧
      95 / 10 ≤ pzFig5b ∧ pzFig5b < 10 ∧ 155 / 2 < pp2Fig5b ∧ pp2Fig5b < 78 := by
  obtain ⟨hexp_f_lo_z, hexp_f_lo_p, hexp_f_hi_z, hexp_f_hi_p⟩ := table1_exp_fig5b_brackets
  have hSz_f775_lo : (98 / 10 : ℝ) ≤ sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (155 / 2) + 2) := by
    unfold sigmoid
    have harg : -((53 / 5 + -(1 / 5) * (155 / 2) + 2 : ℝ) - 10) / (33 / 10) = 43 / 11 := by norm_num
    rw [harg, le_div_iff₀ (by linarith [hexp_f_lo_z.1])]
    linarith [hexp_f_lo_z.2]
  have hF_f775 : (155 / 2 : ℝ) < sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (155 / 2) + 2) +
        -(1 / 5) * (155 / 2) + -2) := by
    have hV_ge : (578 / 100 : ℝ) ≤ -(6 / 25) + (12 / 5) *
        sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (155 / 2) + 2) +
        -(1 / 5) * (155 / 2) + -2 := by
      linarith [hSz_f775_lo]
    have hS_ge := (sigmoid_strictMono (theta := 9) (by norm_num : (0 : ℝ) < 300)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone hV_ge
    have hS_gt : (155 / 2 : ℝ) < sigmoid 300 9 (33 / 10) (578 / 100) := by
      unfold sigmoid
      have harg : -((578 / 100 : ℝ) - 9) / (33 / 10) = 161 / 165 := by norm_num
      rw [harg, lt_div_iff₀ (by linarith [hexp_f_lo_p.1])]
      linarith [hexp_f_lo_p.2]
    linarith
  have hSz_f78_lo : (95 / 10 : ℝ) ≤ sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 78 + 2) := by
    unfold sigmoid
    have harg : -((53 / 5 + -(1 / 5) * 78 + 2 : ℝ) - 10) / (33 / 10) = 130 / 33 := by norm_num
    rw [harg, le_div_iff₀ (by linarith [hexp_f_hi_z.1])]
    linarith [hexp_f_hi_z.2]
  have hSz_f78_hi : sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 78 + 2) ≤ 96 / 10 := by
    unfold sigmoid
    have harg : -((53 / 5 + -(1 / 5) * 78 + 2 : ℝ) - 10) / (33 / 10) = 130 / 33 := by norm_num
    rw [harg, div_le_iff₀ (by linarith [hexp_f_hi_z.1])]
    linarith [hexp_f_hi_z.1]
  have hF_f78 : sigmoid 300 9 (33 / 10)
      (-(6 / 25) + (12 / 5) * sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 78 + 2) +
        -(1 / 5) * 78 + -2) < 78 := by
    have hV_le : -(6 / 25) + (12 / 5) *
        sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * 78 + 2) + -(1 / 5) * 78 + -2 ≤ 52 / 10 := by
      linarith [hSz_f78_hi]
    have hS_le := (sigmoid_strictMono (theta := 9) (by norm_num : (0 : ℝ) < 300)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone hV_le
    have hS_lt : sigmoid 300 9 (33 / 10) (52 / 10) < 78 := by
      unfold sigmoid
      have harg : -((52 / 10 : ℝ) - 9) / (33 / 10) = 38 / 33 := by norm_num
      rw [harg, div_lt_iff₀ (by linarith [hexp_f_hi_p.1])]
      linarith [hexp_f_hi_p.1]
    linarith
  obtain ⟨pzFig5b, pp2Fig5b, hEqFig5b, hpp_lo, hpp_hi⟩ :=
    table1_gpestn_bracket 2 (-2) (155 / 2) 78 hF_f775 hF_f78
  have hpz_ge : (95 / 10 : ℝ) ≤ pzFig5b := by
    rw [hEqFig5b.1]
    have hge := (sigmoid_strictMono (theta := 10) (by norm_num : (0 : ℝ) < 500)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone
      (show 53 / 5 + -(1 / 5) * 78 + 2 ≤ 53 / 5 + -(1 / 5) * pp2Fig5b + 2 by linarith)
    linarith [hSz_f78_lo]
  have hpz_lt10 : pzFig5b < 10 := by
    rw [hEqFig5b.1]
    have hle := (sigmoid_strictMono (theta := 10) (by norm_num : (0 : ℝ) < 500)
      (by norm_num : (0 : ℝ) < 33 / 10)).monotone
      (show 53 / 5 + -(1 / 5) * pp2Fig5b + 2 ≤ 53 / 5 + -(1 / 5) * (155 / 2) + 2 by linarith)
    have hS_lt : sigmoid 500 10 (33 / 10) (53 / 5 + -(1 / 5) * (155 / 2) + 2) < 10 := by
      unfold sigmoid
      have harg : -((53 / 5 + -(1 / 5) * (155 / 2) + 2 : ℝ) - 10) / (33 / 10) = 43 / 11 := by norm_num
      rw [harg, div_lt_iff₀ (by linarith [hexp_f_lo_z.1])]
      linarith [hexp_f_lo_z.1]
    linarith
  exact ⟨pzFig5b, pp2Fig5b, hEqFig5b, hpz_ge, hpz_lt10, hpp_lo, hpp_hi⟩

/-! ## Proof of Statement 5: DBS Comparative Statics & Fig. 5(b) Polarity Sign-Reversal Erratum -/

theorem solution_dbs_suppression_comparative_statics_and_fig5b_erratum :
    StatementDBSSuppressionComparativeStaticsAndFig5bErratum := by
  -- Reusable global STN monotonicity under DBS (-dV, +dV)
  have h_global_mono :
      ∀ Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dV1 dV2 pz1 pp21 pz2 pp22 : ℝ,
        0 < Qz → 0 < Qp2 → 0 < sigp → 0 < nu_p2z → nu_zp2 < 0 → nu_p2p2 ≤ 0 →
        IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-dV1) dV1 pz1 pp21 →
        IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-dV2) dV2 pz2 pp22 →
        dV1 < dV2 → pz2 < pz1 := by
    intro Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dV1 dV2 pz1 pp21 pz2 pp22
      hQz hQp2 hsig hp2z hzp2 hp2p2 ⟨hz1, hp1⟩ ⟨hz2, hp2⟩ hdV
    by_contra hge
    push Not at hge
    have hpp_lt : pp21 < pp22 := by
      by_contra hpp_ge
      push Not at hpp_ge
      have harg : Ip2 + nu_p2z * pz1 + nu_p2p2 * pp21 + dV1 <
          Ip2 + nu_p2z * pz2 + nu_p2p2 * pp22 + dV2 := by nlinarith
      have hsig_lt := sigmoid_strictMono (theta := thp2) hQp2 hsig harg
      linarith
    have harg_z : Iz + nu_zp2 * pp22 + -dV2 < Iz + nu_zp2 * pp21 + -dV1 := by nlinarith
    have hsig_z := sigmoid_strictMono (theta := thz) hQz hsig harg_z
    linarith
  refine ⟨h_global_mono, ?_, ?_, ?_⟩
  · -- Part 2: Exact infinitesimal comparative statics of coupled GPe-STN equilibrium
    intro Qz Qp2 sigp nu_p2z nu_zp2 nu_p2p2 pz pp2 hQz hQp2 hsig hp2z hzp2 hp2p2
      hpz0 hpzQ hpp0 hppQ
    dsimp only
    set rz := sigmoidGain Qz sigp pz
    set rp2 := sigmoidGain Qp2 sigp pp2
    have hrz_pos : 0 < rz := by
      unfold rz sigmoidGain
      exact mul_pos (div_pos hpz0 hsig) (by rw [sub_pos, div_lt_one hQz]; exact hpzQ)
    have hrp2_pos : 0 < rp2 := by
      unfold rp2 sigmoidGain
      exact mul_pos (div_pos hpp0 hsig) (by rw [sub_pos, div_lt_one hQp2]; exact hppQ)
    set B := -(rp2 * nu_p2p2)
    set K := -(rp2 * nu_p2z * rz * nu_zp2)
    have hB_nn : 0 ≤ B := by simp only [B]; nlinarith
    have hK_pos : 0 < K := by
      simp only [K]
      have h1 : 0 < rp2 * nu_p2z * rz := mul_pos (mul_pos hrp2_pos hp2z) hrz_pos
      nlinarith
    set det := 1 + B + K
    have hdet_gt1 : 1 < det := by simp only [det]; linarith
    have hdet_pos : 0 < det := by linarith
    have hdet_ne : det ≠ 0 := ne_of_gt hdet_pos
    refine ⟨hdet_gt1, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hdet_ne]
      simp only [det, B, K]
      ring
    · field_simp [hdet_ne]
      simp only [det, B, K]
      ring
    · have hnum : 0 < rz * (1 + B - nu_zp2 * rp2) := mul_pos hrz_pos (by nlinarith)
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hdet_pos
    · constructor
      · intro hlt
        have hnum_neg : rp2 * (1 - nu_p2z * rz) < 0 := by
          rw [div_lt_iff₀ hdet_pos, zero_mul] at hlt
          exact hlt
        nlinarith
      · intro hgt
        exact div_neg_of_neg_of_pos (by nlinarith) hdet_pos
    · intro hpz_half hpp_half hprod
      have hdPz_neg : -(rz * (1 + B - nu_zp2 * rp2)) / det < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hrz_pos (by nlinarith))) hdet_pos
      have hdPp2_neg : rp2 * (1 - nu_p2z * rz) / det < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) hdet_pos
      have hcz : 0 < (1 - 2 * pz / Qz) / sigp :=
        div_pos (by rw [sub_pos, div_lt_one hQz]; linarith) hsig
      have hcp2 : 0 < (1 - 2 * pp2 / Qp2) / sigp :=
        div_pos (by rw [sub_pos, div_lt_one hQp2]; linarith) hsig
      have hdRz_neg : ((1 - 2 * pz / Qz) / sigp) * (-(rz * (1 + B - nu_zp2 * rp2)) / det) < 0 :=
        mul_neg_of_pos_of_neg hcz hdPz_neg
      have hdRp2_neg : ((1 - 2 * pp2 / Qp2) / sigp) * (rp2 * (1 - nu_p2z * rz) / det) < 0 :=
        mul_neg_of_pos_of_neg hcp2 hdPp2_neg
      have hprod_pos : 0 < -(nu_p2z * nu_zp2) := by nlinarith
      have hsum_neg : ((1 - 2 * pp2 / Qp2) / sigp) * (rp2 * (1 - nu_p2z * rz) / det) * rz +
          rp2 * (((1 - 2 * pz / Qz) / sigp) * (-(rz * (1 + B - nu_zp2 * rp2)) / det)) < 0 := by
        nlinarith
      nlinarith
  · -- Part 3: Global antisymmetry Main-text < Baseline < Fig. 5(b) reversed
    intro Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dV
      pz0 pp20 pzMain pp2Main pzFig5b pp2Fig5b hQz hQp2 hsig hp2z hzp2 hp2p2 hdV h0 hMain hFig
    have h1 : pzMain < pz0 := by
      have h0' : IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-(0 : ℝ)) 0
          pz0 pp20 := by simpa using h0
      exact h_global_mono Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 0 dV
        pz0 pp20 pzMain pp2Main hQz hQp2 hsig hp2z hzp2 hp2p2 h0' hMain hdV
    have h2 : pz0 < pzFig5b := by
      have hFig' : IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-(-dV)) (-dV)
          pzFig5b pp2Fig5b := by simpa using hFig
      have h0' : IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-(0 : ℝ)) 0
          pz0 pp20 := by simpa using h0
      exact h_global_mono Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-dV) 0
        pzFig5b pp2Fig5b pz0 pp20 hQz hQp2 hsig hp2z hzp2 hp2p2 hFig' h0' (by linarith)
    exact ⟨h1, h2⟩
  · -- Part 4: Machine-verified nonlinear Table 1 GPe-STN witness refuting Fig. 5(b) polarity
    have h_hopf := solution_gpe_stn_hopf_bifurcation_and_beta_frequency.2.2.1
    obtain ⟨pzMain, pp2Main, hEqMain, hpzMain_pos, hpzMain_le, hppMain_lo, hppMain_hi⟩ :=
      table1_main_eq_box
    obtain ⟨pzFig5b, pp2Fig5b, hEqFig5b, hpzFig_ge, hpzFig_lt10, hppFig_lo, hppFig_hi⟩ :=
      table1_fig5b_eq_box
    -- Compare K vs K_crit for main-text polarity vs Fig. 5(b) reversed polarity
    let rzM := sigmoidGain 500 (33 / 10) pzMain
    let rp2M := sigmoidGain 300 (33 / 10) pp2Main
    let BM := (1 / 5 : ℝ) * rp2M
    let KM := (12 / 25 : ℝ) * rp2M * rzM
    have hrzM_pos : 0 < rzM := by
      unfold rzM sigmoidGain
      exact mul_pos (by linarith only [hpzMain_pos]) (by linarith only [hpzMain_le])
    have hrzM_le : rzM ≤ 204 / 100 := by
      unfold rzM sigmoidGain
      have h1 : pzMain / (33 / 10) ≤ 67 / 33 := by linarith only [hpzMain_le]
      have h2 : 1 - pzMain / 500 ≤ 1 := by linarith only [hpzMain_pos]
      have h3 : 0 ≤ 1 - pzMain / 500 := by linarith only [hpzMain_le]
      have hmul := mul_le_mul h1 h2 h3 (by norm_num)
      linarith only [hmul]
    have hrp2M_lo : (152 / 10 : ℝ) ≤ rp2M := by
      unfold rp2M sigmoidGain
      have h1 : (64 : ℝ) / (33 / 10) ≤ pp2Main / (33 / 10) := by linarith only [hppMain_lo]
      have h2 : 1 - (129 / 2 : ℝ) / 300 ≤ 1 - pp2Main / 300 := by linarith only [hppMain_hi]
      have hmul := mul_le_mul h1 h2 (by norm_num) (by linarith only [hppMain_lo])
      linarith only [hmul]
    have hrp2M_hi : rp2M ≤ 154 / 10 := by
      unfold rp2M sigmoidGain
      have h1 : pp2Main / (33 / 10) ≤ (129 / 2 : ℝ) / (33 / 10) := by linarith only [hppMain_hi]
      have h2 : 1 - pp2Main / 300 ≤ 1 - (64 : ℝ) / 300 := by linarith only [hppMain_lo]
      have hmul := mul_le_mul h1 h2 (by linarith only [hppMain_hi]) (by norm_num)
      linarith only [hmul]
    have hBM_nn : 0 ≤ BM := by simp only [BM]; linarith only [hrp2M_lo]
    have hKM_pos : 0 < KM := by
      simp only [KM]; exact mul_pos (mul_pos (by norm_num) (by linarith only [hrp2M_lo])) hrzM_pos
    have hKM_lt : KM < gpeSTNHopfThreshold 50 200 BM := by
      have hKM_hi : KM ≤ (12 / 25 : ℝ) * (154 / 10) * (204 / 100) := by
        simp only [KM]
        have h1 : (12 / 25 : ℝ) * rp2M ≤ (12 / 25) * (154 / 10) := by linarith only [hrp2M_hi]
        exact mul_le_mul h1 hrzM_le (le_of_lt hrzM_pos) (by norm_num)
      have hBM_lo : (304 / 100 : ℝ) ≤ BM := by simp only [BM]; linarith only [hrp2M_lo]
      have hKc_lo : (18 : ℝ) < gpeSTNHopfThreshold 50 200 BM := by
        unfold gpeSTNHopfThreshold
        have hsq : (304 / 100 : ℝ) ^ 2 ≤ BM ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hBM_lo 2
        linarith only [hBM_lo, hsq]
      linarith only [hKM_hi, hKc_lo]
    let rzF := sigmoidGain 500 (33 / 10) pzFig5b
    let rp2F := sigmoidGain 300 (33 / 10) pp2Fig5b
    let BF := (1 / 5 : ℝ) * rp2F
    let KF := (12 / 25 : ℝ) * rp2F * rzF
    have hrzF_lo : (282 / 100 : ℝ) ≤ rzF := by
      unfold rzF sigmoidGain
      have h1 : (95 / 10 : ℝ) / (33 / 10) ≤ pzFig5b / (33 / 10) := by linarith only [hpzFig_ge]
      have h2 : 1 - (10 : ℝ) / 500 ≤ 1 - pzFig5b / 500 := by linarith only [hpzFig_lt10]
      have hmul := mul_le_mul h1 h2 (by norm_num) (by linarith only [hpzFig_ge])
      linarith only [hmul]
    have hrp2F_lo : (173 / 10 : ℝ) ≤ rp2F := by
      unfold rp2F sigmoidGain
      have h1 : (155 / 2 : ℝ) / (33 / 10) ≤ pp2Fig5b / (33 / 10) := by linarith only [hppFig_lo]
      have h2 : 1 - (78 : ℝ) / 300 ≤ 1 - pp2Fig5b / 300 := by linarith only [hppFig_hi]
      have hmul := mul_le_mul h1 h2 (by norm_num) (by linarith only [hppFig_lo])
      linarith only [hmul]
    have hrp2F_hi : rp2F ≤ 176 / 10 := by
      unfold rp2F sigmoidGain
      have h1 : pp2Fig5b / (33 / 10) ≤ (78 : ℝ) / (33 / 10) := by linarith only [hppFig_hi]
      have h2 : 1 - pp2Fig5b / 300 ≤ 1 - (155 / 2 : ℝ) / 300 := by linarith only [hppFig_lo]
      have hmul := mul_le_mul h1 h2 (by linarith only [hppFig_hi]) (by norm_num)
      linarith only [hmul]
    have hBF_nn : 0 ≤ BF := by simp only [BF]; linarith only [hrp2F_lo]
    have hKF_pos : 0 < KF := by
      simp only [KF]
      exact mul_pos (mul_pos (by norm_num) (by linarith only [hrp2F_lo])) (by linarith only [hrzF_lo])
    have hKF_gt : gpeSTNHopfThreshold 50 200 BF < KF := by
      have hKF_lo : (12 / 25 : ℝ) * (173 / 10) * (282 / 100) ≤ KF := by
        simp only [KF]
        have h1 : (12 / 25 : ℝ) * (173 / 10) ≤ (12 / 25) * rp2F := by linarith only [hrp2F_lo]
        exact mul_le_mul h1 hrzF_lo (by norm_num) (by linarith only [hrp2F_lo])
      have hBF_hi : BF ≤ 352 / 100 := by simp only [BF]; linarith only [hrp2F_hi]
      have hKc_hi : gpeSTNHopfThreshold 50 200 BF < 21 := by
        unfold gpeSTNHopfThreshold
        have hsq : BF ^ 2 ≤ (352 / 100 : ℝ) ^ 2 :=
          pow_le_pow_left₀ hBF_nn hBF_hi 2
        linarith only [hBF_hi, hsq]
      linarith only [hKF_lo, hKc_hi]
    refine ⟨pzMain, pp2Main, pzFig5b, pp2Fig5b, hEqMain, hEqFig5b,
      by linarith only [hpzMain_le, hpzFig_ge], by linarith only [hppMain_hi, hppFig_lo],
      ⟨hKM_lt, (h_hopf 50 200 BM KM (by norm_num) (by norm_num) hBM_nn hKM_pos).1.mpr hKM_lt⟩,
      ⟨hKF_gt, (h_hopf 50 200 BF KF (by norm_num) (by norm_num) hBF_nn hKF_pos).2.mpr hKF_gt⟩⟩

end BioProblems.ParkinsonSTNDBSQuantitativeTheory
