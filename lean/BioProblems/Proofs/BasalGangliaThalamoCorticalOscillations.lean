import BioProblems.Statements.BasalGangliaThalamoCorticalOscillations

/-!
# Proofs for Dynamical Model for Basal Ganglia-Thalamo-Cortical Oscillatory Activity and Parkinson's Disease

Complete machine-checked Lean 4 proofs for Eva M. Navarro-López, Utku Çelikok, and
Neslihan S. Şengör (2021), *Cognitive Neurodynamics* 15(4):693–720
(DOI:10.1007/s11571-020-09653-y, PMC8286922, PMID:34367369) and its Electronic
Supplementary Material (`11571_2020_9653_MOESM1_ESM.pdf`).
-/

namespace BioProblems.BasalGangliaThalamoCorticalOscillations

/-! ## Elementary exponential, integral, and cubic Routh-Hurwitz helpers -/

private lemma hasDerivAt_exp_affine (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (a * t + b)) (a * Real.exp (a * x + b)) x :=
  (((hasDerivAt_id' x).const_mul a).add_const b).exp.congr_deriv (by ring)

private lemma tendsto_exp_neg_shift_atTop {eta shift : ℝ} (heta : 0 < eta) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-eta * (t - shift))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ => -eta * (t - shift)) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun t : ℝ => t - shift) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-shift) Filter.tendsto_id
    exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr heta) h1
  exact Real.tendsto_exp_atBot.comp hlin

private lemma integral_exp_neg_shift_Ioi {eta t2 : ℝ} (heta : 0 < eta) :
    ∫ t in Set.Ioi t2, Real.exp (-eta * (t - t2)) = 1 / eta := by
  have heta_ne : eta ≠ 0 := ne_of_gt heta
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t => -(1 / eta) * Real.exp (-eta * (t - t2)))
    (g' := fun t => Real.exp (-eta * (t - t2))) (a := t2) (l := 0)
    (fun t _ => by
      have hd := ((((hasDerivAt_id' t).sub_const t2).const_mul (-eta)).exp).const_mul (-(1 / eta))
      exact hd.congr_deriv (by field_simp [heta_ne]))
    (fun t _ => le_of_lt (Real.exp_pos _))
    (by simpa using (tendsto_exp_neg_shift_atTop (shift := t2) heta).const_mul (-(1 / eta)))
  rw [h]; simp

private lemma integral_exp_neg_unshifted_Ioi {eta t2 : ℝ} (heta : 0 < eta) :
    ∫ t in Set.Ioi t2, Real.exp (-eta * t) = Real.exp (-eta * t2) / eta := by
  have heta_ne : eta ≠ 0 := ne_of_gt heta
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t => -(1 / eta) * Real.exp (-eta * t))
    (g' := fun t => Real.exp (-eta * t)) (a := t2) (l := 0)
    (fun t _ => by
      have hd := (((hasDerivAt_id' t).const_mul (-eta)).exp).const_mul (-(1 / eta))
      exact hd.congr_deriv (by field_simp [heta_ne]))
    (fun t _ => le_of_lt (Real.exp_pos _))
    (by
      have ht := tendsto_exp_neg_shift_atTop (shift := 0) heta
      have hfn : (fun t : ℝ => Real.exp (-eta * (t - 0))) =
          (fun t : ℝ => Real.exp (-eta * t)) := by
        funext t; congr 1; ring
      rw [hfn] at ht
      simpa using ht.const_mul (-(1 / eta)))
  rw [h]; ring

/-! ## Theorem 1: Dopamine switching law, Eq. (13) erratum, and D1 reset decay -/

theorem solution_dopamine_switching_and_d1_reset_decay :
    StatementDopamineSwitchingAndD1ResetDecay := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Corrected shifted dopamine switching law
    intro phiTonic phiPhasic eta t1 t2 hT hP hSum heta ht1 ht12
    have heta_ne : eta ≠ 0 := ne_of_gt heta
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Range bounds on [0, infty)
      intro t _
      unfold phiCorrected
      split_ifs with h1 h2
      · exact ⟨le_refl _, by linarith, hT, by linarith⟩
      · exact ⟨by linarith, le_refl _, by linarith, hSum⟩
      · have hgt : t2 < t := not_le.mp h2
        have hexp_pos : 0 < Real.exp (-eta * (t - t2)) := Real.exp_pos _
        have hexp_le : Real.exp (-eta * (t - t2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hmul_nonneg : 0 ≤ phiPhasic * Real.exp (-eta * (t - t2)) :=
          mul_nonneg hP (le_of_lt hexp_pos)
        have hmul_le : phiPhasic * Real.exp (-eta * (t - t2)) ≤ phiPhasic := by
          nlinarith
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · -- Right-continuity at t = t2
      have hcont : Filter.Tendsto (fun t : ℝ => phiTonic + phiPhasic * Real.exp (-eta * (t - t2)))
          (nhdsWithin t2 (Set.Ioi t2)) (nhds (phiTonic + phiPhasic)) := by
        have hc : Continuous (fun t : ℝ => phiTonic + phiPhasic * Real.exp (-eta * (t - t2))) :=
          continuous_const.add (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        have hlim := (hc.continuousAt (x := t2)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi t2))
        simpa [sub_self, mul_zero, Real.exp_zero, mul_one] using hlim
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_gt : t2 < t := ht
      unfold phiCorrected
      rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 ht_gt))), if_neg (not_le.mpr ht_gt)]
    · -- Value at t = t2
      unfold phiCorrected
      rw [if_neg (not_lt.mpr (le_of_lt ht12)), if_pos (le_refl t2)]
    · -- Post-stimulus decay ODE on (t2, infty)
      intro t ht
      have hd_smooth : HasDerivAt (fun s : ℝ => phiTonic + phiPhasic * Real.exp (-eta * (s - t2)))
          (-eta * (phiPhasic * Real.exp (-eta * (t - t2)))) t := by
        have hfn : (fun s : ℝ => Real.exp (-eta * (s - t2))) =
            (fun s : ℝ => Real.exp ((-eta) * s + eta * t2)) := by
          funext s; congr 1; ring
        have he := hasDerivAt_exp_affine (-eta) (eta * t2) t
        rw [← hfn, show (-eta) * t + eta * t2 = -eta * (t - t2) by ring] at he
        exact ((he.const_mul phiPhasic).const_add phiTonic).congr_deriv (by ring)
      have hev : (fun s => phiCorrected phiTonic phiPhasic eta t1 t2 s) =ᶠ[nhds t]
          (fun s => phiTonic + phiPhasic * Real.exp (-eta * (s - t2))) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        have hs_gt : t2 < s := hs
        unfold phiCorrected
        rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 hs_gt))), if_neg (not_le.mpr hs_gt)]
      have hd := hd_smooth.congr_of_eventuallyEq hev
      refine hd.congr_deriv ?_
      unfold phiCorrected
      rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 ht))), if_neg (not_le.mpr ht)]
      ring
    · -- Exact half-life at t2 + log(2)/eta
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hgt : t2 < t2 + Real.log 2 / eta := by linarith [div_pos hlog2_pos heta]
      unfold phiCorrected
      rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 hgt))), if_neg (not_le.mpr hgt)]
      have harg : -eta * (t2 + Real.log 2 / eta - t2) = -Real.log 2 := by
        field_simp [heta_ne]; ring
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    · -- Exact improper exposure integral on (t2, infty)
      have hcongr : Set.EqOn
          (fun t => phiCorrected phiTonic phiPhasic eta t1 t2 t - phiTonic)
          (fun t => phiPhasic * Real.exp (-eta * (t - t2))) (Set.Ioi t2) := by
        intro t ht
        have ht_gt : t2 < t := ht
        dsimp only
        unfold phiCorrected
        rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 ht_gt))), if_neg (not_le.mpr ht_gt)]
        ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_const_mul, integral_exp_neg_shift_Ioi heta]
      ring
  · -- Part 2: Verbatim ESM Eq. (13) unshifted-decay discontinuity & exposure loss erratum
    intro phiTonic phiPhasic eta t1 t2 hP heta ht1 ht12
    have ht2_pos : 0 < t2 := lt_of_le_of_lt ht1 ht12
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcont : Filter.Tendsto (fun t : ℝ => phiTonic + phiPhasic * Real.exp (-eta * t))
          (nhdsWithin t2 (Set.Ioi t2)) (nhds (phiTonic + phiPhasic * Real.exp (-eta * t2))) := by
        have hc : Continuous (fun t : ℝ => phiTonic + phiPhasic * Real.exp (-eta * t)) :=
          continuous_const.add (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_gt : t2 < t := ht
      unfold phiPrintedEq13
      rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 ht_gt))), if_neg (not_le.mpr ht_gt)]
    · unfold phiPrintedEq13
      rw [if_neg (not_lt.mpr (le_of_lt ht12)), if_pos (le_refl t2)]
      ring
    · have hexp_lt : Real.exp (-eta * t2) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      exact mul_pos hP (by linarith)
    · have hcongr : Set.EqOn
          (fun t => phiPrintedEq13 phiTonic phiPhasic eta t1 t2 t - phiTonic)
          (fun t => phiPhasic * Real.exp (-eta * t)) (Set.Ioi t2) := by
        intro t ht
        have ht_gt : t2 < t := ht
        dsimp only
        unfold phiPrintedEq13
        rw [if_neg (not_lt.mpr (le_of_lt (lt_trans ht12 ht_gt))), if_neg (not_le.mpr ht_gt)]
        ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_const_mul, integral_exp_neg_unshifted_Ioi heta]
      ring
  · -- Part 3: Quantitative witness at eta = 0.7, t2 = 4 (Main Sec. 3.2, Table 2)
    have hexp_ge : (720653 / 46875 : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (7 / 10 : ℝ) * 4) 6
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hexp_pos : 0 < Real.exp ((7 / 10 : ℝ) * 4) := Real.exp_pos _
    have hlt : Real.exp (-(7 / 10 : ℝ) * 4) < 7 / 100 := by
      have hneg : -(7 / 10 : ℝ) * 4 = -((7 / 10 : ℝ) * 4) := by ring
      rw [hneg, Real.exp_neg]
      have hinv : (Real.exp ((7 / 10 : ℝ) * 4))⁻¹ ≤ (720653 / 46875 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp_ge
      linarith [show (720653 / 46875 : ℝ)⁻¹ < 7 / 100 by norm_num]
    exact ⟨hlt, by linarith, by linarith⟩
  · -- Part 4: ESM Eq. (14) recursive d(i) geometric extinction & finite lifetime sum
    intro d0 L phi hd0 hL0 hL1 hphi0 hphi1
    have hLp_pos : 0 < L * phi := mul_pos hL0 hphi0
    have hLp_lt1 : L * phi < 1 := by nlinarith
    have hr_pos : 0 < 1 - L * phi := by linarith
    have hr_lt1 : 1 - L * phi < 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro n
      unfold d1ResetAfterSpikes
      have hpow_pos : 0 < (1 - L * phi) ^ n := pow_pos hr_pos n
      refine ⟨mul_pos hd0 hpow_pos, ?_⟩
      rw [pow_succ]
      have hmul : (1 - L * phi) ^ n * (1 - L * phi) < (1 - L * phi) ^ n :=
        mul_lt_of_lt_one_right hpow_pos hr_lt1
      exact mul_lt_mul_of_pos_left hmul hd0
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt1).const_mul d0
      rw [mul_zero] at ht
      exact ht
    · intro N
      have hsum_eq : ∑ k ∈ Finset.range N, d1ResetAfterSpikes d0 L phi k =
          d0 * (1 - (1 - L * phi) ^ N) / (L * phi) := by
        unfold d1ResetAfterSpikes
        rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hr_lt1)]
        have hden : 1 - L * phi - 1 = -(L * phi) := by ring
        rw [hden]
        field_simp [ne_of_gt hLp_pos]
        ring
      refine ⟨hsum_eq, ?_⟩
      rw [hsum_eq]
      have hpow_pos : 0 < (1 - L * phi) ^ N := pow_pos hr_pos N
      have hnum : d0 * (1 - (1 - L * phi) ^ N) < d0 := by nlinarith
      exact div_lt_div_of_pos_right hnum hLp_pos
  · -- Part 5: Concrete Table 2 witness (d0 = 700, L = 0.831)
    unfold d1ResetAfterSpikes
    norm_num

/-! ## Theorem 2: Unified 2D dopamine-modulated Izhikevich normal form & striatal MSN audit -/

theorem solution_striatal_msn_dopamine_bifurcation_and_sign_audit :
    StatementStriatalMSNDopamineBifurcationAndSignAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal 2D completed-square, bifurcation trichotomy, and Hopf exclusion
    intro C k vr vt a b sDA gDA EDA phi hC hk ha
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hC_ne : C ≠ 0 := ne_of_gt hC
    dsimp only
    set vSN := izhSaddleNodeV k vr vt b sDA gDA phi
    set Irheo := izhRheobase k vr vt b sDA gDA EDA phi
    have hcomp : ∀ v : ℝ, izhSteadyCurrent k vr vt b sDA gDA EDA phi v =
        Irheo - k * (v - vSN) ^ 2 := by
      intro v
      simp only [Irheo, vSN, izhRheobase, izhSaddleNodeV, izhSteadyCurrent]
      field_simp [hk_ne]
      ring
    have heq_iff : ∀ I v u : ℝ,
        (izhVField k vr vt sDA gDA EDA phi I v u = 0 ∧ izhUField a b vr v u = 0) ↔
          (u = b * (v - vr) ∧ izhSteadyCurrent k vr vt b sDA gDA EDA phi v = I) := by
      intro I v u
      unfold izhVField izhUField izhSteadyCurrent
      constructor
      · rintro ⟨hv, hu⟩
        have hu' : b * (v - vr) - u = 0 := (mul_eq_zero.mp hu).resolve_left ha_ne
        have hueq : u = b * (v - vr) := by linarith
        refine ⟨hueq, ?_⟩
        rw [hueq] at hv
        linarith
      · rintro ⟨hueq, hI⟩
        refine ⟨?_, ?_⟩
        · rw [hueq]; linarith
        · rw [hueq]; ring
    have hdet_simp : ∀ v : ℝ, izhJacDet C k vr vt a b sDA gDA phi v =
        -(2 * a * k / C) * (v - vSN) := by
      intro v
      simp only [vSN, izhJacDet, izhSaddleNodeV]
      field_simp [hk_ne, hC_ne]
      ring
    have htr_simp : ∀ v : ℝ, izhJacTrace C k vr vt a sDA gDA phi v =
        (2 * k * (v - vSN) + (b - a * C)) / C := by
      intro v
      simp only [vSN, izhJacTrace, izhSaddleNodeV]
      field_simp [hk_ne, hC_ne]
      ring
    refine ⟨hcomp, ?_, ?_, ?_, ?_⟩
    · -- No equilibria for I > Irheo
      intro I hI v u h
      have hss := ((heq_iff I v u).mp h).2
      rw [hcomp v] at hss
      have hsq : 0 ≤ k * (v - vSN) ^ 2 := mul_nonneg (le_of_lt hk) (sq_nonneg _)
      linarith
    · -- Unique saddle-node equilibrium at I = Irheo
      intro v u
      rw [heq_iff Irheo v u, hcomp v]
      constructor
      · rintro ⟨hu, hsq⟩
        have hzero : k * (v - vSN) ^ 2 = 0 := by linarith
        have hv : v = vSN := by
          have := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hk_ne)
          linarith
        exact ⟨hv, by rw [hv] at hu; exact hu⟩
      · rintro ⟨hv, hu⟩
        rw [hv, hu]
        exact ⟨rfl, by ring⟩
    · -- det J(vSN) = 0
      rw [hdet_simp vSN, sub_self, mul_zero]
    · -- Two equilibria for I < Irheo with stability classification
      intro I hI
      have hgap : 0 < (Irheo - I) / k := div_pos (by linarith) hk
      have hsq_pos : 0 < Real.sqrt ((Irheo - I) / k) := Real.sqrt_pos.mpr hgap
      have hsq_sq : (Real.sqrt ((Irheo - I) / k)) ^ 2 = (Irheo - I) / k :=
        Real.sq_sqrt (le_of_lt hgap)
      set d := Real.sqrt ((Irheo - I) / k)
      have hI_minus : izhSteadyCurrent k vr vt b sDA gDA EDA phi (vSN - d) = I := by
        rw [hcomp (vSN - d), show vSN - d - vSN = -d by ring, neg_sq, hsq_sq]
        field_simp [hk_ne]; ring
      have hI_plus : izhSteadyCurrent k vr vt b sDA gDA EDA phi (vSN + d) = I := by
        rw [hcomp (vSN + d), show vSN + d - vSN = d by ring, hsq_sq]
        field_simp [hk_ne]; ring
      have heq_m := (heq_iff I (vSN - d) (b * (vSN - d - vr))).mpr ⟨rfl, hI_minus⟩
      have heq_p := (heq_iff I (vSN + d) (b * (vSN + d - vr))).mpr ⟨rfl, hI_plus⟩
      refine ⟨by linarith, by linarith, heq_m.1, heq_m.2, heq_p.1, heq_p.2, ?_, ?_, ?_⟩
      · rw [hdet_simp (vSN - d), show vSN - d - vSN = -d by ring]
        have : 0 < 2 * a * k / C := by positivity
        nlinarith
      · rw [hdet_simp (vSN + d), show vSN + d - vSN = d by ring]
        have : 0 < 2 * a * k / C := by positivity
        nlinarith
      · intro hbaC
        rw [htr_simp (vSN - d), show vSN - d - vSN = -d by ring]
        exact div_neg_of_neg_of_pos (by nlinarith) hC
  · -- Part 2: Exact convex quadratic dopamine-rheobase law & envelope derivative
    intro k vr vt b sDA gDA EDA hk hg hsDA2
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hg_ne : gDA ≠ 0 := ne_of_gt hg
    dsimp only
    set phiStar := izhOptimalPhi k vr vt b sDA gDA EDA
    have hquad_clean : ∀ phi : ℝ, izhRheobase k vr vt b sDA gDA EDA phi =
        izhRheobase k vr vt b sDA gDA EDA phiStar + (gDA ^ 2 / k) * (phi - phiStar) ^ 2 := by
      intro phi
      simp only [phiStar, izhRheobase, izhSteadyCurrent, izhSaddleNodeV, izhOptimalPhi]
      rcases sq_eq_one_iff.mp hsDA2 with rfl | rfl <;> (field_simp [hk_ne, hg_ne]; ring)
    refine ⟨hquad_clean, ?_⟩
    intro phi
    have hfn : izhRheobase k vr vt b sDA gDA EDA =
        (fun p : ℝ => izhRheobase k vr vt b sDA gDA EDA phiStar +
          (gDA ^ 2 / k) * (p - phiStar) ^ 2) := funext hquad_clean
    rw [hfn]
    have hd : HasDerivAt
        (fun p : ℝ => izhRheobase k vr vt b sDA gDA EDA phiStar +
          (gDA ^ 2 / k) * (p - phiStar) ^ 2)
        ((gDA ^ 2 / k) * (2 * (phi - phiStar))) phi := by
      have hp : HasDerivAt (fun p : ℝ => (p - phiStar) ^ 2) (2 * (phi - phiStar)) phi := by
        have hsq : (fun p : ℝ => (p - phiStar) ^ 2) =
            (fun p : ℝ => (p - phiStar) * (p - phiStar)) := by funext p; ring
        rw [hsq]
        exact (((hasDerivAt_id' phi).sub_const phiStar).fun_mul
          ((hasDerivAt_id' phi).sub_const phiStar)).congr_deriv (by ring)
      exact (hp.const_mul (gDA ^ 2 / k)).const_add _
    refine hd.congr_deriv ?_
    simp only [phiStar, izhOptimalPhi, izhSaddleNodeV]
    rcases sq_eq_one_iff.mp hsDA2 with rfl | rfl <;> (field_simp [hk_ne, hg_ne]; ring)
  · -- Part 3: Type-I condition b < a * C across all 7 2D populations in Tables 1-5
    norm_num
  · -- Part 4: D2-MSN exact monotone suppression (ESM Eq. 16, Table 2)
    dsimp only
    have hphiD2 : izhOptimalPhi (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) =
        -(4539 / 4220) := by
      unfold izhOptimalPhi; norm_num
    have hD2_poly : ∀ p : ℝ,
        izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) p =
          (44521 / 110 : ℝ) * p ^ 2 + (957729 / 1100 : ℝ) * p + 4490161 / 44000 := by
      intro p
      unfold izhRheobase izhSteadyCurrent izhSaddleNodeV
      ring
    refine ⟨hphiD2, ?_, ?_, ?_, ?_⟩
    · intro p1 p2 hp1 hp12
      rw [hD2_poly p1, hD2_poly p2]
      nlinarith
    · rw [hD2_poly 0]; norm_num
    · rw [hD2_poly (52 / 100)]; norm_num
    · rw [hD2_poly 1]; norm_num
  · -- Part 5: D1-MSN verbatim Eq. (12) sign paradox & Fig. 2A/2B/13 audit (Table 2)
    dsimp only
    have hphiD1 : izhOptimalPhi (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10) =
        22623 / 43400 := by
      unfold izhOptimalPhi; norm_num
    have hD1_poly : ∀ p : ℝ,
        izhRheobase (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10) p =
          (47089 / 113 : ℝ) * (p - 22623 / 43400) ^ 2 + 46647 / 200 := by
      intro p
      unfold izhRheobase izhSteadyCurrent izhSaddleNodeV
      ring
    have hD2_52 : izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) (52 / 100) =
        730657889 / 1100000 := by
      unfold izhRheobase izhSteadyCurrent izhSaddleNodeV; norm_num
    refine ⟨hphiD1, by rw [hphiD1]; norm_num, by rw [hphiD1]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p1 p2 hp1 hp12
      rw [hphiD1] at hp1
      rw [hD1_poly p1, hD1_poly p2]
      nlinarith
    · rw [hD1_poly (52 / 100)]; norm_num
    · rw [hD1_poly (98 / 100)]; norm_num
    · rw [hD1_poly (98 / 100), hD1_poly (52 / 100)]; norm_num
    · rw [hD1_poly (52 / 100), hD1_poly (98 / 100)]; norm_num
    · rw [hD1_poly (98 / 100), hD1_poly 1]; norm_num
    · intro phi hphi
      have hss_pos : izhSteadyCurrent (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10)
          (-684 / 10) phi (-759 / 10) > 0 := by
        unfold izhSteadyCurrent; linarith
      refine ⟨hss_pos, ?_⟩
      -- Show vSN - sqrt(IrD1/k) < -759/10, i.e. vSN + 759/10 < sqrt(IrD1/k)
      set vSN := izhSaddleNodeV (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) phi
      set Ir := izhRheobase (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10) phi
      have hIr_pos : 0 < Ir := by
        rw [show Ir = (47089 / 113 : ℝ) * (phi - 22623 / 43400) ^ 2 + 46647 / 200 from hD1_poly phi]
        nlinarith [sq_nonneg (phi - 22623 / 43400)]
      have hsqrt_pos : 0 < Real.sqrt (Ir / (113 / 100)) :=
        Real.sqrt_pos.mpr (div_pos hIr_pos (by norm_num))
      by_cases hle : vSN + 759 / 10 ≤ 0
      · linarith
      · push Not at hle
        have hcomp_vr : izhSteadyCurrent (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10)
            (-684 / 10) phi (-759 / 10) = Ir - (113 / 100 : ℝ) * (-759 / 10 - vSN) ^ 2 := by
          simp only [Ir, vSN, izhRheobase, izhSteadyCurrent, izhSaddleNodeV]
          ring
        have hsq_lt : (vSN + 759 / 10) ^ 2 < Ir / (113 / 100) := by
          have : (113 / 100 : ℝ) * (vSN + 759 / 10) ^ 2 < Ir := by
            have heq : (-759 / 10 - vSN) ^ 2 = (vSN + 759 / 10) ^ 2 := by ring
            rw [heq] at hcomp_vr
            linarith
          linarith
        have hsqrt_gt : vSN + 759 / 10 < Real.sqrt (Ir / (113 / 100)) := by
          rw [← Real.sqrt_sq (le_of_lt hle)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        linarith
    · rw [hD1_poly (52 / 100)]; norm_num
    · rw [hD2_52]; norm_num

/-! ## Theorem 3: 3D Expanded Thalamocortical Neuron, Routh-Hurwitz & Hopf Bifurcation -/

theorem solution_thalamocortical_3d_routh_hurwitz_and_hopf_bifurcation :
    StatementThalamocortical3DRouthHurwitzAndHopfBifurcation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Coupled (u1, u2) recovery subsystem Hurwitz stability & exact equilibrium
    intro aCa aK vr bCa bK v haCa haK
    have haCa_ne : aCa ≠ 0 := ne_of_gt haCa
    have haK_ne : aK ≠ 0 := ne_of_gt haK
    dsimp only
    refine ⟨by linarith, by positivity, ?_, ?_, ?_, ?_⟩
    · unfold tcEquilU1 tcEquilU2; ring
    · unfold tcEquilU1 tcEquilU2; ring
    · unfold tcEquilU1 tcEquilU2 tcEffRecoverySlope; ring
    · intro u1' u2' h1 h2
      have e1 : bCa * (v - vr) - u1' + (3 / 4 : ℝ) * u2' = 0 :=
        (mul_eq_zero.mp h1).resolve_left haCa_ne
      have e2 : bK * (v - vr) - u2' - (1 / 20 : ℝ) * u1' = 0 :=
        (mul_eq_zero.mp h2).resolve_left haK_ne
      unfold tcEquilU1 tcEquilU2
      constructor <;> linarith
  · -- Part 2: Real-eigenvalue discriminant at Table 6 a_Ca = 0.05, a_K = 0.002
    norm_num
  · -- Part 3: Exact 3x3 characteristic polynomial det(lam I - J)
    intro C aCa aK bCa bK alpha lam hC
    dsimp only
    simp [Matrix.det_fin_three, tcCharPoly, tcCharC2, tcCharC1, tcCharC0]
    field_simp [hC]
    ring
  · -- Part 4: Cubic Routh-Hurwitz stability criterion (real roots < 0, complex Re < 0)
    intro c2 c1 c0 hc2 hc1 hc0 hrh
    refine ⟨?_, ?_⟩
    · intro r hr
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ r ^ 3 := pow_nonneg hge 3
      have h2 : 0 ≤ c2 * r ^ 2 := mul_nonneg (le_of_lt hc2) (sq_nonneg r)
      have h3 : 0 ≤ c1 * r := mul_nonneg (le_of_lt hc1) hge
      linarith
    · intro r sigma omega hfac
      have h0 := hfac 0
      have h1 := hfac 1
      have hm1 := hfac (-1)
      have h2 := hfac 2
      -- Extract coefficient identities p = -2*sigma, q = sigma^2 + omega^2 from polynomial values
      have hc0_eq : c0 = -r * (sigma ^ 2 + omega ^ 2) := by linarith
      have hc2_eq : c2 = -2 * sigma - r := by linarith
      have hc1_eq : c1 = (sigma ^ 2 + omega ^ 2) + 2 * sigma * r := by linarith
      have hq_nonneg : 0 ≤ sigma ^ 2 + omega ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hr_neg : r < 0 := by
        by_contra hge
        push Not at hge
        have : -r * (sigma ^ 2 + omega ^ 2) ≤ 0 := by nlinarith
        linarith
      have hrh_id : c2 * c1 - c0 = (-2 * sigma) * (c1 + r ^ 2) := by
        rw [hc2_eq, hc1_eq, hc0_eq]; ring
      have hden_pos : 0 < c1 + r ^ 2 := by nlinarith [sq_nonneg r]
      have hneg2sig : 0 < -2 * sigma := by nlinarith
      exact ⟨hr_neg, by linarith⟩
  · -- Part 5: Genuine 3D Andronov-Hopf bifurcation point v_H in (-54.38, -54.37) < v_SN3
    dsimp only
    have hvSN3 : tcSaddleNodeV (8 / 5) (-61) (-48) 0 (1 / 2) = -(36013 / 664) := by
      unfold tcSaddleNodeV tcEffRecoverySlope; norm_num
    refine ⟨hvSN3, ?_⟩
    set f : ℝ → ℝ := fun v => tcRouthHurwitz2 200 (1 / 20) (1 / 500) 0 (1 / 2)
      (tcAlpha 200 (8 / 5) (-61) (-48) v)
    have hf_cont : ContinuousOn f (Set.Icc (-(5438 / 100 : ℝ)) (-(5437 / 100))) := by
      apply Continuous.continuousOn
      unfold f tcRouthHurwitz2 tcCharC2 tcCharC1 tcCharC0 tcAlpha
      fun_prop
    have hf_lo : 0 < f (-(5438 / 100 : ℝ)) := by
      unfold f tcRouthHurwitz2 tcCharC2 tcCharC1 tcCharC0 tcAlpha; norm_num
    have hf_hi : f (-(5437 / 100 : ℝ)) < 0 := by
      unfold f tcRouthHurwitz2 tcCharC2 tcCharC1 tcCharC0 tcAlpha; norm_num
    have hzero : (0 : ℝ) ∈ Set.Icc (f (-(5437 / 100))) (f (-(5438 / 100))) :=
      ⟨le_of_lt hf_hi, le_of_lt hf_lo⟩
    obtain ⟨vH, hvH_mem, hvH_zero⟩ := intermediate_value_Icc'
      (by norm_num : -(5438 / 100 : ℝ) ≤ -(5437 / 100)) hf_cont hzero
    have hvH_gt : -(5438 / 100 : ℝ) < vH := by
      refine lt_of_le_of_ne hvH_mem.1 ?_
      intro heq; rw [← heq] at hvH_zero; linarith
    have hvH_lt : vH < -(5437 / 100 : ℝ) := by
      refine lt_of_le_of_ne hvH_mem.2 ?_
      intro heq; rw [heq] at hvH_zero; linarith
    refine ⟨vH, hvH_gt, hvH_lt, by rw [hvSN3]; linarith, ?_, ?_, ?_, hvH_zero, ?_⟩
    · unfold tcCharC2 tcAlpha; linarith
    · unfold tcCharC1 tcAlpha; linarith
    · unfold tcCharC0 tcAlpha; linarith
    · intro lam
      have hrh0 : tcCharC0 200 (1 / 20) (1 / 500) 0 (1 / 2) (tcAlpha 200 (8 / 5) (-61) (-48) vH) =
          tcCharC2 (1 / 20) (1 / 500) (tcAlpha 200 (8 / 5) (-61) (-48) vH) *
            tcCharC1 200 (1 / 20) (1 / 500) 0 (1 / 2) (tcAlpha 200 (8 / 5) (-61) (-48) vH) := by
        unfold f tcRouthHurwitz2 at hvH_zero; linarith
      unfold tcCharPoly
      rw [hrh0]; ring
  · -- Part 6: Piecewise subthreshold bistability across v_{b_K} = -55 mV for I in [72.3, 73]
    intro I hI_lo hI_hi
    constructor
    · -- Stable equilibrium in Region 2 (-61, -55)
      set g2 : ℝ → ℝ := fun v => tcSteadyCurrent (8 / 5) (-61) (-48) 0 25 v
      have hg2_cont : ContinuousOn g2 (Set.Icc (-61 : ℝ) (-55)) := by
        apply Continuous.continuousOn
        unfold g2 tcSteadyCurrent tcEffRecoverySlope; fun_prop
      have hg2_lo : g2 (-61) < I := by
        have : g2 (-61) = 0 := by unfold g2 tcSteadyCurrent tcEffRecoverySlope; norm_num
        linarith
      have hg2_hi : I < g2 (-55) := by
        have : g2 (-55) = 132888 / 415 := by unfold g2 tcSteadyCurrent tcEffRecoverySlope; norm_num
        linarith
      obtain ⟨v2, hv2_mem, hv2_eq⟩ := intermediate_value_Icc (by norm_num : (-61 : ℝ) ≤ -55)
        hg2_cont ⟨le_of_lt hg2_lo, le_of_lt hg2_hi⟩
      have hv2_gt : -61 < v2 := by
        refine lt_of_le_of_ne hv2_mem.1 ?_
        intro heq; rw [← heq] at hv2_eq; linarith
      have hv2_lt : v2 < -55 := by
        refine lt_of_le_of_ne hv2_mem.2 ?_
        intro heq; rw [heq] at hv2_eq; linarith
      refine ⟨v2, hv2_gt, hv2_lt, hv2_eq, ?_, ?_, ?_, ?_⟩
      · unfold tcCharC2 tcAlpha; linarith
      · unfold tcCharC1 tcAlpha; linarith
      · unfold tcCharC0 tcAlpha; linarith
      · unfold tcRouthHurwitz2 tcCharC2 tcCharC1 tcCharC0 tcAlpha
        -- Quadratic in v2: at v2 in (-61, -55), prove positivity directly via exact factored lower bound
        have h1 : 0 < -(55 + v2) := by linarith
        have h2 : 0 < v2 + 61 := by linarith
        nlinarith
    · -- Stable equilibrium in Region 3 (-55, -54.5)
      set g3 : ℝ → ℝ := fun v => tcSteadyCurrent (8 / 5) (-61) (-48) 0 (1 / 2) v
      have hg3_cont : ContinuousOn g3 (Set.Icc (-55 : ℝ) (-(545 / 10))) := by
        apply Continuous.continuousOn
        unfold g3 tcSteadyCurrent tcEffRecoverySlope; fun_prop
      have hg3_lo : g3 (-55) < I := by
        have : g3 (-55) = 29988 / 415 := by unfold g3 tcSteadyCurrent tcEffRecoverySlope; norm_num
        linarith
      have hg3_hi : I < g3 (-(545 / 10)) := by
        have : g3 (-(545 / 10)) = 30329 / 415 := by
          unfold g3 tcSteadyCurrent tcEffRecoverySlope; norm_num
        linarith
      obtain ⟨v3, hv3_mem, hv3_eq⟩ := intermediate_value_Icc
        (by norm_num : (-55 : ℝ) ≤ -(545 / 10)) hg3_cont ⟨le_of_lt hg3_lo, le_of_lt hg3_hi⟩
      have hv3_gt : -55 < v3 := by
        refine lt_of_le_of_ne hv3_mem.1 ?_
        intro heq; rw [← heq] at hv3_eq; linarith
      have hv3_lt : v3 < -(545 / 10) := by
        refine lt_of_le_of_ne hv3_mem.2 ?_
        intro heq; rw [heq] at hv3_eq; linarith
      refine ⟨v3, hv3_gt, hv3_lt, hv3_eq, ?_, ?_, ?_, ?_⟩
      · unfold tcCharC2 tcAlpha; linarith
      · unfold tcCharC1 tcAlpha; linarith
      · unfold tcCharC0 tcAlpha; linarith
      · unfold tcRouthHurwitz2 tcCharC2 tcCharC1 tcCharC0 tcAlpha
        have h1 : 0 < -(545 / 10 : ℝ) - v3 := by linarith
        have h2 : 0 < v3 + 55 := by linarith
        nlinarith
  · -- Part 7: Hyperpolarized rebound-bursting threshold/reset shift below v_{b_Ca} = -65 mV
    intro v hv
    unfold tcEquilU1
    refine ⟨by linarith, by linarith, by linarith, by norm_num⟩

/-! ## Theorem 4: Pallidal (GPe/GPi) & STN piecewise dynamics and errata audit -/

theorem solution_pallidal_stn_piecewise_bifurcation_and_errata_audit :
    StatementPallidalSTNPiecewiseBifurcationAndErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: GPe vs GPi shared basal rheobase & 4x capacitance time-scale separation
    unfold izhRheobase izhSteadyCurrent izhSaddleNodeV izhJacDet
    norm_num
  · -- Part 2: Verbatim ESM Eq. (19) GPe typo (b = 0.25 vs k = 0.25) > 18.99x rheobase inflation
    dsimp only
    unfold izhRheobase izhSteadyCurrent izhSaddleNodeV
    norm_num
  · -- Part 3: STN piecewise dynamics (Eqs. 24-25) vs Table 5 & hyperpolarized rebound sag
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold izhJacDet; norm_num
    · unfold izhVField; norm_num
    · unfold izhUField; norm_num
    · unfold izhJacTrace; norm_num
    · unfold izhJacDet; norm_num
    · unfold izhRheobase izhSteadyCurrent izhSaddleNodeV; norm_num
    · unfold izhRheobase izhSteadyCurrent izhSaddleNodeV; norm_num
    · intro v hv; constructor <;> linarith
  · -- Part 4: Table 7 u_0 = b v_0 equilibrium-offset audit
    intro b vr v0
    refine ⟨by ring, by norm_num, by norm_num⟩

/-! ## Theorem 5: Dopamine-modulated delayed STDP, BG gating gains & network wiring errata -/

theorem solution_network_stdp_delay_asymmetry_and_wiring_errata :
    StatementNetworkSTDPDelayAsymmetryAndWiringErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: STDP dopamine learning-rate range & 6x PD-to-healthy amplification
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro phi h0 h1; unfold stdpOmega; constructor <;> linarith
    · intro p1 p2 hlt; unfold stdpOmega; linarith
    · unfold stdpOmega; norm_num
    · unfold stdpOmega; norm_num
    · unfold stdpOmega; norm_num
    · unfold stdpOmega; norm_num
  · -- Part 2: Axonal-delay conservation law & impossibility of reciprocal potentiation
    intro tA tB tdA tdB dt Jinc phi htdA htdB _ hJinc hphi
    have homega_pos : 0 < stdpOmega phi := by unfold stdpOmega; linarith
    have hstep_pos : 0 < Jinc * stdpOmega phi := mul_pos hJinc homega_pos
    have hsum : stdpFiringLag tA tdA tB + stdpFiringLag tB tdB tA = tdA + tdB := by
      unfold stdpFiringLag; ring
    have hle_of_pos_lag : ∀ x y td : ℝ, 0 < stdpFiringLag x td y →
        stdpDelta x td y dt Jinc phi ≤ 0 := by
      intro x y td hlag
      unfold stdpDelta
      dsimp only
      split_ifs with h1 h2
      · exact le_refl 0
      · exact absurd hlag (not_lt.mpr h2)
      · linarith
    refine ⟨hsum, ?_, ?_, ?_⟩
    · rintro ⟨hAB, hBA⟩
      have hlag_le : ∀ x y td : ℝ, 0 < stdpDelta x td y dt Jinc phi →
          stdpFiringLag x td y ≤ 0 := by
        intro x y td hpos
        by_contra hgt
        push Not at hgt
        linarith [hle_of_pos_lag x y td hgt]
      have h1 := hlag_le tA tB tdA hAB
      have h2 := hlag_le tB tA tdB hBA
      linarith
    · exact hle_of_pos_lag tA tA tdA (by unfold stdpFiringLag; linarith)
    · intro habs
      have hminA : |tA - tB| < tdA := lt_of_lt_of_le habs (min_le_left _ _)
      have hminB : |tA - tB| < tdB := lt_of_lt_of_le habs (min_le_right _ _)
      have h1 : tA - tB < tdB := lt_of_le_of_lt (le_abs_self _) hminB
      have h2 : -(tA - tB) < tdA := lt_of_le_of_lt (neg_le_abs _) hminA
      exact ⟨hle_of_pos_lag tA tB tdA (by unfold stdpFiringLag; linarith),
             hle_of_pos_lag tB tA tdB (by unfold stdpFiringLag; linarith)⟩
  · -- Part 3: Hard-clamped STDP interval invariance |s| <= sMax
    intro s ds sMax hsMax
    unfold stdpClampedUpdate
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · -- Part 4: Per-spike-pair STDP drift upper bound
    intro tPre td tPost dt Jinc phi hJinc hphi0 hphi1
    have homega_pos : 0 < stdpOmega phi := by unfold stdpOmega; linarith
    have homega_le : stdpOmega phi ≤ 3 / 250 := by unfold stdpOmega; linarith
    have hstep_pos : 0 < Jinc * stdpOmega phi := mul_pos hJinc homega_pos
    have hstep_le : Jinc * stdpOmega phi ≤ (3 / 250 : ℝ) * Jinc := by nlinarith
    unfold stdpDelta
    dsimp only
    split_ifs with h1 h2
    · rw [abs_zero]; positivity
    · rw [abs_of_pos hstep_pos]; exact hstep_le
    · rw [abs_neg, abs_of_pos hstep_pos]; exact hstep_le
  · -- Part 5: Basal ganglia pathway gain ratios & Scenario 5 PD tremor 4x reduction
    norm_num
  · -- Part 6: Table 9 vs Eqs. (3),(15),(18) double-negation sign reversal audit
    refine ⟨?_, ?_⟩
    · intro r1 r2 Js hr1 hr2 hJs
      have : r1 * (r2 * Js) < 0 := mul_neg_of_pos_of_neg hr1 (mul_neg_of_pos_of_neg hr2 hJs)
      linarith
    · intro r1 r2 hr1 hr2
      have hp : 0 < r1 * r2 := mul_pos hr1 hr2
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · -- Part 7: Table 9 vs Table 10 synapse-count/probability mismatches & matrix dimension audit
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro Npre Npost hne heq
    exact hne (Prod.mk.inj heq).1

end BioProblems.BasalGangliaThalamoCorticalOscillations
