import BioProblems.Statements.AlzheimerTauPETDualReferenceKinetics

/-!
# Verified Proofs: Alzheimer ¹⁸F-Flortaucipir Tau PET Dual-Reference Kinetics & Audits

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.AlzheimerTauPETDualReferenceKinetics` for Yun Zhou et al. (2021),
*EJNMMI*, DOI `10.1007/s00259-020-05134-w`.
-/

namespace BioProblems.Proofs.AlzheimerTauPETDualReferenceKinetics

open BioProblems.Statements.AlzheimerTauPETDualReferenceKinetics

theorem solution_srtm2_operational_equivalence :
    TargetSRTM2OperationalEquivalence := by
  intro K1 K1R k2 k2R k2p T CP CT CREF hK1 hK1R hk2 hk2R hk2p hT hSRTM
    hCP hCT hCREF hCT0 hCREF0 hdCREF hdCT
  dsimp only
  set R1 : ℝ := K1 / K1R with hR1_def
  set dvr : ℝ := srtm2DVR R1 k2R k2p with hdvr_def
  set delta : ℝ := 1 / k2p with hdelta_def
  have hK1_ne : K1 ≠ 0 := ne_of_gt hK1
  have hK1R_ne : K1R ≠ 0 := ne_of_gt hK1R
  have hk2_ne : k2 ≠ 0 := ne_of_gt hk2
  have hk2R_ne : k2R ≠ 0 := ne_of_gt hk2R
  have hk2p_ne : k2p ≠ 0 := ne_of_gt hk2p
  have hR1_pos : 0 < R1 := div_pos hK1 hK1R
  have hk2_eq : k2 = R1 * k2R := by
    rw [hR1_def]
    have hcross : K1 * k2R = K1R * k2 := by
      have := hSRTM
      field_simp [hk2_ne, hk2R_ne] at this
      linarith
    field_simp [hK1R_ne]
    linarith
  have hdvr_k2 : dvr = k2 / k2p := by
    rw [hdvr_def, srtm2DVR, ← hk2_eq]
  have hdvr_vt : dvr = (K1 / k2p) / (K1R / k2R) := by
    rw [hdvr_def, srtm2DVR, hR1_def]
    field_simp [hK1R_ne, hk2R_ne, hk2p_ne]
  have hk2p_eq : k2p = R1 * k2R / dvr := by
    rw [hdvr_def, srtm2DVR]
    have hnum_ne : R1 * k2R ≠ 0 := mul_ne_zero (ne_of_gt hR1_pos) hk2R_ne
    field_simp [hk2p_ne, hnum_ne]
  have hbp : srtm2BPND R1 k2R k2p + 1 = dvr := by
    unfold srtm2BPND
    rw [← hdvr_def]
    ring
  have hdiff : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun u => CT u - R1 * CREF u) (R1 * k2R * CREF s - k2p * CT s) s := by
    intro s hs
    have h3 : HasDerivAt (fun u => CT u - R1 * CREF u)
        (K1 * CP s - k2p * CT s - R1 * (K1R * CP s - k2R * CREF s)) s :=
      (hdCT s hs).sub ((hdCREF s hs).const_mul R1)
    have hval : K1 * CP s - k2p * CT s - R1 * (K1R * CP s - k2R * CREF s) =
        R1 * k2R * CREF s - k2p * CT s := by
      rw [hR1_def]
      field_simp [hK1R_ne]
      ring
    rwa [hval] at h3
  have heq23 : ∀ t ∈ Set.Icc 0 T,
      CT t = R1 * (CREF t + k2R * ∫ s in (0 : ℝ)..t, CREF s) - k2p * ∫ s in (0 : ℝ)..t, CT s ∧
      (∫ s in (0 : ℝ)..t, CT s) =
        dvr * ((∫ s in (0 : ℝ)..t, CREF s) + CREF t / k2R) - delta * CT t := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hCREF_int : IntervalIntegrable CREF MeasureTheory.volume 0 t :=
      (hCREF.mono hsub).intervalIntegrable
    have hCT_int : IntervalIntegrable CT MeasureTheory.volume 0 t :=
      (hCT.mono hsub).intervalIntegrable
    have hrhs_int : IntervalIntegrable (fun s => R1 * k2R * CREF s - k2p * CT s)
        MeasureTheory.volume 0 t :=
      (hCREF_int.const_mul (R1 * k2R)).sub (hCT_int.const_mul k2p)
    have hftc : ∫ s in (0 : ℝ)..t, (R1 * k2R * CREF s - k2p * CT s) =
        (CT t - R1 * CREF t) - (CT 0 - R1 * CREF 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hdiff s (hsub hs)) hrhs_int
    have hsplit : ∫ s in (0 : ℝ)..t, (R1 * k2R * CREF s - k2p * CT s) =
        R1 * k2R * (∫ s in (0 : ℝ)..t, CREF s) - k2p * (∫ s in (0 : ℝ)..t, CT s) := by
      rw [intervalIntegral.integral_sub (hCREF_int.const_mul _) (hCT_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit, hCT0, hCREF0] at hftc
    have heq2 : CT t = R1 * (CREF t + k2R * ∫ s in (0 : ℝ)..t, CREF s) -
        k2p * ∫ s in (0 : ℝ)..t, CT s := by linarith
    refine ⟨heq2, ?_⟩
    rw [hdvr_def, srtm2DVR, hdelta_def]
    field_simp [hk2R_ne, hk2p_ne]
    linarith
  refine ⟨hk2_eq, hdvr_k2, hdvr_vt, hk2p_eq, hbp, hdiff, heq23, ?_, ?_⟩
  · intro t ht hCT_pos
    have h3 := (heq23 t ht).2
    have hCT_ne : CT t ≠ 0 := ne_of_gt hCT_pos
    refine ⟨?_, ?_⟩
    · rw [h3]
      field_simp [hCT_ne]
      ring
    · rw [hdelta_def]
      have : 0 < 1 / k2p := div_pos one_pos hk2p
      linarith
  · intro t ht c hCT_pos hratio
    have h3 := (heq23 t ht).2
    have hCT_ne : CT t ≠ 0 := ne_of_gt hCT_pos
    have hCREF_eq : CREF t = c * CT t := by
      have := hratio
      field_simp [hCT_ne] at this
      linarith
    rw [h3, hCREF_eq, hdvr_def, srtm2DVR, hdelta_def]
    field_simp [hCT_ne, hk2R_ne, hk2p_ne]
    ring

private lemma oneTCM_factor (K1 k2 : ℝ) (CP : ℝ → ℝ) (t : ℝ) :
    oneTCM K1 k2 CP t =
      K1 * Real.exp (-k2 * t) * ∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s) := by
  unfold oneTCM
  have hcongr : (∫ s in (0 : ℝ)..t, CP s * Real.exp (-k2 * (t - s))) =
      ∫ s in (0 : ℝ)..t, Real.exp (-k2 * t) * (CP s * Real.exp (k2 * s)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : Real.exp (-k2 * (t - s)) = Real.exp (-k2 * t) * Real.exp (k2 * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

private lemma oneTCM_continuousOn (K1 k2 T : ℝ) (CP : ℝ → ℝ) (hT : 0 < T)
    (hCP : ContinuousOn CP (Set.Icc 0 T)) :
    ContinuousOn (oneTCM K1 k2 CP) (Set.Icc 0 T) := by
  have hfun : oneTCM K1 k2 CP = fun t =>
      K1 * Real.exp (-k2 * t) * ∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s) := by
    ext t; exact oneTCM_factor K1 k2 CP t
  rw [hfun]
  have hintegrand : ContinuousOn (fun s => CP s * Real.exp (k2 * s)) (Set.Icc 0 T) :=
    hCP.mul (Continuous.continuousOn (by fun_prop))
  have hint_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s))
      (Set.Icc 0 T) := by
    have hsub : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le (le_of_lt hT)
    have hintegrable : MeasureTheory.IntegrableOn (fun s => CP s * Real.exp (k2 * s))
        (Set.uIcc 0 T) MeasureTheory.volume := by
      rw [hsub]
      exact hintegrand.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
      (f := fun s => CP s * Real.exp (k2 * s)) (μ := MeasureTheory.volume)
      hintegrable
    simpa only [hsub] using hprim
  have hexp_cont : ContinuousOn (fun t => K1 * Real.exp (-k2 * t)) (Set.Icc 0 T) :=
    Continuous.continuousOn (by fun_prop)
  exact hexp_cont.mul hint_cont

private lemma oneTCM_hasDerivAt (K1 k2 T t : ℝ) (CP : ℝ → ℝ) (ht : t ∈ Set.Ioo 0 T)
    (hCP : ContinuousOn CP (Set.Icc 0 T)) :
    HasDerivAt (oneTCM K1 k2 CP) (K1 * CP t - k2 * oneTCM K1 k2 CP t) t := by
  have hfun : oneTCM K1 k2 CP = fun u =>
      K1 * Real.exp (-k2 * u) * ∫ s in (0 : ℝ)..u, CP s * Real.exp (k2 * s) := by
    ext u; exact oneTCM_factor K1 k2 CP u
  rw [hfun]
  set g : ℝ → ℝ := fun s => CP s * Real.exp (k2 * s)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    hCP.mul (Continuous.continuousOn (by fun_prop))
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le (le_of_lt ht.1)]
    exact Set.Icc_subset_Icc_right (le_of_lt ht.2)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (hg_cont.mono hsub).intervalIntegrable
  have hg_meas : StronglyMeasurableAtFilter g (nhds t) MeasureTheory.volume :=
    (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hg_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hI : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at
  have hE : HasDerivAt (fun u => K1 * Real.exp (-k2 * u))
      (K1 * (Real.exp (-k2 * t) * (-k2 * 1))) t := by
    have hlin : HasDerivAt (fun u : ℝ => -k2 * u) (-k2 * 1) t :=
      (hasDerivAt_id t).const_mul (-k2)
    exact hlin.exp.const_mul K1
  have hmul : HasDerivAt
      (fun u => K1 * Real.exp (-k2 * u) * ∫ s in (0 : ℝ)..u, CP s * Real.exp (k2 * s))
      (K1 * (Real.exp (-k2 * t) * (-k2 * 1)) * (∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s)) +
        K1 * Real.exp (-k2 * t) * (CP t * Real.exp (k2 * t))) t :=
    hE.mul hI
  have hexp_cancel : Real.exp (-k2 * t) * Real.exp (k2 * t) = 1 := by
    rw [← Real.exp_add]
    have : -k2 * t + k2 * t = 0 := by ring
    rw [this, Real.exp_zero]
  have hval : K1 * (Real.exp (-k2 * t) * (-k2 * 1)) *
      (∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s)) +
      K1 * Real.exp (-k2 * t) * (CP t * Real.exp (k2 * t)) =
      K1 * CP t -
        k2 * (K1 * Real.exp (-k2 * t) * ∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s)) := by
    calc
      K1 * (Real.exp (-k2 * t) * (-k2 * 1)) * (∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s)) +
          K1 * Real.exp (-k2 * t) * (CP t * Real.exp (k2 * t))
        = K1 * (Real.exp (-k2 * t) * Real.exp (k2 * t)) * CP t -
            k2 * (K1 * Real.exp (-k2 * t) * ∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s)) := by ring
      _ = K1 * CP t -
            k2 * (K1 * Real.exp (-k2 * t) * ∫ s in (0 : ℝ)..t, CP s * Real.exp (k2 * s)) := by
          rw [hexp_cancel, mul_one]
  rwa [hval] at hmul

private lemma oneTCM_const_input (K1 k2 C0 t : ℝ) (hk2 : 0 < k2) :
    oneTCM K1 k2 (fun _ => C0) t = K1 * C0 * (1 - Real.exp (-k2 * t)) / k2 := by
  unfold oneTCM
  have hk2_ne : k2 ≠ 0 := ne_of_gt hk2
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u => (C0 / k2) * Real.exp (-k2 * (t - u)))
        (C0 * Real.exp (-k2 * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => t - u) (0 - 1) s :=
      (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun u : ℝ => -k2 * (t - u)) (-k2 * (0 - 1)) s := h1.const_mul (-k2)
    have h3 : HasDerivAt (fun u => (C0 / k2) * Real.exp (-k2 * (t - u)))
        ((C0 / k2) * (Real.exp (-k2 * (t - s)) * (-k2 * (0 - 1)))) s := h2.exp.const_mul (C0 / k2)
    have hval : (C0 / k2) * (Real.exp (-k2 * (t - s)) * (-k2 * (0 - 1))) =
        C0 * Real.exp (-k2 * (t - s)) := by
      field_simp [hk2_ne]
      ring
    rwa [hval] at h3
  have hint : IntervalIntegrable (fun s => C0 * Real.exp (-k2 * (t - s))) MeasureTheory.volume 0 t :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  field_simp [hk2_ne]

private lemma tendsto_one_sub_exp_div (k : ℝ) :
    Filter.Tendsto (fun t : ℝ => (1 - Real.exp (-k * t)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds k) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-k * t)) k 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -k * t) (-k * 1) 0 := (hasDerivAt_id 0).const_mul (-k)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-k * t)) (Real.exp (-k * 0) * (-k * 1)) 0 :=
      hlin.exp
    have hsub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-k * t))
        (0 - Real.exp (-k * 0) * (-k * 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp
    have hval : (0 - Real.exp (-k * 0) * (-k * 1) : ℝ) = k := by
      simp only [mul_zero, Real.exp_zero, mul_one, one_mul]
      ring
    rwa [hval] at hsub
  have hslope := hd.tendsto_slope_zero_right
  refine hslope.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
  have ht_ne : t ≠ 0 := ne_of_gt ht
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, sub_self, sub_zero, zero_add]
  rw [inv_mul_eq_div]

theorem solution_dual_reference_suvr_approximation_law :
    TargetDualReferenceSUVRApproximationLaw := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 2A: Late-phase quasi-equilibrium washout law
    intro R1 k2R dvr lam AREF t1 t2 hR1 hk2R hdvr hlam hlam_k2R hlam_den hAREF ht12
    dsimp only
    set k2p : ℝ := R1 * k2R / dvr
    set m : ℝ := suvrLPModel R1 k2R dvr lam
    set CREF : ℝ → ℝ := fun t => AREF * Real.exp (-lam * t)
    set CT : ℝ → ℝ := fun t => (AREF * m) * Real.exp (-lam * t)
    have hden_pos : 0 < R1 * k2R - lam * dvr := sub_pos.mpr hlam_den
    have hden_ne : R1 * k2R - lam * dvr ≠ 0 := ne_of_gt hden_pos
    have hdvr_ne : dvr ≠ 0 := ne_of_gt hdvr
    have hR1_ne : R1 ≠ 0 := ne_of_gt hR1
    have hk2R_ne : k2R ≠ 0 := ne_of_gt hk2R
    have hCT_rel : ∀ t, CT t = m * CREF t := fun t => by
      dsimp only [CT, CREF]; ring
    have hode : ∀ t : ℝ,
        HasDerivAt (fun u => CT u - R1 * CREF u) (R1 * k2R * CREF t - k2p * CT t) t := by
      intro t
      have hlin : HasDerivAt (fun u : ℝ => -lam * u) (-lam * 1) t :=
        (hasDerivAt_id t).const_mul (-lam)
      have hexp := hlin.exp
      have h1 : HasDerivAt (fun u => (AREF * m - R1 * AREF) * Real.exp (-lam * u))
          ((AREF * m - R1 * AREF) * (Real.exp (-lam * t) * (-lam * 1))) t :=
        hexp.const_mul (AREF * m - R1 * AREF)
      have hfun : (fun u => CT u - R1 * CREF u) =
          fun u => (AREF * m - R1 * AREF) * Real.exp (-lam * u) := by
        ext u; dsimp only [CT, CREF]; ring
      rw [hfun]
      convert h1 using 1
      dsimp only [CT, CREF, k2p, m, suvrLPModel]
      field_simp [hdvr_ne, hden_ne]
      ring
    have hsuvr : suvrWindow CT CREF t1 t2 = m := by
      unfold suvrWindow
      have hint_pos : 0 < ∫ s in t1..t2, CREF s :=
        intervalIntegral.integral_pos ht12 (Continuous.continuousOn (by fun_prop))
          (fun x _ => le_of_lt (mul_pos hAREF (Real.exp_pos _)))
          ⟨(t1 + t2) / 2, ⟨by linarith, by linarith⟩, mul_pos hAREF (Real.exp_pos _)⟩
      have hnum : (∫ s in t1..t2, CT s) = m * ∫ s in t1..t2, CREF s := by
        have hcongr : (∫ s in t1..t2, CT s) = ∫ s in t1..t2, m * CREF s :=
          intervalIntegral.integral_congr fun s _ => hCT_rel s
        rw [hcongr, intervalIntegral.integral_const_mul]
      rw [hnum, mul_div_cancel_right₀ m (ne_of_gt hint_pos)]
    have hbias_eq : m - dvr = lam * dvr * (dvr - R1) / (R1 * k2R - lam * dvr) := by
      dsimp only [m, suvrLPModel]
      rw [div_sub' hden_ne]
      congr 1
      ring
    have hgt : dvr < m ↔ R1 < dvr := by
      rw [← sub_pos, hbias_eq, div_pos_iff_of_pos_right hden_pos,
        mul_pos_iff_of_pos_left (mul_pos hlam hdvr), sub_pos]
    have heq : m = dvr ↔ dvr = R1 := by
      rw [← sub_eq_zero, hbias_eq, div_eq_zero_iff]
      constructor
      · intro h
        have hnum := h.resolve_right hden_ne
        have hld_ne : lam * dvr ≠ 0 := ne_of_gt (mul_pos hlam hdvr)
        have := (mul_eq_zero.mp hnum).resolve_left hld_ne
        linarith
      · intro h; left; rw [h, sub_self, mul_zero]
    have hlt : m < dvr ↔ dvr < R1 := by
      rw [← sub_neg, hbias_eq, div_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · have : dvr - R1 < 0 := by nlinarith [mul_pos hlam hdvr]
          linarith
      · intro h
        right
        exact ⟨mul_neg_of_pos_of_neg (mul_pos hlam hdvr) (sub_neg.mpr h), hden_pos⟩
    have hd1 : HasDerivAt (fun x => suvrLPBias R1 k2R x lam)
        (suvrLPBiasDeriv R1 k2R dvr lam) dvr := by
      unfold suvrLPBias suvrLPModel suvrLPBiasDeriv
      have hnum : HasDerivAt (fun x : ℝ => x * (R1 * (k2R - lam)))
          (1 * (R1 * (k2R - lam))) dvr := (hasDerivAt_id dvr).mul_const _
      have hden : HasDerivAt (fun x : ℝ => R1 * k2R - lam * x)
          (0 - lam * 1) dvr := (hasDerivAt_const dvr _).sub ((hasDerivAt_id dvr).const_mul lam)
      have hq : HasDerivAt (fun x : ℝ => x * (R1 * (k2R - lam)) / (R1 * k2R - lam * x) - x)
          ((1 * (R1 * (k2R - lam)) * (R1 * k2R - lam * dvr) -
            dvr * (R1 * (k2R - lam)) * (0 - lam * 1)) / (R1 * k2R - lam * dvr) ^ 2 - 1) dvr :=
        (hnum.div hden hden_ne).sub (hasDerivAt_id dvr)
      have hval : (1 * (R1 * (k2R - lam)) * (R1 * k2R - lam * dvr) -
            dvr * (R1 * (k2R - lam)) * (0 - lam * 1)) / (R1 * k2R - lam * dvr) ^ 2 - 1 =
          R1 ^ 2 * k2R * (k2R - lam) / (R1 * k2R - lam * dvr) ^ 2 - 1 := by
        congr 1; congr 1; ring
      rwa [hval] at hq
    have hd2 : HasDerivAt (fun x => suvrLPBiasDeriv R1 k2R x lam)
        (suvrLPBiasSecondDeriv R1 k2R dvr lam) dvr := by
      unfold suvrLPBiasDeriv suvrLPBiasSecondDeriv
      have hden : HasDerivAt (fun x : ℝ => R1 * k2R - lam * x)
          (0 - lam * 1) dvr := (hasDerivAt_const dvr _).sub ((hasDerivAt_id dvr).const_mul lam)
      have hsq : HasDerivAt (fun x : ℝ => (R1 * k2R - lam * x) ^ 2)
          (2 * (R1 * k2R - lam * dvr) ^ 1 * (0 - lam * 1)) dvr := hden.pow 2
      have hsq_ne : (R1 * k2R - lam * dvr) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
      have hq : HasDerivAt (fun x : ℝ => R1 ^ 2 * k2R * (k2R - lam) / (R1 * k2R - lam * x) ^ 2 - 1)
          ((0 * (R1 * k2R - lam * dvr) ^ 2 -
            R1 ^ 2 * k2R * (k2R - lam) * (2 * (R1 * k2R - lam * dvr) ^ 1 * (0 - lam * 1))) /
            ((R1 * k2R - lam * dvr) ^ 2) ^ 2) dvr :=
        ((hasDerivAt_const dvr (R1 ^ 2 * k2R * (k2R - lam))).div hsq hsq_ne).sub_const 1
      have hval : (0 * (R1 * k2R - lam * dvr) ^ 2 -
            R1 ^ 2 * k2R * (k2R - lam) * (2 * (R1 * k2R - lam * dvr) ^ 1 * (0 - lam * 1))) /
            ((R1 * k2R - lam * dvr) ^ 2) ^ 2 =
          2 * lam * R1 ^ 2 * k2R * (k2R - lam) / (R1 * k2R - lam * dvr) ^ 3 := by
        field_simp [hden_ne]
        ring
      rwa [hval] at hq
    have hconv : 0 < suvrLPBiasSecondDeriv R1 k2R dvr lam := by
      unfold suvrLPBiasSecondDeriv
      exact div_pos
        (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hlam) (sq_pos_of_pos hR1)) hk2R)
          (sub_pos.mpr hlam_k2R))
        (pow_pos hden_pos 3)
    have hmon : R1 ≤ dvr → 0 < suvrLPBiasDeriv R1 k2R dvr lam := by
      intro hge
      unfold suvrLPBiasDeriv
      rw [sub_pos, one_lt_div (sq_pos_of_pos hden_pos)]
      have hle : R1 * k2R - lam * dvr ≤ R1 * (k2R - lam) := by nlinarith
      have hsq_le : (R1 * k2R - lam * dvr) ^ 2 ≤ (R1 * (k2R - lam)) ^ 2 :=
        sq_le_sq' (by linarith) hle
      have hstrict : (R1 * (k2R - lam)) ^ 2 < R1 ^ 2 * k2R * (k2R - lam) := by
        have hpos1 : 0 < R1 ^ 2 * (k2R - lam) := mul_pos (sq_pos_of_pos hR1) (sub_pos.mpr hlam_k2R)
        nlinarith
      linarith
    exact ⟨hode, hsuvr, hgt, heq, hlt, hd1, hd2, hconv, hmon⟩
  · -- Part 2B: Universal 1TCM convolution ODE & early-phase `SUVR_EP` vs `R_1`
    intro K1 K1R k2R k2p T CP hK1 hK1R hk2R hk2p hT hCP hCP_pos
    dsimp only
    set R1 : ℝ := K1 / K1R
    set dvr : ℝ := srtm2DVR R1 k2R k2p
    set CT : ℝ → ℝ := oneTCM K1 k2p CP
    set CREF : ℝ → ℝ := oneTCM K1R k2R CP
    have hK1R_ne : K1R ≠ 0 := ne_of_gt hK1R
    have hR1_pos : 0 < R1 := div_pos hK1 hK1R
    have hCT_cont : ContinuousOn CT (Set.Icc 0 T) := oneTCM_continuousOn K1 k2p T CP hT hCP
    have hCREF_cont : ContinuousOn CREF (Set.Icc 0 T) := oneTCM_continuousOn K1R k2R T CP hT hCP
    have hCREF_pos_on : ∀ t ∈ Set.Ioc 0 T, 0 < CREF t := by
      intro t ht
      dsimp only [CREF, oneTCM]
      have hint : 0 < ∫ s in (0 : ℝ)..t, CP s * Real.exp (-k2R * (t - s)) :=
        intervalIntegral.integral_pos ht.1
          ((hCP.mono (Set.Icc_subset_Icc_right ht.2)).mul (Continuous.continuousOn (by fun_prop)))
          (fun s hs => le_of_lt (mul_pos (hCP_pos s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩)
            (Real.exp_pos _)))
          ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩,
            mul_pos (hCP_pos (t / 2) ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩)
              (Real.exp_pos _)⟩
      exact mul_pos hK1R hint
    have hCREF_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ CREF t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · dsimp only [CREF, oneTCM]; simp
      · exact le_of_lt (hCREF_pos_on t ⟨hpos, ht.2⟩)
    have hdiff_id : ∀ t ∈ Set.Icc 0 T,
        R1 * CREF t - CT t =
          K1 * ∫ s in (0 : ℝ)..t, CP s * (Real.exp (-k2R * (t - s)) - Real.exp (-k2p * (t - s))) := by
      intro t ht
      dsimp only [CT, CREF, oneTCM, R1]
      have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
        rw [Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc_right ht.2
      have hi1 : IntervalIntegrable (fun s => CP s * Real.exp (-k2R * (t - s)))
          MeasureTheory.volume 0 t :=
        ((hCP.mono hsub).mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s => CP s * Real.exp (-k2p * (t - s)))
          MeasureTheory.volume 0 t :=
        ((hCP.mono hsub).mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
      have hcongr : (∫ s in (0 : ℝ)..t,
          CP s * (Real.exp (-k2R * (t - s)) - Real.exp (-k2p * (t - s)))) =
          (∫ s in (0 : ℝ)..t, CP s * Real.exp (-k2R * (t - s))) -
          (∫ s in (0 : ℝ)..t, CP s * Real.exp (-k2p * (t - s))) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      rw [hcongr]
      field_simp [hK1R_ne]
    refine ⟨fun t ht => ⟨oneTCM_hasDerivAt K1 k2p T t CP ht hCP,
      oneTCM_hasDerivAt K1R k2R T t CP ht hCP⟩, ?_⟩
    intro t1 t2 ht1 ht12 ht2
    have hwin_sub : Set.Icc t1 t2 ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht1 ht2
    have hwin_u : Set.uIcc t1 t2 ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le (le_of_lt ht12)]; exact hwin_sub
    have hden_pos : 0 < ∫ t in t1..t2, CREF t :=
      intervalIntegral.integral_pos ht12 (hCREF_cont.mono hwin_sub)
        (fun x hx => hCREF_nonneg x (hwin_sub ⟨le_of_lt hx.1, hx.2⟩))
        ⟨(t1 + t2) / 2, ⟨by linarith, by linarith⟩,
          hCREF_pos_on ((t1 + t2) / 2) ⟨by linarith, by linarith⟩⟩
    have hCT_wint : IntervalIntegrable CT MeasureTheory.volume t1 t2 :=
      (hCT_cont.mono hwin_u).intervalIntegrable
    have hCREF_wint : IntervalIntegrable CREF MeasureTheory.volume t1 t2 :=
      (hCREF_cont.mono hwin_u).intervalIntegrable
    refine ⟨?_, ?_, ?_⟩
    · intro hdvr_lt
      have hk2_lt : k2R < k2p := by
        have h := hdvr_lt
        dsimp only [dvr, srtm2DVR] at h
        rw [div_lt_iff₀ hk2p] at h
        nlinarith
      have hpt_pos : ∀ t ∈ Set.Ioc 0 T, 0 < R1 * CREF t - CT t := by
        intro t ht
        rw [hdiff_id t ⟨le_of_lt ht.1, ht.2⟩]
        refine mul_pos hK1 ?_
        refine intervalIntegral.integral_pos ht.1
          ((hCP.mono (Set.Icc_subset_Icc_right ht.2)).mul
            ((Continuous.continuousOn (by fun_prop)).sub (Continuous.continuousOn (by fun_prop))))
          (fun s hs => ?_)
          ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, ?_⟩
        · have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
          have hexp : Real.exp (-k2p * (t - s)) ≤ Real.exp (-k2R * (t - s)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_nonneg (le_of_lt (hCP_pos s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩))
            (sub_nonneg.mpr hexp)
        · have hts : 0 < t - t / 2 := by linarith [ht.1]
          have hexp : Real.exp (-k2p * (t - t / 2)) < Real.exp (-k2R * (t - t / 2)) :=
            Real.exp_lt_exp.mpr (by nlinarith)
          exact mul_pos (hCP_pos (t / 2) ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩)
            (sub_pos.mpr hexp)
      have hpt_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R1 * CREF t - CT t := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · dsimp only [CT, CREF, oneTCM]; simp
        · exact le_of_lt (hpt_pos t ⟨hpos, ht.2⟩)
      have hint_pos : 0 < ∫ t in t1..t2, (R1 * CREF t - CT t) :=
        intervalIntegral.integral_pos ht12
          (((hCREF_cont.mono hwin_sub).const_mul R1).sub (hCT_cont.mono hwin_sub))
          (fun x hx => hpt_nn x (hwin_sub ⟨le_of_lt hx.1, hx.2⟩))
          ⟨(t1 + t2) / 2, ⟨by linarith, by linarith⟩,
            hpt_pos ((t1 + t2) / 2) ⟨by linarith, by linarith⟩⟩
      rw [intervalIntegral.integral_sub (hCREF_wint.const_mul R1) hCT_wint,
        intervalIntegral.integral_const_mul] at hint_pos
      unfold suvrWindow
      rw [div_lt_iff₀ hden_pos]
      linarith
    · intro hdvr_eq
      have hk2_eq : k2p = k2R := by
        have h := hdvr_eq
        dsimp only [dvr, srtm2DVR] at h
        rw [div_eq_iff (ne_of_gt hk2p)] at h
        nlinarith
      have hpt_eq : ∀ t ∈ Set.Icc 0 T, CT t = R1 * CREF t := by
        intro t ht
        have := hdiff_id t ht
        rw [hk2_eq] at this
        simp only [sub_self, mul_zero, intervalIntegral.integral_zero] at this
        linarith
      have hnum : (∫ t in t1..t2, CT t) = R1 * ∫ t in t1..t2, CREF t := by
        have hcongr : (∫ t in t1..t2, CT t) = ∫ t in t1..t2, R1 * CREF t :=
          intervalIntegral.integral_congr fun t ht => hpt_eq t (hwin_u ht)
        rw [hcongr, intervalIntegral.integral_const_mul]
      unfold suvrWindow
      rw [hnum, mul_div_cancel_right₀ R1 (ne_of_gt hden_pos)]
    · intro hdvr_gt
      have hk2_gt : k2p < k2R := by
        have h := hdvr_gt
        dsimp only [dvr, srtm2DVR] at h
        rw [lt_div_iff₀ hk2p] at h
        nlinarith
      have hpt_pos : ∀ t ∈ Set.Ioc 0 T, 0 < CT t - R1 * CREF t := by
        intro t ht
        have hsub_id : CT t - R1 * CREF t =
            K1 * ∫ s in (0 : ℝ)..t, CP s * (Real.exp (-k2p * (t - s)) - Real.exp (-k2R * (t - s))) := by
          have hd := hdiff_id t ⟨le_of_lt ht.1, ht.2⟩
          have hneg : (∫ s in (0 : ℝ)..t,
              CP s * (Real.exp (-k2p * (t - s)) - Real.exp (-k2R * (t - s)))) =
              -(∫ s in (0 : ℝ)..t,
                CP s * (Real.exp (-k2R * (t - s)) - Real.exp (-k2p * (t - s)))) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun s _ => ?_
            ring
          rw [hneg]
          linarith
        rw [hsub_id]
        refine mul_pos hK1 ?_
        refine intervalIntegral.integral_pos ht.1
          ((hCP.mono (Set.Icc_subset_Icc_right ht.2)).mul
            ((Continuous.continuousOn (by fun_prop)).sub (Continuous.continuousOn (by fun_prop))))
          (fun s hs => ?_)
          ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, ?_⟩
        · have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
          have hexp : Real.exp (-k2R * (t - s)) ≤ Real.exp (-k2p * (t - s)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_nonneg (le_of_lt (hCP_pos s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩))
            (sub_nonneg.mpr hexp)
        · have hts : 0 < t - t / 2 := by linarith [ht.1]
          have hexp : Real.exp (-k2R * (t - t / 2)) < Real.exp (-k2p * (t - t / 2)) :=
            Real.exp_lt_exp.mpr (by nlinarith)
          exact mul_pos (hCP_pos (t / 2) ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩)
            (sub_pos.mpr hexp)
      have hpt_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ CT t - R1 * CREF t := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · dsimp only [CT, CREF, oneTCM]; simp
        · exact le_of_lt (hpt_pos t ⟨hpos, ht.2⟩)
      have hint_pos : 0 < ∫ t in t1..t2, (CT t - R1 * CREF t) :=
        intervalIntegral.integral_pos ht12
          ((hCT_cont.mono hwin_sub).sub ((hCREF_cont.mono hwin_sub).const_mul R1))
          (fun x hx => hpt_nn x (hwin_sub ⟨le_of_lt hx.1, hx.2⟩))
          ⟨(t1 + t2) / 2, ⟨by linarith, by linarith⟩,
            hpt_pos ((t1 + t2) / 2) ⟨by linarith, by linarith⟩⟩
      rw [intervalIntegral.integral_sub hCT_wint (hCREF_wint.const_mul R1),
        intervalIntegral.integral_const_mul] at hint_pos
      unfold suvrWindow
      rw [lt_div_iff₀ hden_pos]
      linarith
  · -- Part 2C: Constant bolus exact ratio and `t → 0⁺` / `t → +∞` limits
    intro K1 K1R k2R k2p C0 hK1 hK1R hk2R hk2p hC0
    dsimp only
    set R1 : ℝ := K1 / K1R
    set dvr : ℝ := srtm2DVR R1 k2R k2p
    have hK1R_ne : K1R ≠ 0 := ne_of_gt hK1R
    have hk2R_ne : k2R ≠ 0 := ne_of_gt hk2R
    have hk2p_ne : k2p ≠ 0 := ne_of_gt hk2p
    have hC0_ne : C0 ≠ 0 := ne_of_gt hC0
    have hratio : ∀ t : ℝ, 0 < t →
        oneTCM K1 k2p (fun _ => C0) t / oneTCM K1R k2R (fun _ => C0) t =
          dvr * ((1 - Real.exp (-k2p * t)) / (1 - Real.exp (-k2R * t))) := by
      intro t ht
      rw [oneTCM_const_input K1 k2p C0 t hk2p, oneTCM_const_input K1R k2R C0 t hk2R]
      have hden_ne : 1 - Real.exp (-k2R * t) ≠ 0 := by
        have : Real.exp (-k2R * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        linarith
      dsimp only [dvr, srtm2DVR, R1]
      field_simp [hK1R_ne, hk2R_ne, hk2p_ne, hC0_ne, hden_ne]
    refine ⟨hratio, ?_, ?_⟩
    · -- Limit as `t → 0⁺` equals `R_1`
      have h1 := tendsto_one_sub_exp_div k2p
      have h2 := tendsto_one_sub_exp_div k2R
      have hdiv := (h1.div h2 hk2R_ne).const_mul dvr
      have hlim : dvr * (k2p / k2R) = R1 := by
        dsimp only [dvr, srtm2DVR]
        field_simp [hk2p_ne, hk2R_ne]
      rw [hlim] at hdiv
      refine hdiv.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
      have ht_ne : t ≠ 0 := ne_of_gt ht
      dsimp only [Pi.div_apply]
      rw [hratio t ht]
      congr 1
      field_simp [ht_ne]
    · -- Limit as `t → +∞` equals `DVR`
      have hexp_p : Filter.Tendsto (fun t : ℝ => Real.exp (-k2p * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      have hexp_R : Filter.Tendsto (fun t : ℝ => Real.exp (-k2R * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      have hq : Filter.Tendsto
          (fun t : ℝ => dvr * ((1 - Real.exp (-k2p * t)) / (1 - Real.exp (-k2R * t))))
          Filter.atTop (nhds (dvr * ((1 - 0) / (1 - 0)))) :=
        ((tendsto_const_nhds.sub hexp_p).div (tendsto_const_nhds.sub hexp_R) (by norm_num)).const_mul
          dvr
      have hlim : dvr * ((1 - (0 : ℝ)) / (1 - 0)) = dvr := by ring
      rw [hlim] at hq
      refine hq.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => (hratio t (by linarith)).symm⟩)

theorem solution_lrsc_noise_bias_and_eq7_audit :
    TargetLRSCNoiseBiasAndEq7Audit := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) OLS errors-in-variables attenuation bias
    intro s X0 eps eta dvr tau hdvr
    dsimp only
    intro hSXX hSee hmeps hmeta hXeps hXeta hepseta
    have hs_pos : (s.card : ℝ) ≠ 0 := by
      intro h0
      have hsc : s.card = 0 := Nat.cast_eq_zero.mp h0
      have hse : s = ∅ := Finset.card_eq_zero.mp hsc
      rw [hse] at hSXX
      simp at hSXX
    have hsum_eps : ∑ i ∈ s, eps i = 0 := by
      unfold finMean at hmeps
      exact (div_eq_zero_iff.mp hmeps).resolve_right hs_pos
    have hsum_eta : ∑ i ∈ s, eta i = 0 := by
      unfold finMean at hmeta
      exact (div_eq_zero_iff.mp hmeta).resolve_right hs_pos
    have hmX : finMean s (fun i => X0 i + eps i) = finMean s X0 := by
      unfold finMean
      rw [Finset.sum_add_distrib, hsum_eps, add_zero]
    have hmY : finMean s (fun i => dvr * X0 i + tau + eta i) = dvr * finMean s X0 + tau := by
      unfold finMean
      rw [Finset.sum_add_distrib, hsum_eta, add_zero, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      field_simp [hs_pos]
    have hnum : (∑ i ∈ s, ((X0 i + eps i) - finMean s (fun j => X0 j + eps j)) *
        ((dvr * X0 i + tau + eta i) - finMean s (fun j => dvr * X0 j + tau + eta j))) =
        dvr * ∑ i ∈ s, (X0 i - finMean s X0) ^ 2 := by
      rw [hmX, hmY]
      have hterm : ∀ i ∈ s,
          (X0 i + eps i - finMean s X0) * (dvr * X0 i + tau + eta i - (dvr * finMean s X0 + tau)) =
          dvr * (X0 i - finMean s X0) ^ 2 +
            (X0 i - finMean s X0) * eta i +
            dvr * ((X0 i - finMean s X0) * eps i) +
            eps i * eta i := fun i _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hXeta, hXeps, hepseta]
      ring
    have hden : (∑ i ∈ s, ((X0 i + eps i) - finMean s (fun j => X0 j + eps j)) ^ 2) =
        (∑ i ∈ s, (X0 i - finMean s X0) ^ 2) + (∑ i ∈ s, eps i ^ 2) := by
      rw [hmX]
      have hterm : ∀ i ∈ s,
          (X0 i + eps i - finMean s X0) ^ 2 =
          (X0 i - finMean s X0) ^ 2 + 2 * ((X0 i - finMean s X0) * eps i) + eps i ^ 2 :=
        fun i _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hXeps]
      ring
    have hsl : olsSlope s (fun i => X0 i + eps i) (fun i => dvr * X0 i + tau + eta i) =
        dvr * ((∑ i ∈ s, (X0 i - finMean s X0) ^ 2) /
          ((∑ i ∈ s, (X0 i - finMean s X0) ^ 2) + ∑ i ∈ s, eps i ^ 2)) := by
      unfold olsSlope
      rw [hnum, hden, mul_div_assoc]
    have htot_pos : 0 < (∑ i ∈ s, (X0 i - finMean s X0) ^ 2) + ∑ i ∈ s, eps i ^ 2 := by linarith
    refine ⟨hsl, ?_, ?_⟩
    · rw [hsl]
      have hfrac : (∑ i ∈ s, (X0 i - finMean s X0) ^ 2) /
          ((∑ i ∈ s, (X0 i - finMean s X0) ^ 2) + ∑ i ∈ s, eps i ^ 2) < 1 :=
        (div_lt_one htot_pos).mpr (by linarith)
      nlinarith
    · rw [hsl]
      have hdvr_ne : dvr ≠ 0 := ne_of_gt hdvr
      have htot_ne : (∑ i ∈ s, (X0 i - finMean s X0) ^ 2) + ∑ i ∈ s, eps i ^ 2 ≠ 0 :=
        ne_of_gt htot_pos
      field_simp [hdvr_ne, htot_ne]
      ring
  · -- (b) Printed Eq. (7) spatial attenuation bias vs symmetric Eq. (4)/S
    intro intCT XREF CT dvr delta alpha hCT hdvr halpha heq3
    dsimp only
    have hCT_ne : CT ≠ 0 := ne_of_gt hCT
    have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
    have hdvr_ne : dvr ≠ 0 := ne_of_gt hdvr
    refine ⟨?_, ?_, ?_⟩
    · rw [heq3]
      field_simp [hCT_ne, halpha_ne]
    · rw [heq3]
      field_simp [hCT_ne, halpha_ne]
    · intro hne heq
      apply hne
      have : (alpha - 1) * dvr = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hdvr_ne
      linarith
  · -- (c) Printed Eq. (7) reciprocal-noise upward Jensen bias
    intro Cbar sigma hsigma hlt
    have hCbar_pos : 0 < Cbar := lt_trans hsigma hlt
    have hCbar_ne : Cbar ≠ 0 := ne_of_gt hCbar_pos
    have hplus_ne : Cbar + sigma ≠ 0 := ne_of_gt (by linarith)
    have hminus_ne : Cbar - sigma ≠ 0 := ne_of_gt (by linarith)
    have hden_pos : 0 < 1 - (sigma / Cbar) ^ 2 := by
      have hratio : sigma / Cbar < 1 := (div_lt_one hCbar_pos).mpr hlt
      have hratio_pos : 0 < sigma / Cbar := div_pos hsigma hCbar_pos
      nlinarith
    have hden_ne : 1 - (sigma / Cbar) ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hsq_ne : Cbar ^ 2 - sigma ^ 2 ≠ 0 := by nlinarith
    have hid : (1 / 2 : ℝ) * (1 / (Cbar + sigma) + 1 / (Cbar - sigma)) =
        (1 / Cbar) * (1 / (1 - (sigma / Cbar) ^ 2)) := by
      have h1 : 1 - (sigma / Cbar) ^ 2 = (Cbar ^ 2 - sigma ^ 2) / Cbar ^ 2 := by
        field_simp [hCbar_ne]
      rw [h1]
      have h2 : 1 / (Cbar + sigma) + 1 / (Cbar - sigma) = 2 * Cbar / (Cbar ^ 2 - sigma ^ 2) := by
        field_simp [hplus_ne, hminus_ne, hsq_ne]
        ring
      rw [h2]
      field_simp [hCbar_ne, hsq_ne]
    refine ⟨hid, ?_⟩
    rw [hid]
    have hsq_pos : 0 < (sigma / Cbar) ^ 2 := sq_pos_of_pos (div_pos hsigma hCbar_pos)
    have hfac_gt : 1 < 1 / (1 - (sigma / Cbar) ^ 2) := (one_lt_div hden_pos).mpr (by linarith)
    have hinv_pos : 0 < 1 / Cbar := div_pos one_pos hCbar_pos
    nlinarith

theorem solution_table1_cohens_d_audit :
    TargetTable1CohensDAudit := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Universal sign law
    intro n1 n2 m1 s1 m2 s2 hn1 hn2 hs1 hs2
    have hn1' : (2 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1
    have hn2' : (2 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn2
    have hvp : 0 < (((n1 : ℝ) - 1) * s1 ^ 2 + ((n2 : ℝ) - 1) * s2 ^ 2) /
        ((n1 : ℝ) + (n2 : ℝ) - 2) :=
      div_pos (by nlinarith [sq_pos_of_pos hs1, sq_pos_of_pos hs2]) (by linarith)
    have hvt : 0 < (((n1 : ℝ) - 1) * s1 ^ 2 + ((n2 : ℝ) - 1) * s2 ^ 2 +
        ((n1 : ℝ) * (n2 : ℝ) / ((n1 : ℝ) + (n2 : ℝ))) * (m2 - m1) ^ 2) /
        ((n1 : ℝ) + (n2 : ℝ) - 1) := by
      have hterm : 0 ≤ ((n1 : ℝ) * (n2 : ℝ) / ((n1 : ℝ) + (n2 : ℝ))) * (m2 - m1) ^ 2 :=
        mul_nonneg (div_nonneg (by nlinarith) (by linarith)) (sq_nonneg _)
      exact div_pos (by nlinarith [sq_pos_of_pos hs1, sq_pos_of_pos hs2]) (by linarith)
    refine ⟨?_, ?_⟩
    · unfold cohenDPooled
      rw [div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hvp), sub_pos]
    · unfold cohenDTotal
      rw [div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hvt), sub_pos]
  · -- (b) Centrum semiovale `k_{2R}` sign inversion (`0.20 < d < 0.22` vs printed `-0.34`)
    dsimp only
    unfold cohenDPooled cohenDTotal
    set vp : ℝ := (((104 : ℕ) : ℝ) - 1) * (24 / 100 : ℝ) ^ 2 +
      (((16 : ℕ) : ℝ) - 1) * (22 / 100 : ℝ) ^ 2
    set vPool : ℝ := vp / (((104 : ℕ) : ℝ) + ((16 : ℕ) : ℝ) - 2)
    set vTot : ℝ := (vp + (((104 : ℕ) : ℝ) * ((16 : ℕ) : ℝ) /
      (((104 : ℕ) : ℝ) + ((16 : ℕ) : ℝ))) * (122 / 100 - 117 / 100 : ℝ) ^ 2) /
      (((104 : ℕ) : ℝ) + ((16 : ℕ) : ℝ) - 1)
    have hvPool_pos : 0 < vPool := by dsimp only [vPool, vp]; norm_num
    have hvTot_pos : 0 < vTot := by dsimp only [vTot, vp]; norm_num
    have hsPool_pos : 0 < Real.sqrt vPool := Real.sqrt_pos.mpr hvPool_pos
    have hsTot_pos : 0 < Real.sqrt vTot := Real.sqrt_pos.mpr hvTot_pos
    have hsPool_lt : Real.sqrt vPool < 25 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [vPool, vp]; norm_num
    have hsPool_gt : 23 / 100 < Real.sqrt vPool := by
      rw [Real.lt_sqrt (by norm_num)]
      dsimp only [vPool, vp]; norm_num
    have hsTot_lt : Real.sqrt vTot < 25 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [vTot, vp]; norm_num
    have hsTot_gt : 23 / 100 < Real.sqrt vTot := by
      rw [Real.lt_sqrt (by norm_num)]
      dsimp only [vTot, vp]; norm_num
    have h1 : (20 / 100 : ℝ) < (122 / 100 - 117 / 100) / Real.sqrt vPool := by
      rw [lt_div_iff₀ hsPool_pos]; linarith
    have h2 : (122 / 100 - 117 / 100 : ℝ) / Real.sqrt vPool < 22 / 100 := by
      rw [div_lt_iff₀ hsPool_pos]; linarith
    have h3 : (20 / 100 : ℝ) < (122 / 100 - 117 / 100) / Real.sqrt vTot := by
      rw [lt_div_iff₀ hsTot_pos]; linarith
    have h4 : (122 / 100 - 117 / 100 : ℝ) / Real.sqrt vTot < 22 / 100 := by
      rw [div_lt_iff₀ hsTot_pos]; linarith
    exact ⟨h1, h2, h3, h4, by norm_num, by linarith⟩
  · -- (c) Cerebellum `SUV_EP` 10× magnitude erratum (`-0.04 < d < -0.03` vs printed `-0.34`)
    dsimp only
    unfold cohenDPooled cohenDTotal
    set vp : ℝ := (((104 : ℕ) : ℝ) - 1) * (59 / 100 : ℝ) ^ 2 +
      (((16 : ℕ) : ℝ) - 1) * (82 / 100 : ℝ) ^ 2
    set vPool : ℝ := vp / (((104 : ℕ) : ℝ) + ((16 : ℕ) : ℝ) - 2)
    set vTot : ℝ := (vp + (((104 : ℕ) : ℝ) * ((16 : ℕ) : ℝ) /
      (((104 : ℕ) : ℝ) + ((16 : ℕ) : ℝ))) * (319 / 100 - 321 / 100 : ℝ) ^ 2) /
      (((104 : ℕ) : ℝ) + ((16 : ℕ) : ℝ) - 1)
    have hvPool_pos : 0 < vPool := by dsimp only [vPool, vp]; norm_num
    have hvTot_pos : 0 < vTot := by dsimp only [vTot, vp]; norm_num
    have hsPool_pos : 0 < Real.sqrt vPool := Real.sqrt_pos.mpr hvPool_pos
    have hsTot_pos : 0 < Real.sqrt vTot := Real.sqrt_pos.mpr hvTot_pos
    have hsPool_lt : Real.sqrt vPool < 64 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [vPool, vp]; norm_num
    have hsPool_gt : 61 / 100 < Real.sqrt vPool := by
      rw [Real.lt_sqrt (by norm_num)]
      dsimp only [vPool, vp]; norm_num
    have hsTot_lt : Real.sqrt vTot < 64 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [vTot, vp]; norm_num
    have hsTot_gt : 61 / 100 < Real.sqrt vTot := by
      rw [Real.lt_sqrt (by norm_num)]
      dsimp only [vTot, vp]; norm_num
    have h1 : (-4 / 100 : ℝ) < (319 / 100 - 321 / 100) / Real.sqrt vPool := by
      rw [lt_div_iff₀ hsPool_pos]; linarith
    have h2 : (319 / 100 - 321 / 100 : ℝ) / Real.sqrt vPool < -3 / 100 := by
      rw [div_lt_iff₀ hsPool_pos]; linarith
    have h3 : (-4 / 100 : ℝ) < (319 / 100 - 321 / 100) / Real.sqrt vTot := by
      rw [lt_div_iff₀ hsTot_pos]; linarith
    have h4 : (319 / 100 - 321 / 100 : ℝ) / Real.sqrt vTot < -3 / 100 := by
      rw [div_lt_iff₀ hsTot_pos]; linarith
    have h10 : 10 * |(319 / 100 - 321 / 100 : ℝ) / Real.sqrt vPool| < |-34 / 100| := by
      have hneg : (319 / 100 - 321 / 100 : ℝ) / Real.sqrt vPool < 0 := by linarith
      rw [abs_of_neg hneg]
      have h1_tight : (-33 / 1000 : ℝ) < (319 / 100 - 321 / 100) / Real.sqrt vPool := by
        rw [lt_div_iff₀ hsPool_pos]; linarith
      have h34 : (|-34 / 100| : ℝ) = 34 / 100 := by norm_num
      rw [h34]
      linarith
    exact ⟨h1, h2, h3, h4, h10⟩

end BioProblems.Proofs.AlzheimerTauPETDualReferenceKinetics
