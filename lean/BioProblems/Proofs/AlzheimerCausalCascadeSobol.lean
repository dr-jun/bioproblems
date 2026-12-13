import BioProblems.Statements.AlzheimerCausalCascadeSobol

/-!
# Verified Proofs for Data-Driven Alzheimer's Causal Cascade & Sobol Eq. (12) Erratum

Machine-checked Lean 4 proofs for Zheng H, Petrella JR, Doraiswamy PM, Lin G & Hao W (2022),
*npj Digital Medicine* 5:137 (`PMC9458727`):
1. `solution_sigmoid_ode_and_abeta_logistic_cascade`
2. `solution_table1_cognitive_riccati_blowup_audit`
3. `solution_sobol_second_order_erratum_audit`
-/

namespace BioProblems.Proofs.AlzheimerCausalCascadeSobol

open BioProblems.Statements.AlzheimerCausalCascadeSobol

theorem solution_sigmoid_ode_and_abeta_logistic_cascade : TargetSigmoidODEAndAbetaLogisticCascade := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d s ha
    unfold adniSigmoid
    have hlin : HasDerivAt (fun x : ℝ => -b * (x - c)) (-b) s := by
      have h1 : HasDerivAt (fun x : ℝ => x - c) 1 s := (hasDerivAt_id' s).sub_const c
      simpa using h1.const_mul (-b)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-b * (x - c)))
        (Real.exp (-b * (s - c)) * (-b)) s := hlin.exp
    have hden_pos : 0 < 1 + Real.exp (-b * (s - c)) := by
      linarith [Real.exp_pos (-b * (s - c))]
    have hden_ne : 1 + Real.exp (-b * (s - c)) ≠ 0 := ne_of_gt hden_pos
    have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-b * (x - c)))⁻¹)
        (-(Real.exp (-b * (s - c)) * (-b)) / (1 + Real.exp (-b * (s - c))) ^ 2) s :=
      (hexp.const_add 1).inv hden_ne
    have hmul := (hinv.const_mul a).add_const d
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hval :
        a * (-(Real.exp (-b * (s - c)) * -b) / (1 + Real.exp (-b * (s - c))) ^ 2) =
        -(b * d * (a + d) / a) +
          b * (a + 2 * d) / a * (a * (1 + Real.exp (-b * (s - c)))⁻¹ + d) -
          b / a * (a * (1 + Real.exp (-b * (s - c)))⁻¹ + d) ^ 2 := by
      field_simp [ha_ne, hden_ne]
      ring
    exact hmul.congr_deriv hval
  · intro wA1 wA2 s0 y0 hw1 hw2 hy0 hyK
    set K : ℝ := -wA1 / wA2
    have hK_pos : 0 < K := by
      dsimp only [K]
      exact div_pos_of_neg_of_neg (by linarith) hw2
    set α : ℝ := K / y0 - 1
    have hα_pos : 0 < α := by
      dsimp only [α]
      have h1 : 1 < K / y0 := (one_lt_div hy0).mpr hyK
      linarith
    have hden_pos : ∀ s : ℝ, 0 < 1 + α * Real.exp (-wA1 * (s - s0)) := by
      intro s
      have he : 0 < α * Real.exp (-wA1 * (s - s0)) := mul_pos hα_pos (Real.exp_pos _)
      linarith
    have hinit : abetaLogistic wA1 wA2 s0 y0 s0 = y0 := by
      unfold abetaLogistic
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      have hK_ne : K ≠ 0 := ne_of_gt hK_pos
      have hy0_ne : y0 ≠ 0 := ne_of_gt hy0
      change K / (1 + (K / y0 - 1)) = y0
      field_simp [hy0_ne, hK_ne]
      ring
    have hderiv_bounds : ∀ s : ℝ,
        0 < abetaLogistic wA1 wA2 s0 y0 s ∧
        abetaLogistic wA1 wA2 s0 y0 s < K ∧
        HasDerivAt (abetaLogistic wA1 wA2 s0 y0)
          (wA1 * abetaLogistic wA1 wA2 s0 y0 s + wA2 * (abetaLogistic wA1 wA2 s0 y0 s) ^ 2) s := by
      intro s
      have hd_pos := hden_pos s
      have hd_ne : 1 + α * Real.exp (-wA1 * (s - s0)) ≠ 0 := ne_of_gt hd_pos
      have he_pos : 0 < α * Real.exp (-wA1 * (s - s0)) := mul_pos hα_pos (Real.exp_pos _)
      refine ⟨?_, ?_, ?_⟩
      · exact div_pos hK_pos hd_pos
      · change K / (1 + α * Real.exp (-wA1 * (s - s0))) < K
        rw [div_lt_iff₀ hd_pos]
        nlinarith
      · have hfn : abetaLogistic wA1 wA2 s0 y0 =
            fun x => K * (1 + α * Real.exp (-wA1 * (x - s0)))⁻¹ := by
          funext x
          unfold abetaLogistic
          rw [div_eq_mul_inv]
        rw [hfn]
        have hlin : HasDerivAt (fun x : ℝ => -wA1 * (x - s0)) (-wA1) s := by
          have h1 : HasDerivAt (fun x : ℝ => x - s0) 1 s := (hasDerivAt_id' s).sub_const s0
          simpa using h1.const_mul (-wA1)
        have hexp : HasDerivAt (fun x : ℝ => α * Real.exp (-wA1 * (x - s0)))
            (α * (Real.exp (-wA1 * (s - s0)) * (-wA1))) s := hlin.exp.const_mul α
        have hinv : HasDerivAt (fun x : ℝ => (1 + α * Real.exp (-wA1 * (x - s0)))⁻¹)
            (-(α * (Real.exp (-wA1 * (s - s0)) * (-wA1))) /
              (1 + α * Real.exp (-wA1 * (s - s0))) ^ 2) s :=
          (hexp.const_add 1).inv hd_ne
        have hmul := hinv.const_mul K
        have hw2_ne : wA2 ≠ 0 := ne_of_gt (by linarith : 0 < -wA2) |> fun h => by
          intro h0; exact h (by simp [h0])
        have hval :
            K * (-(α * (Real.exp (-wA1 * (s - s0)) * -wA1)) /
              (1 + α * Real.exp (-wA1 * (s - s0))) ^ 2) =
            wA1 * (K * (1 + α * Real.exp (-wA1 * (s - s0)))⁻¹) +
              wA2 * (K * (1 + α * Real.exp (-wA1 * (s - s0)))⁻¹) ^ 2 := by
          dsimp only [K]
          field_simp [hw2_ne, hd_ne]
          ring
        exact hmul.congr_deriv hval
    have hstrict : StrictMono (abetaLogistic wA1 wA2 s0 y0) := by
      intro s1 s2 hlt
      change K / (1 + α * Real.exp (-wA1 * (s1 - s0))) < K / (1 + α * Real.exp (-wA1 * (s2 - s0)))
      have hd1 := hden_pos s1
      have hd2 := hden_pos s2
      rw [div_lt_div_iff₀ hd1 hd2]
      have hexp_lt : Real.exp (-wA1 * (s2 - s0)) < Real.exp (-wA1 * (s1 - s0)) := by
        apply Real.exp_lt_exp.mpr
        nlinarith
      nlinarith [mul_pos hK_pos hα_pos]
    have htend : Filter.Tendsto (abetaLogistic wA1 wA2 s0 y0) Filter.atTop (nhds K) := by
      have hlin : Filter.Tendsto (fun s : ℝ => -wA1 * (s - s0)) Filter.atTop Filter.atBot := by
        have hsub : Filter.Tendsto (fun s : ℝ => s - s0) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-s0) Filter.tendsto_id
        exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hw1) hsub
      have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (-wA1 * (s - s0))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hden : Filter.Tendsto (fun s : ℝ => 1 + α * Real.exp (-wA1 * (s - s0)))
          Filter.atTop (nhds (1 + α * 0)) :=
        (hexp.const_mul α).const_add 1
      have hden1 : Filter.Tendsto (fun s : ℝ => 1 + α * Real.exp (-wA1 * (s - s0)))
          Filter.atTop (nhds 1) := by simpa using hden
      have hdiv : Filter.Tendsto (fun s : ℝ => K / (1 + α * Real.exp (-wA1 * (s - s0))))
          Filter.atTop (nhds (K / 1)) :=
        Filter.Tendsto.div tendsto_const_nhds hden1 (by norm_num : (1 : ℝ) ≠ 0)
      rw [div_one] at hdiv
      exact hdiv
    exact ⟨hinit, hderiv_bounds, hstrict, htend⟩
  · intro lam d0 d1 d2 d3 e10 e21 e32
    unfold cascadeLowerTriMat
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply]
    ring

private lemma tendsto_tan_pi_div_two_left :
    Filter.Tendsto Real.tan (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop := by
  have hcos_tend :
      Filter.Tendsto Real.cos (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc := (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto
      rw [Real.cos_pi_div_two] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈
          nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) := by
        have hopen : Set.Ioi (-(Real.pi / 2)) ∈ nhds (Real.pi / 2) :=
          isOpen_Ioi.mem_nhds (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])
        have h1 : Set.Ioi (-(Real.pi / 2)) ∈ nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) :=
          nhdsWithin_le_nhds hopen
        have h2 : Set.Iio (Real.pi / 2) ∈ nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) :=
          self_mem_nhdsWithin
        exact Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun x hx => ⟨hx.1, hx.2⟩)
      exact Filter.mem_of_superset hmem (fun x hx => Real.cos_pos_of_mem_Ioo hx)
  have hinv : Filter.Tendsto (fun x : ℝ => (Real.cos x)⁻¹)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_tend
  have hsin : Filter.Tendsto Real.sin
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 1) := by
    have hs := (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto
    rw [Real.sin_pi_div_two] at hs
    exact hs.mono_left nhdsWithin_le_nhds
  have hprod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsin hinv
  have htan : (fun x : ℝ => Real.sin x * (Real.cos x)⁻¹) = Real.tan := by
    funext x
    rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  rwa [htan] at hprod

theorem solution_table1_cognitive_riccati_blowup_audit : TargetTable1CognitiveRiccatiBlowupAudit := by
  refine ⟨?_, ?_⟩
  · intro a b c ha hc
    dsimp only
    set D : ℝ := b ^ 2 - 4 * a * c
    have hD_pos : 0 < D := by
      dsimp only [D]
      nlinarith
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
    have hsqrt_gt : |b| < Real.sqrt D := by
      have h1 : |b| ^ 2 < Real.sqrt D ^ 2 := by
        rw [sq_abs, hsqD]
        dsimp only [D]
        nlinarith
      have hb_nn : 0 ≤ |b| := abs_nonneg b
      have hs_nn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      nlinarith
    have hnum_neg : -b - Real.sqrt D < 0 := by
      have hle : -b ≤ |b| := neg_le_abs b
      linarith
    have ha_ne : a ≠ 0 := ne_of_lt ha
    set Cstar : ℝ := (-b - Real.sqrt D) / (2 * a)
    have hCstar_pos : 0 < Cstar := by
      dsimp only [Cstar]
      exact div_pos_of_neg_of_neg hnum_neg (by linarith)
    have hroot : cogQuadRHS a b c Cstar = 0 := by
      unfold cogQuadRHS
      dsimp only [Cstar]
      field_simp [ha_ne]
      have hsq : Real.sqrt D ^ 2 = b ^ 2 - 4 * a * c := hsqD
      nlinarith
    have huniq : ∀ C : ℝ, 0 < C → cogQuadRHS a b c C = 0 → C = Cstar := by
      intro C hC h0
      unfold cogQuadRHS at h0
      have hsq_eq : (2 * a * C + b) ^ 2 = Real.sqrt D ^ 2 := by
        rw [hsqD]
        dsimp only [D]
        nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exfalso
        have h1 : 2 * a * C = Real.sqrt D - b := by linarith
        have h2 : 0 < Real.sqrt D - b := by
          have hle : b ≤ |b| := le_abs_self b
          linarith
        nlinarith
      · dsimp only [Cstar]
        field_simp [ha_ne]
        linarith
    have hderiv_neg : 2 * a * Cstar + b < 0 := by
      have hval : 2 * a * Cstar + b = -Real.sqrt D := by
        dsimp only [Cstar]
        field_simp [ha_ne]
        ring
      rw [hval]
      linarith [Real.sqrt_pos.mpr hD_pos]
    exact ⟨hCstar_pos, hroot, huniq, hderiv_neg⟩
  · intro a b c ha hdisc
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hgap : 0 < 4 * a * c - b ^ 2 := by linarith
    set ω : ℝ := Real.sqrt (4 * a * c - b ^ 2) / 2
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hgap) (by norm_num)
    have hω_sq : 4 * ω ^ 2 = 4 * a * c - b ^ 2 := by
      dsimp only [ω]
      have hsq := Real.sq_sqrt (le_of_lt hgap)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro C
      have hmin_pos : 0 < c - b ^ 2 / (4 * a) := by
        have h4a : 0 < 4 * a := by linarith
        rw [sub_pos, div_lt_iff₀ h4a]
        linarith
      have hge : c - b ^ 2 / (4 * a) ≤ cogQuadRHS a b c C := by
        unfold cogQuadRHS
        have hcomp : cogQuadRHS a b c C - (c - b ^ 2 / (4 * a)) =
            a * (C + b / (2 * a)) ^ 2 := by
          unfold cogQuadRHS
          field_simp [ha_ne]
          ring
        have hnn : 0 ≤ a * (C + b / (2 * a)) ^ 2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
        unfold cogQuadRHS at hcomp
        linarith
      exact ⟨hmin_pos, hge⟩
    · intro sStar s
      dsimp only
      intro hlow hhigh
      unfold riccatiTanSol
      dsimp only
      have hcos_ne : Real.cos (ω * (s - sStar)) ≠ 0 :=
        ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨hlow, hhigh⟩)
      have hlin : HasDerivAt (fun x : ℝ => ω * (x - sStar)) ω s := by
        have h1 : HasDerivAt (fun x : ℝ => x - sStar) 1 s := (hasDerivAt_id' s).sub_const sStar
        simpa using h1.const_mul ω
      have htan : HasDerivAt (fun x : ℝ => Real.tan (ω * (x - sStar)))
          ((1 / Real.cos (ω * (s - sStar)) ^ 2) * ω) s :=
        HasDerivAt.comp s (Real.hasDerivAt_tan hcos_ne) hlin
      have htot := (htan.const_mul (ω / a)).const_add (-b / (2 * a))
      have hsec2 : 1 / Real.cos (ω * (s - sStar)) ^ 2 = 1 + Real.tan (ω * (s - sStar)) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hpy := Real.sin_sq_add_cos_sq (ω * (s - sStar))
        field_simp [hcos_ne]
        linarith
      have hval :
          ω / a * (1 / Real.cos (ω * (s - sStar)) ^ 2 * ω) =
          cogQuadRHS a b c (-b / (2 * a) + ω / a * Real.tan (ω * (s - sStar))) := by
        rw [hsec2]
        unfold cogQuadRHS
        field_simp [ha_ne]
        nlinarith [hω_sq]
      exact htot.congr_deriv hval
    · intro sStar
      set sBlow : ℝ := sStar + Real.pi / (2 * ω)
      have harg : Filter.Tendsto (fun s : ℝ => ω * (s - sStar))
          (nhdsWithin sBlow (Set.Iio sBlow))
          (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun s : ℝ => ω * (s - sStar)) :=
            continuous_const.mul (continuous_id.sub continuous_const)
          have hlim : ω * (sBlow - sStar) = Real.pi / 2 := by
            dsimp only [sBlow]
            have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
            field_simp [hω_ne]
            ring
          have ht := hcont.continuousAt (x := sBlow) |>.tendsto
          rw [hlim] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        · refine Filter.mem_of_superset self_mem_nhdsWithin ?_
          intro s hs
          change s < sStar + Real.pi / (2 * ω) at hs
          change ω * (s - sStar) < Real.pi / 2
          have h1 : s - sStar < Real.pi / (2 * ω) := by linarith
          have h2 := mul_lt_mul_of_pos_left h1 hω_pos
          have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
          have h3 : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω_ne]
          linarith
      have htan_top : Filter.Tendsto (fun s : ℝ => Real.tan (ω * (s - sStar)))
          (nhdsWithin sBlow (Set.Iio sBlow)) Filter.atTop :=
        tendsto_tan_pi_div_two_left.comp harg
      have hscale : Filter.Tendsto (fun s : ℝ => (ω / a) * Real.tan (ω * (s - sStar)))
          (nhdsWithin sBlow (Set.Iio sBlow)) Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (div_pos hω_pos ha) htan_top
      have hshift : Filter.Tendsto (fun s : ℝ => -b / (2 * a) + (ω / a) * Real.tan (ω * (s - sStar)))
          (nhdsWithin sBlow (Set.Iio sBlow)) Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ (-b / (2 * a)) hscale
      have hfn : (fun s : ℝ => -b / (2 * a) + (ω / a) * Real.tan (ω * (s - sStar))) =
          riccatiTanSol a b c sStar := rfl
      rwa [hfn] at hshift

theorem solution_sobol_second_order_erratum_audit : TargetSobolSecondOrderErratumAudit := by
  refine ⟨?_, ?_⟩
  · intro Vm Vn Vint Vrem hVm hVn hVint hVrem
    dsimp only
    set V : ℝ := Vm + Vn + Vint + Vrem
    intro hV
    have hV_ne : V ≠ 0 := ne_of_gt hV
    have hpure : sobolPureInteraction Vm Vn Vint V = Vint / V := by
      unfold sobolPureInteraction sobolJoint sobolFirst
      field_simp [hV_ne]
      ring
    have htot : sobolTotal (Vn + Vrem) V = (Vm + Vint) / V := by
      unfold sobolTotal
      dsimp only [V] at hV_ne ⊢
      field_simp [hV_ne]
      ring
    refine ⟨?_, hpure, ?_, ?_, htot, ?_, ?_, ?_, ?_⟩
    · rw [hpure]
      exact div_nonneg hVint (le_of_lt hV)
    · unfold sobolJoint sobolFirst
      rw [hpure]
      field_simp [hV_ne]
    · unfold sobolJoint
      rw [div_le_one hV]
      dsimp only [V]
      linarith
    · rw [htot]
      unfold sobolFirst
      rw [div_le_div_iff_of_pos_right hV]
      linarith
    · rw [htot, div_le_one hV]
      dsimp only [V]
      linarith
    · unfold sobolPaperEq12 sobolJoint sobolFirst
      rw [hpure]
      field_simp [hV_ne]
      ring
    · intro hpos
      unfold sobolPaperEq12 sobolJoint sobolFirst
      have hadd : 0 < Vm / V + Vn / V := by
        rw [← add_div]
        exact div_pos hpos hV
      linarith
  · dsimp only
    simp only [sobolPaperEq12, sobolPureInteraction, sobolJoint, sobolFirst]
    norm_num

end BioProblems.Proofs.AlzheimerCausalCascadeSobol
