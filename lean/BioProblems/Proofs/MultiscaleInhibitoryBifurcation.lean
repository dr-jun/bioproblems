import BioProblems.Statements.MultiscaleInhibitoryBifurcation

/-!
# Proofs for Multi-Scale Model of an Inhibitory Network Shows Optimal Properties Near Bifurcation

Complete machine-checked Lean 4 proofs for Christopher L. Buckley and Thomas Nowotny (2011),
*Physical Review Letters* 106(23): 238109
(DOI:10.1103/PhysRevLett.106.238109, PMC3276847, PMID:21770552).
-/

namespace BioProblems.MultiscaleInhibitoryBifurcation

/-! ## Theorem 1: Conductance-based synapse reduction & Errata #1–#2 -/

private lemma exp_sub_one_div_strictMono :
    StrictMonoOn (fun x : ℝ => (Real.exp x - 1) / x) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (((Real.continuous_exp.sub continuous_const).continuousAt).div
      continuous_id.continuousAt (ne_of_gt hx)).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hxpos : 0 < x := hx
    have hd : HasDerivAt (fun t : ℝ => (Real.exp t - 1) / t)
        ((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) x := by
      have h := ((Real.hasDerivAt_exp x).sub_const 1).fun_div (hasDerivAt_id' x) (ne_of_gt hxpos)
      exact h
    rw [hd.deriv]
    have hlt : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (ne_of_lt (neg_lt_zero.mpr hxpos))
    have hmul : (1 - x) * Real.exp x < 1 := by
      have h1 := mul_lt_mul_of_pos_right hlt (Real.exp_pos x)
      rw [Real.exp_neg, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos x))] at h1
      linarith
    have hnum : 0 < Real.exp x * x - (Real.exp x - 1) * 1 := by linarith
    exact div_pos hnum (sq_pos_of_pos hxpos)

private lemma one_sub_exp_neg_div_strictAnti :
    StrictAntiOn (fun x : ℝ => (1 - Real.exp (-x)) / x) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt.div
      continuous_id.continuousAt (ne_of_gt hx)).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hxpos : 0 < x := hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hd : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) / t)
        (((0 - Real.exp (-x) * (-1)) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hexp).div (hasDerivAt_id x) (ne_of_gt hxpos)
    rw [hd.deriv]
    have hlt : x + 1 < Real.exp x := Real.add_one_lt_exp (ne_of_gt hxpos)
    have hmul : (1 + x) * Real.exp (-x) < 1 := by
      have h1 := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-x))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      linarith
    have hnum : (0 - Real.exp (-x) * (-1)) * x - (1 - Real.exp (-x)) * 1 < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hxpos)

theorem solution_conductance_synapse_reduction_and_errata :
    StatementConductanceSynapseReductionAndErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro alpha beta tr F ha hb htr hF hltT
    dsimp only
    set T : ℝ := 1 / F
    have hTpos : 0 < T := div_pos one_pos hF
    have hxpos : 0 < beta * tr := mul_pos hb htr
    have hypos : 0 < beta / F := div_pos hb hF
    have hxy : beta * tr < beta / F := by
      have h1 : beta * tr < beta * (1 / F) := mul_lt_mul_of_pos_left hltT hb
      rw [mul_one_div] at h1
      exact h1
    have hBT : beta * T = beta / F := by dsimp only [T]; rw [mul_one_div]
    have hex_gt1 : 1 < Real.exp (beta * tr) := Real.one_lt_exp_iff.mpr hxpos
    have hey_gt1 : 1 < Real.exp (beta / F) := Real.one_lt_exp_iff.mpr hypos
    have hexn_lt1 : Real.exp (-(beta * tr)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos)
    have heyn_lt1 : Real.exp (-(beta / F)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hypos)
    have hsMin_pos : 0 < synapsePeriodicMin alpha beta tr F := by
      unfold synapsePeriodicMin
      have h1 : 0 < alpha / beta := div_pos ha hb
      have h2 : 0 < Real.exp (beta * tr) - 1 := by linarith
      have h3 : 0 < Real.exp (beta / F) - 1 := by linarith
      positivity
    have hsMin_lt : synapsePeriodicMin alpha beta tr F < synapseSteadyExact alpha beta tr F := by
      have hmono := exp_sub_one_div_strictMono hxpos hypos hxy
      have h1 : (Real.exp (beta * tr) - 1) / (Real.exp (beta / F) - 1) < (beta * tr) / (beta / F) := by
        rw [div_lt_div_iff₀ (by linarith) hypos]
        have h2 := (div_lt_div_iff₀ hxpos hypos).mp hmono
        nlinarith
      unfold synapsePeriodicMin synapseSteadyExact
      have hmul := mul_lt_mul_of_pos_left h1 (div_pos ha hb)
      have hrhs : (alpha / beta) * ((beta * tr) / (beta / F)) = alpha * tr * F / beta := by
        field_simp [ne_of_gt hb, ne_of_gt hF]
      rw [hrhs] at hmul
      simpa [mul_div_assoc] using hmul
    have hsEq_lt : synapseSteadyExact alpha beta tr F < synapsePeriodicMax alpha beta tr F := by
      have hanti := one_sub_exp_neg_div_strictAnti hxpos hypos hxy
      have h1 : (beta * tr) / (beta / F) <
          (1 - Real.exp (-(beta * tr))) / (1 - Real.exp (-(beta / F))) := by
        rw [div_lt_div_iff₀ hypos (by linarith)]
        have h2 := (div_lt_div_iff₀ hypos hxpos).mp hanti
        nlinarith
      unfold synapsePeriodicMax synapseSteadyExact
      have hmul := mul_lt_mul_of_pos_left h1 (div_pos ha hb)
      have hlhs : (alpha / beta) * ((beta * tr) / (beta / F)) = alpha * tr * F / beta := by
        field_simp [ne_of_gt hb, ne_of_gt hF]
      rw [hlhs] at hmul
      simpa [mul_div_assoc] using hmul
    have hrise : synapseRiseSol alpha beta (synapsePeriodicMin alpha beta tr F) tr =
        synapsePeriodicMax alpha beta tr F := by
      unfold synapseRiseSol synapsePeriodicMin synapsePeriodicMax
      have hexp1 : Real.exp (-(beta * tr)) = (Real.exp (beta * tr))⁻¹ := Real.exp_neg (beta * tr)
      have hexp2 : Real.exp (-(beta / F)) = (Real.exp (beta / F))⁻¹ := Real.exp_neg (beta / F)
      rw [hexp1, hexp2]
      have hne1 : Real.exp (beta * tr) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne2 : Real.exp (beta / F) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne3 : Real.exp (beta / F) - 1 ≠ 0 := by linarith
      have hne4 : 1 - (Real.exp (beta / F))⁻¹ ≠ 0 := by
        intro h0
        have : (Real.exp (beta / F))⁻¹ = 1 := by linarith
        have : Real.exp (beta / F) = 1 := inv_eq_one.mp this
        linarith
      field_simp [ne_of_gt hb, hne1, hne2, hne3, hne4]
      ring
    have hdecay : synapseDecaySol beta tr (synapsePeriodicMax alpha beta tr F) T =
        synapsePeriodicMin alpha beta tr F := by
      unfold synapseDecaySol synapsePeriodicMax synapsePeriodicMin
      have hexp_sub : Real.exp (-(beta * (T - tr))) =
          Real.exp (beta * tr) / Real.exp (beta / F) := by
        rw [show -(beta * (T - tr)) = beta * tr - beta / F by rw [← hBT]; ring, Real.exp_sub]
      have hexp1 : Real.exp (-(beta * tr)) = (Real.exp (beta * tr))⁻¹ := Real.exp_neg (beta * tr)
      have hexp2 : Real.exp (-(beta / F)) = (Real.exp (beta / F))⁻¹ := Real.exp_neg (beta / F)
      rw [hexp_sub, hexp1, hexp2]
      have hne1 : Real.exp (beta * tr) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne2 : Real.exp (beta / F) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne3 : Real.exp (beta / F) - 1 ≠ 0 := by linarith
      have hne4 : 1 - (Real.exp (beta / F))⁻¹ ≠ 0 := by
        intro h0
        have : (Real.exp (beta / F))⁻¹ = 1 := by linarith
        have : Real.exp (beta / F) = 1 := inv_eq_one.mp this
        linarith
      field_simp [ne_of_gt hb, hne1, hne2, hne3, hne4]
    have hint : (1 / T) *
        ((∫ t in (0 : ℝ)..tr, synapseRiseSol alpha beta (synapsePeriodicMin alpha beta tr F) t) +
         (∫ t in tr..T, synapseDecaySol beta tr (synapsePeriodicMax alpha beta tr F) t)) =
        synapseSteadyExact alpha beta tr F := by
      set sMin := synapsePeriodicMin alpha beta tr F
      set sMax := synapsePeriodicMax alpha beta tr F
      have hd1 : ∀ t ∈ Set.uIcc (0 : ℝ) tr,
          HasDerivAt (fun x => (alpha / beta) * x + ((alpha / beta - sMin) / beta) * Real.exp (-(beta * x)))
            (synapseRiseSol alpha beta sMin t) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ => -(beta * x)) (-beta) t := by
          have hfun : (fun x : ℝ => -(beta * x)) = fun x => (-beta) * x := by funext x; ring
          rw [hfun]
          simpa using (hasDerivAt_id t).const_mul (-beta)
        have hex : HasDerivAt (fun x : ℝ => Real.exp (-(beta * x))) (Real.exp (-(beta * t)) * (-beta)) t :=
          hlin.exp
        have h1 : HasDerivAt (fun x : ℝ => (alpha / beta) * x) (alpha / beta) t := by
          simpa using (hasDerivAt_id t).const_mul (alpha / beta)
        have h2 := h1.add (hex.const_mul ((alpha / beta - sMin) / beta))
        have hval : alpha / beta + (alpha / beta - sMin) / beta * (Real.exp (-(beta * t)) * -beta) =
            synapseRiseSol alpha beta sMin t := by
          unfold synapseRiseSol; field_simp [ne_of_gt hb]; ring
        rwa [hval] at h2
      have hcont1 : Continuous (fun t => synapseRiseSol alpha beta sMin t) := by
        unfold synapseRiseSol; fun_prop
      have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        (hcont1.intervalIntegrable 0 tr)
      have hd2 : ∀ t ∈ Set.uIcc tr T,
          HasDerivAt (fun x => -(sMax / beta) * Real.exp (-(beta * (x - tr))))
            (synapseDecaySol beta tr sMax t) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ => -(beta * (x - tr))) (-beta) t := by
          have hfun : (fun x : ℝ => -(beta * (x - tr))) = fun x => (-beta) * (x - tr) := by
            funext x; ring
          rw [hfun]
          simpa using ((hasDerivAt_id t).sub_const tr).const_mul (-beta)
        have hex : HasDerivAt (fun x : ℝ => Real.exp (-(beta * (x - tr))))
            (Real.exp (-(beta * (t - tr))) * (-beta)) t :=
          hlin.exp
        have h2 := hex.const_mul (-(sMax / beta))
        have hval : -(sMax / beta) * (Real.exp (-(beta * (t - tr))) * -beta) =
            synapseDecaySol beta tr sMax t := by
          unfold synapseDecaySol; field_simp [ne_of_gt hb]
        rwa [hval] at h2
      have hcont2 : Continuous (fun t => synapseDecaySol beta tr sMax t) := by
        unfold synapseDecaySol; fun_prop
      have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (hcont2.intervalIntegrable tr T)
      rw [hint1, hint2]
      have hrise_eq : sMin * Real.exp (-(beta * tr)) + (alpha / beta) * (1 - Real.exp (-(beta * tr))) = sMax :=
        hrise
      have hdecay_eq : sMax * Real.exp (-(beta * (T - tr))) = sMin := hdecay
      have hsum :
          ((alpha / beta) * tr + ((alpha / beta - sMin) / beta) * Real.exp (-(beta * tr)) -
            ((alpha / beta) * 0 + ((alpha / beta - sMin) / beta) * Real.exp (-(beta * 0)))) +
          (-(sMax / beta) * Real.exp (-(beta * (T - tr))) -
            (-(sMax / beta) * Real.exp (-(beta * (tr - tr))))) = (alpha / beta) * tr := by
        simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, mul_one]
        have h1 : (alpha / beta - sMin) * Real.exp (-(beta * tr)) = alpha / beta - sMax := by
          linarith
        have h1' : (alpha - beta * sMin) * Real.exp (-(beta * tr)) = alpha - beta * sMax := by
          have := congrArg (beta * ·) h1
          field_simp [ne_of_gt hb] at this
          linarith
        have h2 : sMax * Real.exp (-(beta * (T - tr))) = sMin := hdecay_eq
        field_simp [ne_of_gt hb]
        nlinarith [h1', h2]
      rw [hsum]
      unfold synapseSteadyExact
      dsimp only [T]
      field_simp [ne_of_gt hb, ne_of_gt hF]
    have hrip : synapsePeriodicMax alpha beta tr F - synapsePeriodicMin alpha beta tr F =
        (alpha / beta) * ((Real.exp (beta * tr) - 1) * (Real.exp (beta * (T - tr)) - 1)) /
          (Real.exp (beta * T) - 1) := by
      unfold synapsePeriodicMax synapsePeriodicMin
      rw [hBT]
      have hexp1 : Real.exp (-(beta * tr)) = (Real.exp (beta * tr))⁻¹ := Real.exp_neg (beta * tr)
      have hexp2 : Real.exp (-(beta / F)) = (Real.exp (beta / F))⁻¹ := Real.exp_neg (beta / F)
      have hexp3 : Real.exp (beta * (T - tr)) = Real.exp (beta / F) / Real.exp (beta * tr) := by
        rw [show beta * (T - tr) = beta / F - beta * tr by rw [← hBT]; ring, Real.exp_sub]
      rw [hexp1, hexp2, hexp3]
      have hne1 : Real.exp (beta * tr) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne2 : Real.exp (beta / F) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne3 : Real.exp (beta / F) - 1 ≠ 0 := by linarith
      have hne4 : 1 - (Real.exp (beta / F))⁻¹ ≠ 0 := by
        intro h0
        have : (Real.exp (beta / F))⁻¹ = 1 := by linarith
        have : Real.exp (beta / F) = 1 := inv_eq_one.mp this
        linarith
      field_simp [ne_of_gt hb, hne1, hne2, hne3, hne4]
    have hrip_lt : synapsePeriodicMax alpha beta tr F - synapsePeriodicMin alpha beta tr F < alpha * tr := by
      rw [hrip]
      set x := beta * tr
      set z := beta * (T - tr)
      have hzpos : 0 < z := mul_pos hb (sub_pos.mpr hltT)
      have hxz : beta * T = x + z := by simp only [x, z]; ring
      rw [hxz]
      have h1 : Real.exp x * (Real.exp z - 1) < Real.exp (x + z) - 1 := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        linarith [hex_gt1]
      have h2 : (Real.exp z - 1) / (Real.exp (x + z) - 1) < (Real.exp x)⁻¹ := by
        have hden : 0 < Real.exp (x + z) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr (add_pos hxpos hzpos)]
        rw [div_lt_iff₀ hden, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x)]
        linarith
      have h3 : (Real.exp x - 1) * (Real.exp z - 1) / (Real.exp (x + z) - 1) < 1 - Real.exp (-x) := by
        have hmul := mul_lt_mul_of_pos_left h2 (show 0 < Real.exp x - 1 by linarith)
        have hlhs : (Real.exp x - 1) * ((Real.exp z - 1) / (Real.exp (x + z) - 1)) =
            (Real.exp x - 1) * (Real.exp z - 1) / (Real.exp (x + z) - 1) := by ring
        have hrhs : (Real.exp x - 1) * (Real.exp x)⁻¹ = 1 - Real.exp (-x) := by
          rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos x)]
        linarith
      have h4 : 1 - Real.exp (-x) < x := by
        have := Real.add_one_lt_exp (ne_of_lt (neg_lt_zero.mpr hxpos))
        linarith
      have h5 : (Real.exp x - 1) * (Real.exp z - 1) / (Real.exp (x + z) - 1) < x :=
        lt_trans h3 h4
      have h6 := mul_lt_mul_of_pos_left h5 (div_pos ha hb)
      have hrhs2 : alpha / beta * x = alpha * tr := by
        simp only [x]; field_simp [ne_of_gt hb]
      have hlhs2 : alpha / beta * ((Real.exp x - 1) * (Real.exp z - 1) / (Real.exp (x + z) - 1)) =
          alpha / beta * ((Real.exp x - 1) * (Real.exp z - 1)) / (Real.exp (x + z) - 1) := by ring
      linarith
    exact ⟨hsMin_pos, hsMin_lt, hsEq_lt, hrise, hdecay, hint, hrip, hrip_lt⟩
  · intro gTot V Vrev Idc Iext hg hV
    unfold synapticCurrentExact synapticCurrentPrintedEq3
    refine ⟨by nlinarith, by nlinarith, by ring⟩
  · unfold synapticCurrentExact synapticCurrentPrintedEq3
    norm_num
  · intro alpha tr m C Isyn Idc Iext ha htr hm
    refine ⟨?_, ?_⟩
    · unfold fiCurve gammaC thetaExact relu
      have hlin : m * (Isyn + Idc + Iext) + C = m * (Isyn + (Idc + C / m) + Iext) := by
        field_simp [ne_of_gt hm]; ring
      rw [hlin, ← mul_zero m, ← mul_max_of_nonneg _ _ (le_of_lt hm)]
      ring
    · intro hact1 hact2
      unfold thetaPrinted at hact2
      unfold fiCurve gammaC thetaPrinted relu
      rw [max_eq_left (le_of_lt hact1), max_eq_left (le_of_lt hact2)]
      have hdiff : alpha * m * tr * (Isyn + (Idc + C) + Iext) -
          alpha * tr * (m * (Isyn + Idc + Iext) + C) = alpha * tr * (m - 1) * C := by ring
      refine ⟨hdiff, ?_⟩
      constructor
      · intro heq
        have h0 : alpha * tr * (m - 1) * C = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h1 | hC
        · rcases mul_eq_zero.mp h1 with h2 | hm1
          · exfalso; exact ne_of_gt (mul_pos ha htr) h2
          · right; linarith
        · left; exact hC
      · intro hCm
        rcases hCm with rfl | rfl <;> linarith
  · unfold fiCurve gammaC thetaExact thetaPrinted relu
    norm_num

/-! ## Theorem 2: Stability scaling, Eq. `(8)` baseline, & Errata #3–#4 -/

theorem solution_stability_scaling_baseline_and_errata :
    StatementStabilityScalingBaselineAndErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n beta gamC G sStar hb hgam hsPos
    have hact : ∀ i, 0 < -(G.mulVec sStar i) + baselineBiasEq8 beta gamC G sStar i := fun i => by
      unfold baselineBiasEq8
      have : -(G.mulVec sStar i) + ((beta / gamC) * sStar i + G.mulVec sStar i) =
          (beta / gamC) * sStar i := by ring
      rw [this]
      exact mul_pos (div_pos hb hgam) (hsPos i)
    refine ⟨hact, ?_, ?_⟩
    · intro i
      unfold rateModelRHS relu
      simp only [Pi.zero_apply, add_zero]
      rw [max_eq_left (le_of_lt (hact i))]
      unfold baselineBiasEq8
      field_simp [ne_of_gt hgam]
      ring
    · intro Iext sigma hlin i
      unfold rateModelRHS baselineBiasEq8 rateJacobian relu
      have hmv : G.mulVec (fun j => sStar j + sigma j) i = G.mulVec sStar i + G.mulVec sigma i :=
        congr_fun (Matrix.mulVec_add G sStar sigma) i
      rw [hmv]
      have harg : -(G.mulVec sStar i + G.mulVec sigma i) +
          ((beta / gamC) * sStar i + G.mulVec sStar i) + Iext i =
          -(G.mulVec sigma i) + Iext i + (beta / gamC) * sStar i := by ring
      rw [harg, max_eq_left (hlin i)]
      simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hgam]
      ring
  · intro n A v mu beta
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  · intro beta gamC M rho pLam hb hgam hM hrho hpLam
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [twoPopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · ext i; fin_cases i <;>
        simp [twoPopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · intro hrho1
      have hrm1 : 0 < rho - 1 := by linarith
      have hrp1 : 0 < rho + 1 := by linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
          simp [rateJacobian, kappaTwoPopExact, twoPopMatrix, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] <;>
          field_simp [ne_of_gt hgam, ne_of_gt hM, ne_of_gt hrm1] <;> ring
      · constructor <;> intro h <;> nlinarith
      · ext i; fin_cases i <;>
          simp [rateJacobian, kappaTwoPopPrinted, twoPopMatrix, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] <;>
          field_simp [ne_of_gt hgam, ne_of_gt hM, ne_of_gt hrp1] <;> ring
      · refine ⟨?_, ?_⟩
        · field_simp [ne_of_gt hrp1]; ring
        · exact neg_lt_zero.mpr (div_pos (by linarith) hrp1)
      · constructor
        · intro h0
          have h1 : pLam * (rho - 1) / (rho + 1) - 1 = 0 := by
            rcases mul_eq_zero.mp h0 with hb0 | h
            · exfalso; exact ne_of_gt hb hb0
            · exact h
          have h2 : pLam * (rho - 1) = rho + 1 := by
            have := (div_eq_one_iff_eq (ne_of_gt hrp1)).mp (by linarith)
            exact this
          exact (eq_div_iff (ne_of_gt hrm1)).mpr h2
        · intro hp
          rw [hp]
          field_simp [ne_of_gt hrm1, ne_of_gt hrp1]
          ring
      · exact (one_lt_div hrm1).mpr (by linarith)
    · intro hle k hk
      have h1 : 0 ≤ k * gamC * M * (1 - rho) := by
        have : 0 ≤ 1 - rho := by linarith
        positivity
      linarith
  · intro alpha beta tr F ha hb htr hF
    unfold synapseSteadyExact synapseSteadyPrinted
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [ne_of_gt hb]; ring
    · field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt htr, ne_of_gt hF]
    · field_simp [ne_of_gt ha, ne_of_gt htr]; ring
    · constructor
      · intro heq
        have hsq : beta ^ 2 = (alpha * tr) ^ 2 := by
          have h1 : beta * F * beta = alpha * tr * F * (alpha * tr) := by
            have := (div_eq_div_iff (ne_of_gt (mul_pos ha htr)) (ne_of_gt hb)).mp heq
            linarith
          nlinarith
        nlinarith [mul_pos ha htr]
      · intro hbe
        rw [hbe]
  · unfold synapseSteadyExact synapseSteadyPrinted
    norm_num

/-! ## Theorem 3: Linearized disinhibition (Eq. `(9)`) & Eq. `(10)` Erratum #5 -/

theorem solution_linearized_disinhibition_and_eq10_erratum :
    StatementLinearizedDisinhibitionAndEq10Erratum := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n beta gamC G M Iext hbeta hM
    have hJ : rateJacobian beta gamC G = (-beta) • (1 + (gamC / beta) • G) := by
      unfold rateJacobian
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      field_simp [hbeta]
      ring
    refine ⟨hJ, ?_⟩
    rw [hJ, Matrix.mulVec_mulVec]
    have hprod : ((-beta) • (1 + (gamC / beta) • G)) * ((gamC / beta) • M) =
        (-gamC) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul]
      congr 1
      field_simp [hbeta]
    rw [hprod, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  · intro n beta gamC G Q Qinv L Linv Iext hJ hQinvQ hQQinv hLLinv
    rw [hJ, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hprod : (Q * L * Qinv) * (Q * Linv * Qinv) = 1 := by
      calc (Q * L * Qinv) * (Q * Linv * Qinv)
          = Q * L * (Qinv * Q) * Linv * Qinv := by simp only [Matrix.mul_assoc]
        _ = Q * L * 1 * Linv * Qinv := by rw [hQinvQ]
        _ = Q * (L * Linv) * Qinv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Q * 1 * Qinv := by rw [hLLinv]
        _ = Q * Qinv := by rw [Matrix.mul_one]
        _ = 1 := hQQinv
    rw [hprod, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  · intro n eps G
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (1 + eps • G) * (1 - eps • G)
          = 1 * 1 - 1 * (eps • G) + (eps • G) * 1 - (eps • G) * (eps • G) := by
              rw [add_mul, mul_sub, mul_sub]; abel
        _ = 1 - (eps ^ 2) • (G * G) := by
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
              abel
    · calc (1 + eps • G) * (1 - (eps / 2) • (G + G.transpose))
          = 1 * 1 - 1 * ((eps / 2) • (G + G.transpose)) +
              (eps • G) * 1 - (eps • G) * ((eps / 2) • (G + G.transpose)) := by
              rw [add_mul, mul_sub, mul_sub]; abel
        _ = 1 + (eps / 2) • (G - G.transpose) - (eps ^ 2 / 2) • (G * (G + G.transpose)) := by
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · intro heps
      constructor
      · intro heq
        ext i j
        have hij := congr_fun (congr_fun heq i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.transpose_apply] at hij
        have hmul : eps * (G j i - G i j) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | hdiff
        · exfalso; exact heps h0
        · simp only [Matrix.transpose_apply]; linarith
      · intro hsym
        have hGt : G.transpose = G := hsym
        rw [hGt]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  · intro beta gamC g I hb hgam hg hI
    dsimp only
    have hff_sq : ffMatrix2 g * ffMatrix2 g = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ffMatrix2, Matrix.mul_apply, Fin.sum_univ_two]
    have hrev_sq : revMatrix2 g * revMatrix2 g = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [revMatrix2, Matrix.mul_apply, Fin.sum_univ_two]
    have hff_eq : (rateJacobian beta gamC (ffMatrix2 g)).mulVec
        (neumannOrder1Exact beta gamC (ffMatrix2 g) ![I, 0]) + gamC • ![I, 0] = 0 := by
      ext i; fin_cases i
      · simp [rateJacobian, neumannOrder1Exact, ffMatrix2]; field_simp [ne_of_gt hb]; ring
      · simp [rateJacobian, neumannOrder1Exact, ffMatrix2]; field_simp [ne_of_gt hb]; ring
    have hrev_eq : (rateJacobian beta gamC (revMatrix2 g)).mulVec
        (neumannOrder1Exact beta gamC (revMatrix2 g) ![I, 0]) + gamC • ![I, 0] = 0 := by
      ext i; fin_cases i
      · simp [rateJacobian, neumannOrder1Exact, revMatrix2]; field_simp [ne_of_gt hb]; ring
      · simp [rateJacobian, neumannOrder1Exact, revMatrix2]
    have hff0 : neumannOrder1Exact beta gamC (ffMatrix2 g) ![I, 0] 0 = I * (gamC / beta) := by
      simp [neumannOrder1Exact, ffMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hff1 : neumannOrder1Exact beta gamC (ffMatrix2 g) ![I, 0] 1 =
        -(I * (gamC ^ 2 / beta ^ 2) * g) := by
      simp [neumannOrder1Exact, ffMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [ne_of_gt hb]
    have hff1_pr : neumannOrder1PrintedEq10 beta gamC (ffMatrix2 g) ![I, 0] 1 =
        -(I * (gamC ^ 2 / (2 * beta ^ 2)) * g) := by
      simp [neumannOrder1PrintedEq10, ffMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [ne_of_gt hb]
    have hrev1 : neumannOrder1Exact beta gamC (revMatrix2 g) ![I, 0] 1 = 0 := by
      simp [neumannOrder1Exact, revMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hrev1_pr : neumannOrder1PrintedEq10 beta gamC (revMatrix2 g) ![I, 0] 1 =
        -(I * (gamC ^ 2 / (2 * beta ^ 2)) * g) := by
      simp [neumannOrder1PrintedEq10, revMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [ne_of_gt hb]
    refine ⟨hff_sq, hff_eq, hff0, hff1, hff1_pr, ?_, ?_, hrev_sq, hrev_eq, hrev1, hrev1_pr, ?_⟩
    · rw [hff1_pr, hff1]; ring
    · rw [hff1_pr, hff1]
      intro heq
      have hpos : 0 < I * (gamC ^ 2 / (2 * beta ^ 2)) * g := by positivity
      have h2 : I * (gamC ^ 2 / beta ^ 2) * g = 2 * (I * (gamC ^ 2 / (2 * beta ^ 2)) * g) := by ring
      linarith
    · rw [hrev1_pr]
      have hpos : 0 < I * (gamC ^ 2 / (2 * beta ^ 2)) * g := by positivity
      linarith

/-! ## Theorem 4: Population-averaged nonlinearity `Phi[u]` & Erratum #6 -/

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {d x : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic x) x)
    (hR : HasDerivWithinAt f d (Set.Ici x) x) :
    HasDerivAt f d x := by
  have hu := hL.union hR
  rw [Set.Iic_union_Ici] at hu
  exact (hasDerivWithinAt_univ.mp hu)

theorem solution_mean_field_nonlinearity_and_phi_erratum :
    StatementMeanFieldNonlinearityAndPhiErratum := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a0 b0 I hab
    have hba : b0 - a0 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hd : ∀ c ∈ Set.uIcc I b0, HasDerivAt (fun x => (x - I) ^ 2 / 2) (c - I) c := by
        intro c _
        have h1 : HasDerivAt (fun x : ℝ => (x - I) ^ 2) (2 * (c - I)) c := by
          have hc := ((hasDerivAt_id' c).sub_const I).fun_pow 2
          have hv : (2 : ℕ) * (c - I) ^ (2 - 1) * 1 = 2 * (c - I) := by norm_num
          rwa [hv] at hc
        have h2 := h1.div_const 2
        have hval : 2 * (c - I) / 2 = c - I := by ring
        rwa [hval] at h2
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable I b0)
      rw [hint]
      unfold footnote21Y
      field_simp [hba]; ring
    · unfold footnote21Y; field_simp [hba]; ring
    · have hrew : (fun x => footnote21Y a0 b0 x) = fun x => (b0 - x) ^ 2 / (2 * (b0 - a0)) := by
        funext x; unfold footnote21Y; field_simp [hba]; ring
      rw [hrew]
      have h1 : HasDerivAt (fun x : ℝ => (b0 - x) ^ 2) (2 * (b0 - I) * (-1)) I := by
        have hc := ((hasDerivAt_const I b0).fun_sub (hasDerivAt_id' I)).fun_pow 2
        have hv : (2 : ℕ) * (b0 - I) ^ (2 - 1) * (0 - 1) = 2 * (b0 - I) * (-1) := by norm_num
        rwa [hv] at hc
      have h2 := h1.div_const (2 * (b0 - a0))
      have hval : 2 * (b0 - I) * (-1) / (2 * (b0 - a0)) = -(b0 - I) / (b0 - a0) := by
        field_simp [hba]
      rwa [hval] at h2
    · unfold footnote21Y; field_simp [hba]; ring
    · unfold footnote21Y; field_simp [hba]; ring
  · intro beta gamC sMin sMax hb hgam hsMin hsLt
    dsimp only
    set a := mfThreshA beta gamC sMin
    set b := mfThreshB beta gamC sMax
    set sBar := mfMeanS sMin sMax
    have ha_neg : a < 0 := neg_lt_zero.mpr (div_pos (mul_pos hb hsMin) hgam)
    have hba : b < a := by
      simp only [a, b, mfThreshA, mfThreshB]
      have : beta * sMin / gamC < beta * sMax / gamC :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsLt hb) hgam
      linarith
    have hab_pos : 0 < a - b := by linarith
    have hsBar_eq : beta * sBar = -(gamC * (a + b) / 2) := by
      simp only [a, b, sBar, mfThreshA, mfThreshB, mfMeanS]
      field_simp [ne_of_gt hgam]; ring
    have hquad_val : ∀ u, b ≤ u → u ≤ a →
        phiExact beta gamC sMin sMax u = (gamC / (a - b)) * ((u - b) ^ 2 / 2) - beta * sBar := by
      intro u hbu hua
      unfold phiExact
      dsimp only
      by_cases h1 : a ≤ u
      · have hua_eq : u = a := le_antisymm hua h1
        subst hua_eq
        rw [if_pos (le_refl a), hsBar_eq]
        field_simp [ne_of_gt hab_pos]; ring
      · rw [if_neg h1, if_pos hbu]
    have hphi_b : phiExact beta gamC sMin sMax b = -(beta * sBar) := by
      rw [hquad_val b (le_refl b) (le_of_lt hba)]; ring
    have hphi_a : phiExact beta gamC sMin sMax a = gamC * a := by
      unfold phiExact; dsimp only; rw [if_pos (le_refl a)]
    have hphi_0 : phiExact beta gamC sMin sMax 0 = 0 := by
      unfold phiExact; dsimp only; rw [if_pos (le_of_lt ha_neg)]; ring
    have hderiv_all : ∀ u : ℝ,
        HasDerivAt (phiExact beta gamC sMin sMax) (phiExactDeriv beta gamC sMin sMax u) u ∧
        0 ≤ phiExactDeriv beta gamC sMin sMax u ∧
        phiExactDeriv beta gamC sMin sMax u ≤ gamC ∧
        -(beta * sBar) ≤ phiExact beta gamC sMin sMax u := by
      intro u
      have hderiv : HasDerivAt (phiExact beta gamC sMin sMax) (phiExactDeriv beta gamC sMin sMax u) u := by
        have hd_lin : ∀ x, HasDerivAt (fun t => gamC * t) gamC x := fun x => by
          simpa using (hasDerivAt_id x).const_mul gamC
        have hd_quad : ∀ x, HasDerivAt (fun t => (gamC / (a - b)) * ((t - b) ^ 2 / 2) - beta * sBar)
            (gamC * (x - b) / (a - b)) x := fun x => by
          have h0 : HasDerivAt (fun t : ℝ => (t - b) ^ 2) (2 * (x - b)) x := by
            have hc := ((hasDerivAt_id' x).sub_const b).fun_pow 2
            have hv : (2 : ℕ) * (x - b) ^ (2 - 1) * 1 = 2 * (x - b) := by norm_num
            rwa [hv] at hc
          have h1 : HasDerivAt (fun t : ℝ => (t - b) ^ 2 / 2) (x - b) x := by
            have hd := h0.div_const 2
            have hv : 2 * (x - b) / 2 = x - b := by ring
            rwa [hv] at hd
          have h2 := (h1.const_mul (gamC / (a - b))).sub_const (beta * sBar)
          have hval : gamC / (a - b) * (x - b) = gamC * (x - b) / (a - b) := by ring
          rwa [hval] at h2
        have hd_const : ∀ x, HasDerivAt (fun _ : ℝ => -(beta * sBar)) 0 x := fun x =>
          hasDerivAt_const x _
        rcases lt_trichotomy u a with hua | rfl | hau
        · rcases lt_trichotomy u b with hub | rfl | hbu
          · have hev : phiExact beta gamC sMin sMax =ᶠ[nhds u] fun _ => -(beta * sBar) := by
              filter_upwards [Iio_mem_nhds hub] with t ht
              unfold phiExact; dsimp only
              rw [if_neg (not_le.mpr (lt_trans ht hba)), if_neg (not_le.mpr ht)]
            have hd_u := (hd_const u).congr_of_eventuallyEq hev
            unfold phiExactDeriv; dsimp only
            rw [if_neg (not_le.mpr hua), if_neg (not_le.mpr hub)]
            exact hd_u
          · have hL_ev : phiExact beta gamC sMin sMax =ᶠ[nhdsWithin b (Set.Iic b)]
                fun _ => -(beta * sBar) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              rcases lt_or_eq_of_le (Set.mem_Iic.mp ht) with hlt | rfl
              · unfold phiExact; dsimp only
                rw [if_neg (not_le.mpr (lt_trans hlt hba)), if_neg (not_le.mpr hlt)]
              · exact hphi_b
            have hR_ev : phiExact beta gamC sMin sMax =ᶠ[nhdsWithin b (Set.Ici b)]
                fun t => (gamC / (a - b)) * ((t - b) ^ 2 / 2) - beta * sBar := by
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hba), self_mem_nhdsWithin] with t hta hbt
              exact hquad_val t (Set.mem_Ici.mp hbt) (le_of_lt hta)
            have hL := (hd_const b).hasDerivWithinAt.congr_of_eventuallyEq hL_ev hphi_b
            have hR0 : HasDerivAt (fun t => (gamC / (a - b)) * ((t - b) ^ 2 / 2) - beta * sBar) 0 b := by
              simpa using hd_quad b
            have hR := hR0.hasDerivWithinAt.congr_of_eventuallyEq hR_ev (by rw [hphi_b]; ring)
            unfold phiExactDeriv; dsimp only
            rw [if_neg (not_le.mpr hba), if_pos (le_refl b)]
            have h0 : gamC * (b - b) / (a - b) = 0 := by ring
            rw [h0]
            exact hasDerivAt_of_left_right hL hR
          · have hev : phiExact beta gamC sMin sMax =ᶠ[nhds u]
                fun t => (gamC / (a - b)) * ((t - b) ^ 2 / 2) - beta * sBar := by
              filter_upwards [Ioo_mem_nhds hbu hua] with t ht
              exact hquad_val t (le_of_lt ht.1) (le_of_lt ht.2)
            have hd_u := (hd_quad u).congr_of_eventuallyEq hev
            unfold phiExactDeriv; dsimp only
            rw [if_neg (not_le.mpr hua), if_pos (le_of_lt hbu)]
            exact hd_u
        · have hL_ev : phiExact beta gamC sMin sMax =ᶠ[nhdsWithin a (Set.Iic a)]
              fun t => (gamC / (a - b)) * ((t - b) ^ 2 / 2) - beta * sBar := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hba), self_mem_nhdsWithin] with t hbt hta
            exact hquad_val t (le_of_lt hbt) (Set.mem_Iic.mp hta)
          have hR_ev : phiExact beta gamC sMin sMax =ᶠ[nhdsWithin a (Set.Ici a)]
              fun t => gamC * t := by
            filter_upwards [self_mem_nhdsWithin] with t hat
            unfold phiExact; dsimp only; rw [if_pos (Set.mem_Ici.mp hat)]
          have hL0 : HasDerivAt (fun t => (gamC / (a - b)) * ((t - b) ^ 2 / 2) - beta * sBar) gamC a := by
            have h1 := hd_quad a
            have heq : gamC * (a - b) / (a - b) = gamC := by field_simp [ne_of_gt hab_pos]
            rwa [heq] at h1
          have hval_a : (gamC / (a - b)) * ((a - b) ^ 2 / 2) - beta * sBar = gamC * a := by
            rw [hsBar_eq]; field_simp [ne_of_gt hab_pos]; ring
          have hL := hL0.hasDerivWithinAt.congr_of_eventuallyEq hL_ev (by rw [hphi_a, hval_a])
          have hR := (hd_lin a).hasDerivWithinAt.congr_of_eventuallyEq hR_ev hphi_a
          unfold phiExactDeriv; dsimp only; rw [if_pos (le_refl a)]
          exact hasDerivAt_of_left_right hL hR
        · have hev : phiExact beta gamC sMin sMax =ᶠ[nhds u] fun t => gamC * t := by
            filter_upwards [Ioi_mem_nhds hau] with t ht
            unfold phiExact; dsimp only; rw [if_pos (le_of_lt ht)]
          have hd_u := (hd_lin u).congr_of_eventuallyEq hev
          unfold phiExactDeriv; dsimp only; rw [if_pos (le_of_lt hau)]
          exact hd_u
      have hd_bounds : 0 ≤ phiExactDeriv beta gamC sMin sMax u ∧
          phiExactDeriv beta gamC sMin sMax u ≤ gamC := by
        unfold phiExactDeriv; dsimp only
        split_ifs with h1 h2
        · exact ⟨le_of_lt hgam, le_refl _⟩
        · refine ⟨div_nonneg (mul_nonneg (le_of_lt hgam) (by linarith)) (le_of_lt hab_pos), ?_⟩
          rw [div_le_iff₀ hab_pos]
          nlinarith
        · exact ⟨le_refl _, le_of_lt hgam⟩
      have hfloor : -(beta * sBar) ≤ phiExact beta gamC sMin sMax u := by
        unfold phiExact; dsimp only
        split_ifs with h1 h2
        · rw [hsBar_eq]; nlinarith
        · have hnn : 0 ≤ (gamC / (a - b)) * ((u - b) ^ 2 / 2) := by positivity
          linarith
        · exact le_refl _
      exact ⟨hderiv, hd_bounds.1, hd_bounds.2, hfloor⟩
    have hcont_deriv : Continuous (phiExactDeriv beta gamC sMin sMax) := by
      have hrew : phiExactDeriv beta gamC sMin sMax =
          fun u => max 0 (min gamC (gamC * (u - b) / (a - b))) := by
        funext u
        unfold phiExactDeriv; dsimp only
        split_ifs with h1 h2
        · have hge : gamC ≤ gamC * (u - b) / (a - b) := by
            rw [le_div_iff₀ hab_pos]; nlinarith
          rw [min_eq_left hge, max_eq_right (le_of_lt hgam)]
        · have h0 : 0 ≤ gamC * (u - b) / (a - b) :=
            div_nonneg (mul_nonneg (le_of_lt hgam) (by linarith)) (le_of_lt hab_pos)
          have hle : gamC * (u - b) / (a - b) ≤ gamC := by
            rw [div_le_iff₀ hab_pos]; nlinarith
          rw [min_eq_right hle, max_eq_right h0]
        · have hlt0 : gamC * (u - b) / (a - b) < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hgam (by linarith)) hab_pos
          rw [min_eq_right (le_of_lt (lt_trans hlt0 hgam)), max_eq_left (le_of_lt hlt0)]
      rw [hrew]
      fun_prop
    have hmono : Monotone (phiExact beta gamC sMin sMax) := by
      refine monotone_of_deriv_nonneg (fun u => (hderiv_all u).1.differentiableAt) fun u => ?_
      rw [(hderiv_all u).1.deriv]
      exact (hderiv_all u).2.1
    refine ⟨hba, ha_neg, hsBar_eq, ?_, hphi_b, hphi_a, hphi_0, hderiv_all, hcont_deriv, hmono⟩
    intro u hbu hua
    refine ⟨?_, ?_, ?_⟩
    · have hd : ∀ c ∈ Set.uIcc (-u) (-b), HasDerivAt (fun x => (u + x) ^ 2 / 2) (u + c) c := by
        intro c _
        have h1 : HasDerivAt (fun x : ℝ => (u + x) ^ 2) (2 * (u + c)) c := by
          have hc := ((hasDerivAt_const c u).fun_add (hasDerivAt_id' c)).fun_pow 2
          have hv : (2 : ℕ) * (u + c) ^ (2 - 1) * (0 + 1) = 2 * (u + c) := by norm_num
          rwa [hv] at hc
        have h2 := h1.div_const 2
        have hval : 2 * (u + c) / 2 = u + c := by ring
        rwa [hval] at h2
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add continuous_id).intervalIntegrable (-u) (-b))
      rw [hint, hquad_val u hbu hua]
      field_simp [ne_of_gt hab_pos]; ring
    · rw [hquad_val u hbu hua]
      have hba_ne : b - a ≠ 0 := by linarith
      field_simp [ne_of_gt hab_pos, hba_ne]; ring
    · rw [hquad_val u hbu hua, hsBar_eq]
      field_simp [ne_of_gt hab_pos]; ring
  · intro beta gamC sMin sMax hb hgam hsMin hsLt
    dsimp only
    set a := mfThreshA beta gamC sMin
    set b := mfThreshB beta gamC sMax
    set sBar := mfMeanS sMin sMax
    have ha_neg : a < 0 := neg_lt_zero.mpr (div_pos (mul_pos hb hsMin) hgam)
    have hba : b < a := by
      simp only [a, b, mfThreshA, mfThreshB]
      have : beta * sMin / gamC < beta * sMax / gamC :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsLt hb) hgam
      linarith
    have hb_neg : b < 0 := lt_trans hba ha_neg
    have hab_pos : 0 < a - b := by linarith
    have hba_ne : b - a ≠ 0 := by linarith
    have hsBar_eq : beta * sBar = -(gamC * (a + b) / 2) := by
      simp only [a, b, sBar, mfThreshA, mfThreshB, mfMeanS]
      field_simp [ne_of_gt hgam]; ring
    have hpr_eq : ∀ u, phiPrintedBranch beta gamC sMin sMax u =
        -(gamC / (a - b)) * ((u + b) ^ 2 / 2) - beta * sBar := fun u => by
      change (gamC / (b - a)) * (b * u + (u ^ 2 + b ^ 2) / 2) - beta * sBar =
        -(gamC / (a - b)) * ((u + b) ^ 2 / 2) - beta * sBar
      field_simp [ne_of_gt hab_pos, hba_ne]; ring
    refine ⟨hpr_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hbu hua
      have hquad : phiExact beta gamC sMin sMax u =
          (gamC / (a - b)) * ((u - b) ^ 2 / 2) - beta * sBar := by
        unfold phiExact; dsimp only
        by_cases h1 : a ≤ u
        · have : u = a := le_antisymm hua h1
          subst this; rw [if_pos (le_refl a), hsBar_eq]
          field_simp [ne_of_gt hab_pos]; ring
        · rw [if_neg h1, if_pos hbu]
      refine ⟨?_, ?_⟩
      · rw [hquad, hpr_eq u]; field_simp [ne_of_gt hab_pos]; ring
      · rw [hpr_eq u]
        have hub_sq : 0 < (u + b) ^ 2 := sq_pos_of_neg (by linarith)
        have hpos : 0 < (gamC / (a - b)) * ((u + b) ^ 2 / 2) := by positivity
        linarith
    · rw [hpr_eq b]; field_simp [ne_of_gt hab_pos]; ring
    · rw [hpr_eq b]
      have hbb_sq : 0 < (b + b) ^ 2 := sq_pos_of_neg (by linarith)
      have hpos : 0 < (gamC / (a - b)) * ((b + b) ^ 2 / 2) := by positivity
      linarith
    · rw [hpr_eq a, hsBar_eq]; field_simp [ne_of_gt hab_pos]; ring
    · rw [hpr_eq a, hsBar_eq]
      have hdiff : -(gamC / (a - b)) * ((a + b) ^ 2 / 2) - -(gamC * (a + b) / 2) - gamC * a =
          -(gamC * (a ^ 2 + b ^ 2) / (a - b)) := by
        field_simp [ne_of_gt hab_pos]; ring
      have ha2 : 0 < a ^ 2 := sq_pos_of_neg ha_neg
      have hb2 : 0 < b ^ 2 := sq_pos_of_neg hb_neg
      have hpos : 0 < gamC * (a ^ 2 + b ^ 2) / (a - b) := by positivity
      linarith
  · unfold phiExact phiPrintedBranch mfThreshA mfThreshB mfMeanS
    norm_num

/-! ## Theorem 5: 2D Mean-field bifurcation, gain Erratum #7, exact DR & supercritical equilibria -/

private lemma mfDet_factor {beta gamC kappa P rho Np Nm : ℝ} :
    let x := gamC * kappa * P
    let D0 := Real.sqrt ((Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm)
    let mu1 := (D0 - (Np + Nm - 2)) / 2
    let mu2 := (D0 + (Np + Nm - 2)) / 2
    0 ≤ Np → 0 ≤ Nm →
    mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ = (beta - mu1 * x) * (beta + mu2 * x) := by
  intro x D0 mu1 mu2 hNp hNm
  have hD0_sq : D0 ^ 2 = (Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm :=
    Real.sq_sqrt (by positivity)
  unfold mfDet mfAp mfAm mfBp mfBm
  dsimp only [x, mu1, mu2]
  calc (beta + gamC * kappa * P * (Np - 1)) * (beta + gamC * kappa * P * (Nm - 1)) -
        gamC * kappa * P * rho * Np * (gamC * kappa * P * rho * Nm)
      = beta ^ 2 + beta * (Np + Nm - 2) * (gamC * kappa * P) -
        ((D0 ^ 2 - (Np + Nm - 2) ^ 2) / 4) * (gamC * kappa * P) ^ 2 := by
          rw [hD0_sq]; ring
    _ = (beta - (D0 - (Np + Nm - 2)) / 2 * (gamC * kappa * P)) *
        (beta + (D0 + (Np + Nm - 2)) / 2 * (gamC * kappa * P)) := by ring

private lemma mf_spectral_core (p : MFParams)
    (hb : 0 < p.beta) (hgam : 0 < p.gamC) (hkap : 0 < p.kappa)
    (hP : 0 < p.P) (hrho : 0 < p.rho) (hNp : 1 ≤ p.Np) (hNm : 1 ≤ p.Nm) :
    mfTrace p < 0 ∧ 0 < mfDisc p ∧
    mfEig1 p + mfEig2 p = mfTrace p ∧
    mfEig1 p * mfEig2 p = mfDet p ∧
    mfEig2 p < -p.beta ∧ mfEig2 p < mfEig1 p ∧
    (mfEig1 p < 0 ↔ 0 < mfDet p) ∧
    (mfEig1 p = 0 ↔ mfDet p = 0) ∧
    (0 < mfEig1 p ↔ mfDet p < 0) := by
  have hAp : 0 ≤ mfAp p := by
    unfold mfAp
    have h1 : 0 ≤ p.Np - 1 := by linarith
    positivity
  have hAm : 0 ≤ mfAm p := by
    unfold mfAm
    have h1 : 0 ≤ p.Nm - 1 := by linarith
    positivity
  have hBp : 0 < mfBp p := by unfold mfBp; positivity
  have hBm : 0 < mfBm p := by unfold mfBm; positivity
  have htr : mfTrace p < 0 := by unfold mfTrace; linarith
  have hdisc : 0 < mfDisc p := by
    unfold mfDisc
    have h1 : 0 ≤ (mfAp p - mfAm p) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * mfBp p * mfBm p := by positivity
    linarith
  have hsum : mfEig1 p + mfEig2 p = mfTrace p := by
    unfold mfEig1 mfEig2; ring
  have hprod : mfEig1 p * mfEig2 p = mfDet p := by
    unfold mfEig1 mfEig2 mfTrace mfDet mfDisc
    have hsq : Real.sqrt ((mfAp p - mfAm p) ^ 2 + 4 * mfBp p * mfBm p) ^ 2 =
        (mfAp p - mfAm p) ^ 2 + 4 * mfBp p * mfBm p :=
      Real.sq_sqrt (le_of_lt hdisc)
    nlinarith [hsq]
  have hsq_pos : 0 < Real.sqrt (mfDisc p) := Real.sqrt_pos.mpr hdisc
  have hl2_lt : mfEig2 p < -p.beta := by
    unfold mfEig2 mfTrace; linarith
  have hl2_lt_l1 : mfEig2 p < mfEig1 p := by
    unfold mfEig1 mfEig2; linarith
  have hl2_neg : mfEig2 p < 0 := by linarith
  refine ⟨htr, hdisc, hsum, hprod, hl2_lt, hl2_lt_l1, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> nlinarith
  · constructor
    · intro h; rw [← hprod, h, zero_mul]
    · intro h; rw [← hprod] at h
      rcases mul_eq_zero.mp h with h1 | h2
      · exact h1
      · exfalso; linarith
  · constructor <;> intro h <;> nlinarith

private lemma mfKappaCrit_symm {beta gamC P rho M : ℝ}
    (hM : 0 ≤ M) (hrho : 0 ≤ rho) :
    mfKappaCrit beta gamC P rho M M = beta / (gamC * P * (rho * M - (M - 1))) := by
  unfold mfKappaCrit
  have hsq : (M - M) ^ 2 + 4 * rho ^ 2 * M * M = (2 * rho * M) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hrew : gamC * P * (2 * rho * M - (M + M - 2)) = 2 * (gamC * P * (rho * M - (M - 1))) := by
    ring
  rw [hrew, mul_div_mul_left _ _ (by norm_num)]

private lemma mf_parts1_to_4 :
    (∀ p : MFParams, 0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
        1 ≤ p.Np → 1 ≤ p.Nm →
      mfTrace p < 0 ∧ 0 < mfDisc p ∧
      mfEig1 p + mfEig2 p = mfTrace p ∧
      mfEig1 p * mfEig2 p = mfDet p ∧
      mfEig2 p < -p.beta ∧ mfEig2 p < mfEig1 p ∧
      (mfEig1 p < 0 ↔ 0 < mfDet p) ∧
      (mfEig1 p = 0 ↔ mfDet p = 0) ∧
      (0 < mfEig1 p ↔ mfDet p < 0) ∧
      (let v1 : Fin 2 → ℝ := ![mfBm p, -(p.beta + mfAp p + mfEig1 p)]
       (mfJacobian p).mulVec v1 = mfEig1 p • v1 ∧ 0 < v1 0 ∧ v1 1 < 0)) ∧
    (∀ beta gamC P rho Np Nm : ℝ, 0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ Np → 1 ≤ Nm →
      (rho ^ 2 * Np * Nm ≤ (Np - 1) * (Nm - 1) →
        ∀ kappa : ℝ, 0 < kappa →
          let p : MFParams := ⟨beta, gamC, kappa, P, rho, Np, Nm⟩
          0 < mfDet p ∧ mfEig1 p < 0) ∧
      ((Np - 1) * (Nm - 1) < rho ^ 2 * Np * Nm →
        let kc := mfKappaCrit beta gamC P rho Np Nm
        0 < kc ∧
        mfDet ⟨beta, gamC, kc, P, rho, Np, Nm⟩ = 0 ∧
        mfEig1 ⟨beta, gamC, kc, P, rho, Np, Nm⟩ = 0 ∧
        (∀ kappa : ℝ, 0 < kappa → kappa < kc →
          0 < mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ ∧
          mfEig1 ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ < 0) ∧
        (∀ kappa : ℝ, kc < kappa →
          mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ < 0 ∧
          0 < mfEig1 ⟨beta, gamC, kappa, P, rho, Np, Nm⟩))) ∧
    (∀ p : MFParams, 0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
        1 ≤ p.Np → 1 ≤ p.Nm → 0 < mfDet p →
      let gp := p.gamC * (p.beta + mfAm p) / (mfEig1 p * mfEig2 p)
      let gm := mfGainMinusExact p
      (mfJacobian p).mulVec ![gp, gm] + ![p.gamC, 0] = 0 ∧
      0 < gp ∧ gm < 0 ∧ mfGainMinusPrinted p = -gm ∧ 0 < mfGainMinusPrinted p ∧
      mfGainFFExact p < 0 ∧ mfGainFFPrinted p = -(mfGainFFExact p)) ∧
    (∀ beta gamC P rho M p1 p2 : ℝ,
        0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ M → M - 1 < rho * M →
        0 < p1 → p1 < p2 → p2 < 1 →
      let kc := mfKappaCrit beta gamC P rho M M
      let P1 : MFParams := ⟨beta, gamC, p1 * kc, P, rho, M, M⟩
      let P2 : MFParams := ⟨beta, gamC, p2 * kc, P, rho, M, M⟩
      mfEig1 P1 = -(beta * (1 - p1)) ∧
      gamC * (beta + mfAm P1) / mfDet P1 + mfGainMinusExact P1 = gamC / (-mfEig2 P1) ∧
      gamC * (beta + mfAm P1) / mfDet P1 - mfGainMinusExact P1 = gamC / (beta * (1 - p1)) ∧
      gamC / (-mfEig2 P2) < gamC / (-mfEig2 P1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Sub-goal 1: Spectral structure & disinhibitory eigenvector
    intro p hb hgam hkap hP hrho hNp hNm
    have hc := mf_spectral_core p hb hgam hkap hP hrho hNp hNm
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2, ?_⟩
    dsimp only
    have hBm : 0 < mfBm p := by unfold mfBm; positivity
    have hBp : 0 < mfBp p := by unfold mfBp; positivity
    have hchar : mfEig1 p ^ 2 - mfTrace p * mfEig1 p + mfDet p = 0 := by
      have h1 := hc.2.2.1
      have h2 := hc.2.2.2.1
      nlinarith
    refine ⟨?_, hBm, ?_⟩
    · ext i; fin_cases i
      · simp [mfJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [mfJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        unfold mfTrace mfDet at hchar
        linarith
    · have hpos : 0 < p.beta + mfAp p + mfEig1 p := by
        unfold mfEig1 mfTrace mfDisc
        have h1 : (mfAp p - mfAm p) ^ 2 < (mfAp p - mfAm p) ^ 2 + 4 * mfBp p * mfBm p := by
          have : 0 < 4 * mfBp p * mfBm p := by positivity
          linarith
        have h2 : |mfAp p - mfAm p| < Real.sqrt ((mfAp p - mfAm p) ^ 2 + 4 * mfBp p * mfBm p) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
        have h3 : -(mfAp p - mfAm p) ≤ |mfAp p - mfAm p| := neg_le_abs _
        linarith
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  · -- Sub-goal 2: Exact coupling-ratio threshold rho_c & unique critical coupling kappa_c
    intro beta gamC P rho Np Nm hb hgam hP hrho hNp hNm
    refine ⟨?_, ?_⟩
    · intro hle kappa hkap
      dsimp only
      set p : MFParams := ⟨beta, gamC, kappa, P, rho, Np, Nm⟩
      have hdet : 0 < mfDet p := by
        unfold mfDet mfAp mfAm mfBp mfBm; dsimp only [p]
        have h1 : 0 ≤ (Np - 1) * (Nm - 1) - rho ^ 2 * Np * Nm := by linarith
        have h2 : 0 ≤ (gamC * kappa * P) ^ 2 * ((Np - 1) * (Nm - 1) - rho ^ 2 * Np * Nm) := by
          positivity
        have h3 : 0 ≤ beta * (gamC * kappa * P) * (Np + Nm - 2) := by
          have : 0 ≤ Np + Nm - 2 := by linarith
          positivity
        have hexp : (beta + gamC * kappa * P * (Np - 1)) * (beta + gamC * kappa * P * (Nm - 1)) -
            gamC * kappa * P * rho * Np * (gamC * kappa * P * rho * Nm) =
            beta ^ 2 + beta * (gamC * kappa * P) * (Np + Nm - 2) +
            (gamC * kappa * P) ^ 2 * ((Np - 1) * (Nm - 1) - rho ^ 2 * Np * Nm) := by ring
        rw [hexp]; nlinarith [sq_pos_of_pos hb]
      have hc := mf_spectral_core p hb hgam hkap hP hrho hNp hNm
      exact ⟨hdet, hc.2.2.2.2.2.2.1.mpr hdet⟩
    · intro hgt
      dsimp only
      set D0 := Real.sqrt ((Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm)
      set mu1 := (D0 - (Np + Nm - 2)) / 2
      set mu2 := (D0 + (Np + Nm - 2)) / 2
      have hD0_sq : D0 ^ 2 = (Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm :=
        Real.sq_sqrt (by positivity)
      have hD0_gt : Np + Nm - 2 < D0 := by
        have hsq_lt : (Np + Nm - 2) ^ 2 < (Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm := by nlinarith
        have hnn : 0 ≤ Np + Nm - 2 := by linarith
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      have hmu1_pos : 0 < mu1 := by simp only [mu1]; linarith
      have hmu2_pos : 0 < mu2 := by simp only [mu2]; linarith
      have hkc_eq : mfKappaCrit beta gamC P rho Np Nm = beta / (gamC * P * mu1) := by
        unfold mfKappaCrit; dsimp only [D0, mu1]; field_simp [ne_of_gt hgam, ne_of_gt hP, ne_of_gt hmu1_pos]
      have hkc_pos : 0 < mfKappaCrit beta gamC P rho Np Nm := by
        rw [hkc_eq]; positivity
      have hdet_kc : mfDet ⟨beta, gamC, mfKappaCrit beta gamC P rho Np Nm, P, rho, Np, Nm⟩ = 0 := by
        rw [mfDet_factor (by linarith) (by linarith)]
        change (beta - mu1 * (gamC * mfKappaCrit beta gamC P rho Np Nm * P)) *
          (beta + mu2 * (gamC * mfKappaCrit beta gamC P rho Np Nm * P)) = 0
        rw [hkc_eq]
        have h0 : beta - mu1 * (gamC * (beta / (gamC * P * mu1)) * P) = 0 := by
          field_simp [ne_of_gt hgam, ne_of_gt hP, ne_of_gt hmu1_pos]; ring
        rw [h0, zero_mul]
      have hc_kc := mf_spectral_core ⟨beta, gamC, mfKappaCrit beta gamC P rho Np Nm, P, rho, Np, Nm⟩
        hb hgam hkc_pos hP hrho hNp hNm
      refine ⟨hkc_pos, hdet_kc, hc_kc.2.2.2.2.2.2.2.1.mpr hdet_kc, ?_, ?_⟩
      · intro kappa hkap hlt
        have hdet : 0 < mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ := by
          rw [mfDet_factor (by linarith) (by linarith)]
          change 0 < (beta - mu1 * (gamC * kappa * P)) * (beta + mu2 * (gamC * kappa * P))
          have h1 : mu1 * (gamC * kappa * P) < beta := by
            rw [hkc_eq, lt_div_iff₀ (by positivity)] at hlt
            linarith
          have h2 : 0 < beta + mu2 * (gamC * kappa * P) := by positivity
          exact mul_pos (by linarith) h2
        have hc := mf_spectral_core ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ hb hgam hkap hP hrho hNp hNm
        exact ⟨hdet, hc.2.2.2.2.2.2.1.mpr hdet⟩
      · intro kappa hgt_k
        have hkap : 0 < kappa := lt_trans hkc_pos hgt_k
        have hdet : mfDet ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ < 0 := by
          rw [mfDet_factor (by linarith) (by linarith)]
          change (beta - mu1 * (gamC * kappa * P)) * (beta + mu2 * (gamC * kappa * P)) < 0
          have h1 : beta < mu1 * (gamC * kappa * P) := by
            rw [hkc_eq, div_lt_iff₀ (by positivity)] at hgt_k
            linarith
          have h2 : 0 < beta + mu2 * (gamC * kappa * P) := by positivity
          exact mul_neg_of_neg_of_pos (by linarith) h2
        have hc := mf_spectral_core ⟨beta, gamC, kappa, P, rho, Np, Nm⟩ hb hgam hkap hP hrho hNp hNm
        exact ⟨hdet, hc.2.2.2.2.2.2.2.2.mpr hdet⟩
  · -- Sub-goal 3: Exact gain & Erratum #7
    intro p hb hgam hkap hP hrho hNp hNm hdet
    dsimp only
    have hc := mf_spectral_core p hb hgam hkap hP hrho hNp hNm
    have hprod : mfEig1 p * mfEig2 p = mfDet p := hc.2.2.2.1
    have hAm : 0 ≤ mfAm p := by
      unfold mfAm
      have h1 : 0 ≤ p.Nm - 1 := by linarith
      positivity
    have hBp : 0 < mfBp p := by unfold mfBp; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [mfJacobian, mfGainMinusExact]
        rw [hprod]
        have hd_def : mfDet p = (p.beta + mfAp p) * (p.beta + mfAm p) - mfBp p * mfBm p := rfl
        field_simp [ne_of_gt hdet]
        rw [hd_def]; ring
      · simp [mfJacobian, mfGainMinusExact]
        rw [hprod]
        field_simp [ne_of_gt hdet]; ring
    · rw [hprod]; positivity
    · unfold mfGainMinusExact; rw [hprod]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hgam hBp)) hdet
    · unfold mfGainMinusPrinted mfGainMinusExact; ring
    · unfold mfGainMinusPrinted; rw [hprod]; positivity
    · unfold mfGainFFExact
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hgam hBp)) (sq_pos_of_pos hb)
    · unfold mfGainFFPrinted mfGainFFExact; ring
  · -- Sub-goal 4: Symmetric populations total-activity decrease
    intro beta gamC P rho M p1 p2 hb hgam hP hrho hM hcond hp1 hp12 hp2
    dsimp only
    have hdenom : 0 < rho * M - (M - 1) := by linarith
    have hkc : mfKappaCrit beta gamC P rho M M = beta / (gamC * P * (rho * M - (M - 1))) :=
      mfKappaCrit_symm (by linarith) (le_of_lt hrho)
    set kc := mfKappaCrit beta gamC P rho M M
    set P1 : MFParams := ⟨beta, gamC, p1 * kc, P, rho, M, M⟩
    set P2 : MFParams := ⟨beta, gamC, p2 * kc, P, rho, M, M⟩
    have hkc_pos : 0 < kc := by rw [hkc]; positivity
    have hA_eq : ∀ q : ℝ, mfAp ⟨beta, gamC, q * kc, P, rho, M, M⟩ =
        mfAm ⟨beta, gamC, q * kc, P, rho, M, M⟩ := fun _ => rfl
    have hB_eq : ∀ q : ℝ, mfBp ⟨beta, gamC, q * kc, P, rho, M, M⟩ =
        mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ := fun _ => rfl
    have hBA_diff : ∀ q : ℝ, mfBp ⟨beta, gamC, q * kc, P, rho, M, M⟩ -
        mfAp ⟨beta, gamC, q * kc, P, rho, M, M⟩ = q * beta := fun q => by
      unfold mfBp mfAp; rw [hkc]
      field_simp [ne_of_gt hgam, ne_of_gt hP, ne_of_gt hdenom]
    have heig1_eq : ∀ q : ℝ, 0 < q →
        mfEig1 ⟨beta, gamC, q * kc, P, rho, M, M⟩ = -(beta * (1 - q)) := fun q hq => by
      unfold mfEig1 mfTrace mfDisc
      rw [hA_eq q, hB_eq q, sub_self, zero_pow (by norm_num), zero_add]
      have hBpos : 0 < mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ := by
        unfold mfBm; positivity
      have hsq : 4 * mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ * mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ =
          (2 * mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
      have hdiff := hBA_diff q
      rw [hA_eq q, hB_eq q] at hdiff
      linarith
    have heig2_eq : ∀ q : ℝ, 0 < q →
        mfEig2 ⟨beta, gamC, q * kc, P, rho, M, M⟩ =
          -(beta + mfAm ⟨beta, gamC, q * kc, P, rho, M, M⟩ + mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩) := fun q hq => by
      unfold mfEig2 mfTrace mfDisc
      rw [hA_eq q, hB_eq q, sub_self, zero_pow (by norm_num), zero_add]
      have hBpos : 0 < mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ := by
        unfold mfBm; positivity
      have hsq : 4 * mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ * mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩ =
          (2 * mfBm ⟨beta, gamC, q * kc, P, rho, M, M⟩) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
      ring
    have hc1 := mf_spectral_core P1 hb hgam (mul_pos hp1 hkc_pos) hP hrho hM hM
    have hdet1 : mfDet P1 = mfEig1 P1 * mfEig2 P1 := hc1.2.2.2.1.symm
    have hl1_1 : mfEig1 P1 = -(beta * (1 - p1)) := heig1_eq p1 hp1
    have hl2_1 : mfEig2 P1 = -(beta + mfAm P1 + mfBm P1) := heig2_eq p1 hp1
    have hl2_2 : mfEig2 P2 = -(beta + mfAm P2 + mfBm P2) := heig2_eq p2 (lt_trans hp1 hp12)
    have hdet1_pos : 0 < mfDet P1 := hc1.2.2.2.2.2.2.1.mp (by rw [hl1_1]; nlinarith)
    have hl2_1_neg : mfEig2 P1 < 0 := by linarith [hc1.2.2.2.2.1]
    have hl2_2_neg : mfEig2 P2 < 0 := by
      have hc2 := mf_spectral_core P2 hb hgam (mul_pos (lt_trans hp1 hp12) hkc_pos) hP hrho hM hM
      linarith [hc2.2.2.2.2.1]
    refine ⟨hl1_1, ?_, ?_, ?_⟩
    · unfold mfGainMinusExact
      rw [hc1.2.2.2.1, ← add_div, hdet1, hl1_1, hB_eq p1]
      have hdiff : beta + mfAm P1 - mfBm P1 = beta * (1 - p1) := by
        have := hBA_diff p1; rw [hA_eq p1, hB_eq p1] at this; linarith
      have hnum : gamC * (beta + mfAm P1) + -(gamC * mfBm P1) = gamC * (beta * (1 - p1)) := by
        calc gamC * (beta + mfAm P1) + -(gamC * mfBm P1) = gamC * (beta + mfAm P1 - mfBm P1) := by ring
          _ = gamC * (beta * (1 - p1)) := by rw [hdiff]
      rw [hnum]
      field_simp [ne_of_gt hb, show 1 - p1 ≠ 0 by linarith, ne_of_lt hl2_1_neg]
    · unfold mfGainMinusExact
      rw [hc1.2.2.2.1, ← sub_div, hdet1, hl1_1, hl2_1, hB_eq p1]
      field_simp [ne_of_gt hb, show 1 - p1 ≠ 0 by linarith,
        show beta + mfAm P1 + mfBm P1 ≠ 0 by linarith [hl2_1, hl2_1_neg]]
      ring
    · apply div_lt_div_of_pos_left hgam (by linarith)
      rw [hl2_1, hl2_2]
      unfold mfAm mfBm; dsimp only [P1, P2]
      have hpos_coeff : 0 < gamC * kc * P * ((M - 1) + rho * M) := by
        have : 0 < (M - 1) + rho * M := by nlinarith
        positivity
      nlinarith
private lemma mf_part5_excess {beta gamC sMin sMax fMax : ℝ}
    (hb : 0 < beta) (hgam : 0 < gamC) (hsMin : 0 < sMin) (hsLt : sMin < sMax)
    (hfMax_gt : 2 / (sMax / sMin + 1) < fMax) (hfMax_le : fMax ≤ 1) :
    let a := mfThreshA beta gamC sMin
    let b := mfThreshB beta gamC sMax
    let sBar := mfMeanS sMin sMax
    let rF := sMax / sMin
    let uM := b + Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax))
    b ≤ uM ∧ uM < a ∧
    phiExact beta gamC sMin sMax uM = beta * (-(fMax * sBar)) ∧
    beta * (-(fMax * sBar)) - gamC * uM =
      beta * sBar * (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2 := by
  intro a b sBar rF uM
  have hsMax : 0 < sMax := lt_trans hsMin hsLt
  have ha_neg : a < 0 := neg_lt_zero.mpr (div_pos (mul_pos hb hsMin) hgam)
  have hba : b < a := by
    simp only [a, b, mfThreshA, mfThreshB]
    have : beta * sMin / gamC < beta * sMax / gamC :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsLt hb) hgam
    linarith
  have hab_pos : 0 < a - b := by linarith
  have hnn_s2 : 0 ≤ sMax ^ 2 - sMin ^ 2 := by
    rw [show sMax ^ 2 - sMin ^ 2 = (sMax - sMin) * (sMax + sMin) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  have hpos_s2 : 0 < sMax ^ 2 - sMin ^ 2 := by
    rw [show sMax ^ 2 - sMin ^ 2 = (sMax - sMin) * (sMax + sMin) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hb2_sub : b ^ 2 - a ^ 2 = (beta / gamC) ^ 2 * (sMax ^ 2 - sMin ^ 2) := by
    simp only [a, b, mfThreshA, mfThreshB]; field_simp [ne_of_gt hgam]
  have hb2_pos : 0 < b ^ 2 - a ^ 2 := by rw [hb2_sub]; positivity
  have huM_ge_b : b ≤ uM := by
    dsimp only [uM]; linarith [Real.sqrt_nonneg ((b ^ 2 - a ^ 2) * (1 - fMax))]
  have hneg_ab : 0 < -(a + b) := by linarith
  have hrF_gt1 : 1 < rF := (one_lt_div hsMin).mpr hsLt
  have hratio : (a - b) / (-(a + b)) = (rF - 1) / (rF + 1) := by
    rw [div_eq_div_iff (ne_of_gt hneg_ab) (by linarith : rF + 1 ≠ 0)]
    simp only [a, b, rF, mfThreshA, mfThreshB]
    field_simp [ne_of_gt hgam, ne_of_gt hsMin]; ring
  have huM_lt_a : uM < a := by
    dsimp only [uM]
    have hlt_f : 1 - fMax < (a - b) / (-(a + b)) := by
      rw [hratio]
      have : 1 - 2 / (rF + 1) = (rF - 1) / (rF + 1) := by
        field_simp [show rF + 1 ≠ 0 by linarith]; ring
      linarith
    have hmul : (1 - fMax) * (-(a + b)) < a - b := (lt_div_iff₀ hneg_ab).mp hlt_f
    have h1 : (b ^ 2 - a ^ 2) * (1 - fMax) < (a - b) ^ 2 := by
      rw [show (b ^ 2 - a ^ 2) * (1 - fMax) = (a - b) * ((1 - fMax) * (-(a + b))) by ring, sq]
      exact mul_lt_mul_of_pos_left hmul hab_pos
    have hsq := Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hb2_pos) (by linarith)) h1
    rw [Real.sqrt_sq (le_of_lt hab_pos)] at hsq
    linarith
  have hsBar_eq : beta * sBar = -(gamC * (a + b) / 2) := by
    simp only [a, b, sBar, mfThreshA, mfThreshB, mfMeanS]
    field_simp [ne_of_gt hgam]; ring
  have hphi_uM : phiExact beta gamC sMin sMax uM = beta * (-(fMax * sBar)) := by
    unfold phiExact; dsimp only
    rw [if_neg (not_le.mpr huM_lt_a), if_pos huM_ge_b]
    change (gamC / (a - b)) * ((uM - b) ^ 2 / 2) - beta * sBar = beta * (-(fMax * sBar))
    have hsq_u : (uM - b) ^ 2 = (b ^ 2 - a ^ 2) * (1 - fMax) := by
      dsimp only [uM]
      rw [show b + Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax)) - b =
          Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax)) by ring,
          Real.sq_sqrt (mul_nonneg (le_of_lt hb2_pos) (by linarith))]
    rw [hsq_u, show beta * (-(fMax * sBar)) = -(fMax * (beta * sBar)) by ring, hsBar_eq]
    field_simp [ne_of_gt hab_pos]; ring
  have hexcess : beta * (-(fMax * sBar)) - gamC * uM =
      beta * sBar * (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2 := by
    have h1 : beta * (-(fMax * sBar)) - gamC * uM = gamC / (2 * (a - b)) * (a - uM) ^ 2 := by
      rw [← hphi_uM]
      unfold phiExact; dsimp only
      rw [if_neg (not_le.mpr huM_lt_a), if_pos huM_ge_b]
      change (gamC / (a - b)) * ((uM - b) ^ 2 / 2) - beta * sBar - gamC * uM =
        gamC / (2 * (a - b)) * (a - uM) ^ 2
      rw [hsBar_eq]
      field_simp [ne_of_gt hab_pos]; ring
    rw [h1]
    have hab_s : a - b = beta / gamC * (sMax - sMin) := by
      simp only [a, b, mfThreshA, mfThreshB]; field_simp [ne_of_gt hgam]; ring
    have hrad : Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax)) =
        (beta / gamC) * Real.sqrt ((sMax ^ 2 - sMin ^ 2) * (1 - fMax)) := by
      rw [hb2_sub, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (div_pos hb hgam))]
    have hau_eq : a - uM = (beta / gamC) *
        ((sMax - sMin) - Real.sqrt ((sMax ^ 2 - sMin ^ 2) * (1 - fMax))) := by
      dsimp only [uM]
      rw [show a - (b + Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax))) =
          (a - b) - Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax)) by ring, hab_s, hrad]
      ring
    rw [hau_eq, hab_s]
    have hsqrt_rel : (sMax - sMin) - Real.sqrt ((sMax ^ 2 - sMin ^ 2) * (1 - fMax)) =
        Real.sqrt (sMax ^ 2 - sMin ^ 2) *
          (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) := by
      rw [Real.sqrt_mul hnn_s2, mul_sub]
      congr 1
      rw [← Real.sqrt_mul hnn_s2]
      have heq : (sMax ^ 2 - sMin ^ 2) * ((rF - 1) / (rF + 1)) = (sMax - sMin) ^ 2 := by
        dsimp only [rF]
        field_simp [ne_of_gt hsMin, show sMax + sMin ≠ 0 by linarith]; ring
      rw [heq, Real.sqrt_sq (by linarith)]
    rw [hsqrt_rel, mul_pow, mul_pow, Real.sq_sqrt hnn_s2]
    have hsBar_def : sBar = (sMin + sMax) / 2 := rfl
    rw [hsBar_def]
    field_simp [ne_of_gt hgam, show sMax - sMin ≠ 0 by linarith]; ring
  exact ⟨huM_ge_b, huM_lt_a, hphi_uM, hexcess⟩

private lemma mf_part5_dr_fixed_points :
    ∀ p : MFParams, ∀ sMin sMax fMin fMax : ℝ,
      0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
      1 ≤ p.Np → 1 ≤ p.Nm → 0 < mfDet p →
      0 < sMin → sMin < sMax →
      let rF := sMax / sMin
      let sBar := mfMeanS sMin sMax
      0 < fMin → fMin ≤ 2 / (rF + 1) → 2 / (rF + 1) < fMax → fMax ≤ 1 →
      let Imin := mfDet p * (fMin * sBar) / (p.gamC * mfBp p)
      let Imax := (sBar / (p.gamC * mfBp p)) *
        (mfDet p * fMax +
          p.beta * (p.beta + mfAp p) *
            (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2)
      0 < Imin ∧ 0 < Imax ∧
      (∃ sigPmin : ℝ, 0 < sigPmin ∧ mfRHS p sMin sMax Imin sigPmin (-(fMin * sBar)) = (0, 0)) ∧
      (∃ sigPmax : ℝ, 0 < sigPmax ∧ mfRHS p sMin sMax Imax sigPmax (-(fMax * sBar)) = (0, 0)) ∧
      Imax / Imin = mfDRRatio p rF fMin fMax ∧
      fMax / fMin < mfDRRatio p rF fMin fMax := by
    intro p sMin sMax fMin fMax hb hgam hkap hP hrho hNp hNm hdet hsMin hsLt
      rF sBar hfMin hfMin_le hfMax_gt hfMax_le
    dsimp only
    set a := mfThreshA p.beta p.gamC sMin
    set b := mfThreshB p.beta p.gamC sMax
    have hBp : 0 < mfBp p := by unfold mfBp; positivity
    have hAp : 0 ≤ mfAp p := by
      unfold mfAp
      have h1 : 0 ≤ p.Np - 1 := by linarith
      positivity
    have hAm : 0 ≤ mfAm p := by
      unfold mfAm
      have h1 : 0 ≤ p.Nm - 1 := by linarith
      positivity
    have hsBar_pos : 0 < sBar := by unfold sBar mfMeanS; linarith
    have hrF_gt1 : 1 < rF := (one_lt_div hsMin).mpr hsLt
    have hdiff_pos : 0 < Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax) := by
      have h1 : 1 - fMax < (rF - 1) / (rF + 1) := by
        have : 1 - 2 / (rF + 1) = (rF - 1) / (rF + 1) := by field_simp [show rF + 1 ≠ 0 by linarith]; ring
        linarith
      have h2 := Real.sqrt_lt_sqrt (by linarith) h1
      linarith
    have hImin_pos : 0 < mfDet p * (fMin * sBar) / (p.gamC * mfBp p) := by positivity
    have hImax_pos : 0 < (sBar / (p.gamC * mfBp p)) *
        (mfDet p * fMax + p.beta * (p.beta + mfAp p) *
          (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2) := by
      have hfMax_pos : 0 < fMax := lt_trans (div_pos (by norm_num) (by linarith)) hfMax_gt
      positivity
    have ha_neg : a < 0 := neg_lt_zero.mpr (div_pos (mul_pos hb hsMin) hgam)
    have hba : b < a := by
      simp only [a, b, mfThreshA, mfThreshB]
      have : p.beta * sMin / p.gamC < p.beta * sMax / p.gamC :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsLt hb) hgam
      linarith
    have hab_pos : 0 < a - b := by linarith
    refine ⟨hImin_pos, hImax_pos, ?_, ?_, ?_, ?_⟩
    · -- Exact equilibrium at Imin
      set Imin := mfDet p * (fMin * sBar) / (p.gamC * mfBp p)
      set sigM := -(fMin * sBar)
      set sigP := (p.beta + mfAm p) * (fMin * sBar) / mfBp p
      refine ⟨sigP, by positivity, ?_⟩
      unfold mfRHS
      dsimp only
      have huM : -p.kappa * p.P * (p.rho * p.Np * sigP + (p.Nm - 1) * sigM) =
          -(p.beta / p.gamC) * (fMin * sBar) := by
        dsimp only [sigP, sigM]
        unfold mfAm mfBp
        field_simp [ne_of_gt hgam, ne_of_gt hkap, ne_of_gt hP, ne_of_gt hrho,
          show p.Np ≠ 0 by linarith]
        ring
      have huP : -p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * sigM) + Imin =
          (p.beta / p.gamC) * sigP := by
        dsimp only [Imin, sigP, sigM]
        unfold mfDet mfAp mfAm mfBp mfBm
        field_simp [ne_of_gt hgam, ne_of_gt hkap, ne_of_gt hP, ne_of_gt hrho,
          show p.Np ≠ 0 by linarith]
        ring
      rw [huP, huM]
      have huP_ge : a ≤ (p.beta / p.gamC) * sigP := by
        have : 0 < (p.beta / p.gamC) * sigP := by positivity
        linarith
      have huM_ge : a ≤ -(p.beta / p.gamC) * (fMin * sBar) := by
        have hf_s : fMin * sBar ≤ sMin := by
          have hbar : sBar = sMin * (rF + 1) / 2 := by
            unfold sBar mfMeanS rF; field_simp [ne_of_gt hsMin]; ring
          rw [hbar]
          have h1 := mul_le_mul_of_nonneg_right hfMin_le (show 0 ≤ sMin * (rF + 1) / 2 by positivity)
          have h2 : 2 / (rF + 1) * (sMin * (rF + 1) / 2) = sMin := by
            field_simp [show rF + 1 ≠ 0 by linarith]
          linarith
        simp only [a, mfThreshA]
        have h1 := mul_le_mul_of_nonneg_left hf_s (le_of_lt (div_pos hb hgam))
        linarith [show p.beta * sMin / p.gamC = p.beta / p.gamC * sMin by ring]
      unfold phiExact
      dsimp only
      rw [if_pos huP_ge, if_pos huM_ge]
      ext <;> dsimp only <;> field_simp [ne_of_gt hgam] <;> ring
    · -- Exact equilibrium at Imax (quadratic saturation regime b <= uM < a)
      set Imax := (sBar / (p.gamC * mfBp p)) *
        (mfDet p * fMax + p.beta * (p.beta + mfAp p) *
          (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2)
      set sigM := -(fMax * sBar)
      set uM := b + Real.sqrt ((b ^ 2 - a ^ 2) * (1 - fMax))
      set sigP := -(p.gamC * uM + mfAm p * sigM) / mfBp p
      have hex_pack := mf_part5_excess hb hgam hsMin hsLt hfMax_gt hfMax_le
      have huM_lt_a : uM < a := hex_pack.2.1
      have hphi_uM : phiExact p.beta p.gamC sMin sMax uM = p.beta * sigM := hex_pack.2.2.1
      have hexcess_eq : p.beta * sigM - p.gamC * uM =
          p.beta * sBar * (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2 :=
        hex_pack.2.2.2
      have hsigP_pos : 0 < sigP := by
        dsimp only [sigP, sigM]
        have huM_neg : uM < 0 := lt_trans huM_lt_a ha_neg
        have h1 : 0 < -(p.gamC * uM) := neg_pos.mpr (mul_neg_of_pos_of_neg hgam huM_neg)
        have hfMax_pos : 0 < fMax := lt_trans (div_pos (by norm_num) (by linarith)) hfMax_gt
        have h2 : 0 ≤ mfAm p * (fMax * sBar) := by positivity
        exact div_pos (by linarith) hBp
      refine ⟨sigP, hsigP_pos, ?_⟩
      unfold mfRHS; dsimp only
      have huM_rhs : -p.kappa * p.P * (p.rho * p.Np * sigP + (p.Nm - 1) * sigM) = uM := by
        have hBsigP : mfBp p * sigP = -(p.gamC * uM + mfAm p * sigM) := by
          dsimp only [sigP]; field_simp [ne_of_gt hBp]
        have h1 : p.gamC * (-p.kappa * p.P * (p.rho * p.Np * sigP + (p.Nm - 1) * sigM)) =
            -(mfBp p * sigP + mfAm p * sigM) := by
          unfold mfBp mfAm; ring
        have h2 : p.gamC * (-p.kappa * p.P * (p.rho * p.Np * sigP + (p.Nm - 1) * sigM)) =
            p.gamC * uM := by rw [h1, hBsigP]; ring
        exact mul_left_cancel₀ (ne_of_gt hgam) h2
      have huP_rhs : -p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * sigM) + Imax =
          (p.beta / p.gamC) * sigP := by
        have hImax_alt : p.gamC * mfBp p * Imax =
            (p.beta + mfAp p) * (p.beta * sigM - p.gamC * uM) - mfDet p * sigM := by
          rw [hexcess_eq]
          dsimp only [Imax, sigM]
          field_simp [ne_of_gt hgam, ne_of_gt hBp]; ring
        have hBsigP : mfBp p * sigP = -(p.gamC * uM + mfAm p * sigM) := by
          dsimp only [sigP]; field_simp [ne_of_gt hBp]
        have hzero : mfBp p * (p.gamC * (-p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * sigM) + Imax) -
            p.beta * sigP) = 0 := by
          have hstep : mfBp p * (p.gamC * (-p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * sigM) + Imax) -
              p.beta * sigP) =
              -(p.beta + mfAp p) * (mfBp p * sigP) - mfBp p * mfBm p * sigM + p.gamC * mfBp p * Imax := by
            unfold mfAp mfBm; ring
          rw [hstep, hBsigP, hImax_alt]
          unfold mfDet; ring
        have hinner : p.gamC * (-p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * sigM) + Imax) -
            p.beta * sigP = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hBp)
        rw [show (p.beta / p.gamC) * sigP = p.beta * sigP / p.gamC by ring]
        exact (eq_div_iff (ne_of_gt hgam)).mpr (by linarith)
      rw [huM_rhs, huP_rhs, hphi_uM]
      have huP_ge : a ≤ (p.beta / p.gamC) * sigP := by
        have : 0 < (p.beta / p.gamC) * sigP := by positivity
        linarith
      ext
      · dsimp only; unfold phiExact; dsimp only; rw [if_pos huP_ge]
        field_simp [ne_of_gt hgam]; ring
      · dsimp only; ring
    · unfold mfDRRatio
      field_simp [ne_of_gt hgam, ne_of_gt hBp, ne_of_gt hdet, ne_of_gt hfMin, ne_of_gt hsBar_pos]
    · unfold mfDRRatio
      have hpos : 0 < (p.beta * (p.beta + mfAp p) / mfDet p) *
          ((Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2 / fMin) := by positivity
      linarith
private lemma mf_part6_dr_divergence :
    ∀ beta gamC P rho Np Nm sMin sMax fMin fMax : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ Np → 1 ≤ Nm →
      (Np - 1) * (Nm - 1) < rho ^ 2 * Np * Nm →
      0 < sMin → sMin < sMax →
      0 < fMin → fMin ≤ 2 / (sMax / sMin + 1) → 2 / (sMax / sMin + 1) < fMax → fMax ≤ 1 →
      ∀ B : ℝ, ∃ p0 : ℝ, 0 < p0 ∧ p0 < 1 ∧
        ∀ pLam : ℝ, p0 < pLam → pLam < 1 →
          B < dynamicRangeDB
            (mfDRRatio ⟨beta, gamC, pLam * mfKappaCrit beta gamC P rho Np Nm, P, rho, Np, Nm⟩
              (sMax / sMin) fMin fMax) := by
    intro beta gamC P rho Np Nm sMin sMax fMin fMax hb hgam hP hrho hNp hNm hcond
      hsMin hsLt hfMin hfMin_le hfMax_gt hfMax_le B
    set rF := sMax / sMin
    set D0 := Real.sqrt ((Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm)
    set mu1 := (D0 - (Np + Nm - 2)) / 2
    set mu2 := (D0 + (Np + Nm - 2)) / 2
    have hD0_gt : Np + Nm - 2 < D0 := by
      have hsq_lt : (Np + Nm - 2) ^ 2 < (Np - Nm) ^ 2 + 4 * rho ^ 2 * Np * Nm := by nlinarith
      have hnn : 0 ≤ Np + Nm - 2 := by linarith
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hmu1_pos : 0 < mu1 := by simp only [mu1]; linarith
    have hmu2_pos : 0 < mu2 := by simp only [mu2]; linarith
    have hkc_eq : mfKappaCrit beta gamC P rho Np Nm = beta / (gamC * P * mu1) := by
      unfold mfKappaCrit; dsimp only [D0, mu1]
      field_simp [ne_of_gt hgam, ne_of_gt hP, ne_of_gt hmu1_pos]
    set Kgeom := (Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax)) ^ 2 / fMin
    have hrF_gt1 : 1 < rF := (one_lt_div hsMin).mpr hsLt
    have hKgeom_pos : 0 < Kgeom := by
      have h1 : 1 - fMax < (rF - 1) / (rF + 1) := by
        have : 1 - 2 / (rF + 1) = (rF - 1) / (rF + 1) := by
          field_simp [show rF + 1 ≠ 0 by linarith]; ring
        linarith
      have h2 := Real.sqrt_lt_sqrt (by linarith) h1
      have h3 : 0 < Real.sqrt ((rF - 1) / (rF + 1)) - Real.sqrt (1 - fMax) := by linarith
      dsimp only [Kgeom]; positivity
    set C0 := Kgeom / (1 + mu2 / mu1)
    have hC0_pos : 0 < C0 := by positivity
    set E := Real.exp (max B 0 * Real.log 10 / 10) + 1
    have hE_pos : 0 < E := by positivity
    set p0 := max (1 / 2 : ℝ) (1 - C0 / E)
    have hp0_pos : 0 < p0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hp0_lt1 : p0 < 1 := by
      apply max_lt (by norm_num)
      have : 0 < C0 / E := div_pos hC0_pos hE_pos
      linarith
    refine ⟨p0, hp0_pos, hp0_lt1, ?_⟩
    intro pLam hp0_lt hp1_lt
    set p : MFParams := ⟨beta, gamC, pLam * mfKappaCrit beta gamC P rho Np Nm, P, rho, Np, Nm⟩
    have hpLam_pos : 0 < pLam := lt_trans hp0_pos hp0_lt
    have hdet_eq : mfDet p = beta ^ 2 * (1 - pLam) * (1 + (mu2 / mu1) * pLam) := by
      have hfac := mfDet_factor (beta := beta) (gamC := gamC)
        (kappa := pLam * mfKappaCrit beta gamC P rho Np Nm) (P := P) (rho := rho)
        (Np := Np) (Nm := Nm) (by linarith) (by linarith)
      change mfDet p = (beta - mu1 * (gamC * (pLam * mfKappaCrit beta gamC P rho Np Nm) * P)) *
        (beta + mu2 * (gamC * (pLam * mfKappaCrit beta gamC P rho Np Nm) * P)) at hfac
      rw [hfac, hkc_eq]
      field_simp [ne_of_gt hgam, ne_of_gt hP, ne_of_gt hmu1_pos]
    have hdet_pos : 0 < mfDet p := by rw [hdet_eq]; positivity
    have hdet_le : mfDet p ≤ beta ^ 2 * (1 - pLam) * (1 + mu2 / mu1) := by
      rw [hdet_eq]
      have h1 : 1 + (mu2 / mu1) * pLam ≤ 1 + mu2 / mu1 := by
        have : 0 < mu2 / mu1 := div_pos hmu2_pos hmu1_pos
        nlinarith
      have h2 : 0 ≤ beta ^ 2 * (1 - pLam) := by nlinarith [sq_pos_of_pos hb]
      exact mul_le_mul_of_nonneg_left h1 h2
    have hAp_nn : 0 ≤ mfAp p := by
      unfold mfAp; dsimp only [p]; rw [hkc_eq]
      have h1 : 0 ≤ Np - 1 := by linarith
      positivity
    have hratio_gt : Real.exp (max B 0 * Real.log 10 / 10) < mfDRRatio p rF fMin fMax := by
      change Real.exp (max B 0 * Real.log 10 / 10) <
        fMax / fMin + (beta * (beta + mfAp p) / mfDet p) * Kgeom
      have hterm1 : 0 < fMax / fMin := by
        have hfm : 0 < fMax := lt_trans (div_pos (by norm_num) (by linarith)) hfMax_gt
        positivity
      have hbound1 : C0 / (1 - pLam) ≤ (beta * (beta + mfAp p) / mfDet p) * Kgeom := by
        have hstep1 : beta ^ 2 / (beta ^ 2 * (1 - pLam) * (1 + mu2 / mu1)) ≤
            beta * (beta + mfAp p) / mfDet p := by
          rw [div_le_div_iff₀ (by positivity) hdet_pos]
          have ha : beta ^ 2 * mfDet p ≤ beta ^ 2 * (beta ^ 2 * (1 - pLam) * (1 + mu2 / mu1)) :=
            mul_le_mul_of_nonneg_left hdet_le (sq_nonneg beta)
          have hb_le : beta ^ 2 ≤ beta * (beta + mfAp p) := by nlinarith
          have hc : beta ^ 2 * (beta ^ 2 * (1 - pLam) * (1 + mu2 / mu1)) ≤
              beta * (beta + mfAp p) * (beta ^ 2 * (1 - pLam) * (1 + mu2 / mu1)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
          exact le_trans ha hc
        have hstep2 : C0 / (1 - pLam) =
            beta ^ 2 / (beta ^ 2 * (1 - pLam) * (1 + mu2 / mu1)) * Kgeom := by
          dsimp only [C0]
          field_simp [ne_of_gt hb, show 1 - pLam ≠ 0 by linarith,
            show 1 + mu2 / mu1 ≠ 0 by positivity]
        rw [hstep2]
        exact mul_le_mul_of_nonneg_right hstep1 (le_of_lt hKgeom_pos)
      have hbound2 : E < C0 / (1 - pLam) := by
        have h1 : 1 - C0 / E < pLam := lt_of_le_of_lt (le_max_right _ _) hp0_lt
        have h2 : 1 - pLam < C0 / E := by linarith
        have h3 : (1 - pLam) * E < C0 := (lt_div_iff₀ hE_pos).mp h2
        exact (lt_div_iff₀ (by linarith : 0 < 1 - pLam)).mpr (by rw [mul_comm]; exact h3)
      have hE_gt : Real.exp (max B 0 * Real.log 10 / 10) < E := by dsimp only [E]; linarith
      calc Real.exp (max B 0 * Real.log 10 / 10) < E := hE_gt
        _ < C0 / (1 - pLam) := hbound2
        _ ≤ (beta * (beta + mfAp p) / mfDet p) * Kgeom := hbound1
        _ < fMax / fMin + (beta * (beta + mfAp p) / mfDet p) * Kgeom := lt_add_of_pos_left _ hterm1
    unfold dynamicRangeDB
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hlog_gt : max B 0 * Real.log 10 / 10 < Real.log (mfDRRatio p rF fMin fMax) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hratio_gt
      rwa [Real.log_exp] at h1
    have hdiv_gt : max B 0 / 10 < Real.log (mfDRRatio p rF fMin fMax) / Real.log 10 := by
      rw [lt_div_iff₀ hlog10_pos]; linarith
    have hB_le : B ≤ max B 0 := le_max_left B 0
    linarith
private lemma mf_part7_homogeneity :
    ∀ p : MFParams, ∀ s0 fMin fMax : ℝ,
      0 < p.beta → 0 < p.gamC → 0 < p.kappa → 0 < p.P → 0 < p.rho →
      1 ≤ p.Np → 1 ≤ p.Nm → 0 < mfDet p →
      0 < s0 → 0 < fMin → fMin < fMax → fMax < 1 →
      let Imin := mfDet p * (fMin * s0) / (p.gamC * mfBp p)
      let Imax := mfDet p * (fMax * s0) / (p.gamC * mfBp p)
      (∃ sigPmin : ℝ, 0 < sigPmin ∧ mfRHS p s0 s0 Imin sigPmin (-(fMin * s0)) = (0, 0)) ∧
      (∃ sigPmax : ℝ, 0 < sigPmax ∧ mfRHS p s0 s0 Imax sigPmax (-(fMax * s0)) = (0, 0)) ∧
      Imax / Imin = fMax / fMin := by
    intro p s0 fMin fMax hb hgam hkap hP hrho hNp hNm hdet hs0 hfMin hfLt hfMax_lt
    dsimp only
    have hBp : 0 < mfBp p := by unfold mfBp; positivity
    have hAm : 0 ≤ mfAm p := by
      unfold mfAm
      have h1 : 0 ≤ p.Nm - 1 := by linarith
      positivity
    have hlin_eq : ∀ f : ℝ, 0 < f → f < 1 →
        let I := mfDet p * (f * s0) / (p.gamC * mfBp p)
        ∃ sigP : ℝ, 0 < sigP ∧ mfRHS p s0 s0 I sigP (-(f * s0)) = (0, 0) := by
      intro f hf hf1
      dsimp only
      set sigP := (p.beta + mfAm p) * (f * s0) / mfBp p
      refine ⟨sigP, by positivity, ?_⟩
      unfold mfRHS; dsimp only
      have huM : -p.kappa * p.P * (p.rho * p.Np * sigP + (p.Nm - 1) * -(f * s0)) =
          -(p.beta / p.gamC) * (f * s0) := by
        dsimp only [sigP]; unfold mfAm mfBp
        field_simp [ne_of_gt hgam, ne_of_gt hkap, ne_of_gt hP, ne_of_gt hrho,
          show p.Np ≠ 0 by linarith]; ring
      have huP : -p.kappa * p.P * ((p.Np - 1) * sigP + p.rho * p.Nm * -(f * s0)) +
          mfDet p * (f * s0) / (p.gamC * mfBp p) = (p.beta / p.gamC) * sigP := by
        dsimp only [sigP]; unfold mfDet mfAp mfAm mfBp mfBm
        field_simp [ne_of_gt hgam, ne_of_gt hkap, ne_of_gt hP, ne_of_gt hrho,
          show p.Np ≠ 0 by linarith]; ring
      rw [huP, huM]
      have ha_le1 : mfThreshA p.beta p.gamC s0 ≤ (p.beta / p.gamC) * sigP := by
        unfold mfThreshA
        have h1 : 0 < p.beta * s0 / p.gamC := by positivity
        have h2 : 0 < (p.beta / p.gamC) * sigP := by positivity
        linarith
      have ha_le2 : mfThreshA p.beta p.gamC s0 ≤ -(p.beta / p.gamC) * (f * s0) := by
        unfold mfThreshA
        have h1 : f * s0 < s0 := by nlinarith
        have h2 := mul_lt_mul_of_pos_left h1 (div_pos hb hgam)
        linarith [show p.beta * s0 / p.gamC = p.beta / p.gamC * s0 by ring]
      unfold phiExact; dsimp only
      rw [if_pos ha_le1, if_pos ha_le2]
      ext <;> dsimp only <;> field_simp [ne_of_gt hgam] <;> ring
    refine ⟨hlin_eq fMin hfMin (lt_trans hfLt hfMax_lt),
      hlin_eq fMax (lt_trans hfMin hfLt) hfMax_lt, ?_⟩
    field_simp [ne_of_gt hdet, ne_of_gt hgam, ne_of_gt hBp, ne_of_gt hs0, ne_of_gt hfMin]
private lemma mf_part8_weak_dip :
    ∀ beta gamC P rho Np Nm : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ Np → 1 < Nm →
    ∃ k0 : ℝ, 0 < k0 ∧ ∀ kappa : ℝ, 0 < kappa → kappa < k0 →
      let p : MFParams := ⟨beta, gamC, kappa, P, rho, Np, Nm⟩
      0 < mfDet p ∧ p.beta * (p.beta + mfAp p) / mfDet p < 1 := by
    intro beta gamC P rho Np Nm hb hgam hP hrho hNp hNm
    set k0 := beta * (Nm - 1) / (gamC * P * (rho ^ 2 * Np * Nm + 1))
    have hk0_pos : 0 < k0 := by
      have : 0 < Nm - 1 := by linarith
      have : 0 < rho ^ 2 * Np * Nm + 1 := by positivity
      positivity
    refine ⟨k0, hk0_pos, ?_⟩
    intro kappa hkap hk_lt
    dsimp only
    set p : MFParams := ⟨beta, gamC, kappa, P, rho, Np, Nm⟩
    have hdiff : mfDet p - p.beta * (p.beta + mfAp p) =
        gamC * P * kappa * (beta * (Nm - 1) +
          gamC * P * kappa * ((Np - 1) * (Nm - 1) - rho ^ 2 * Np * Nm)) := by
      unfold mfDet mfAp mfAm mfBp mfBm; dsimp only [p]; ring
    have hinner : 0 < beta * (Nm - 1) +
        gamC * P * kappa * ((Np - 1) * (Nm - 1) - rho ^ 2 * Np * Nm) := by
      have h1 : gamC * P * kappa * (rho ^ 2 * Np * Nm + 1) < beta * (Nm - 1) := by
        have := (lt_div_iff₀ (show 0 < gamC * P * (rho ^ 2 * Np * Nm + 1) by positivity)).mp hk_lt
        linarith
      have h2 : 0 ≤ (Np - 1) * (Nm - 1) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 < gamC * P * kappa := by positivity
      nlinarith
    have hdiff_pos : 0 < mfDet p - p.beta * (p.beta + mfAp p) := by
      rw [hdiff]; exact mul_pos (by positivity) hinner
    have hAp : 0 ≤ mfAp p := by
      unfold mfAp; dsimp only [p]
      have h1 : 0 ≤ Np - 1 := by linarith
      positivity
    have hbb_pos : 0 < p.beta * (p.beta + mfAp p) := by dsimp only [p]; positivity
    have hdet_pos : 0 < mfDet p := by linarith
    exact ⟨hdet_pos, (div_lt_one hdet_pos).mpr (by linarith)⟩
private lemma mf_part9_supercritical :
    ∀ beta gamC P rho M sMin sMax pLam : ℝ,
      0 < beta → 0 < gamC → 0 < P → 0 < rho → 1 ≤ M → M - 1 < rho * M →
      0 < sMin → sMin < sMax → 1 < pLam →
    let kc := mfKappaCrit beta gamC P rho M M
    let p : MFParams := ⟨beta, gamC, pLam * kc, P, rho, M, M⟩
    let a := mfThreshA beta gamC sMin
    0 < mfEig1 p ∧
    (∀ sigP sigM : ℝ,
      a ≤ -p.kappa * P * ((M - 1) * sigP + rho * M * sigM) →
      a ≤ -p.kappa * P * (rho * M * sigP + (M - 1) * sigM) →
      mfRHS p sMin sMax 0 sigP sigM = (0, 0) →
      sigP = 0 ∧ sigM = 0) ∧
    (∃ sigP sigM : ℝ,
      0 < sigP ∧ sigM < -sMin ∧
      mfRHS p sMin sMax 0 sigP sigM = (0, 0) ∧
      mfRHS p sMin sMax 0 sigM sigP = (0, 0)) := by
    intro beta gamC P rho M sMin sMax pLam hb hgam hP hrho hM hcond hsMin hsLt hpLam
    dsimp only
    have hdenom : 0 < rho * M - (M - 1) := by linarith
    have hkc : mfKappaCrit beta gamC P rho M M = beta / (gamC * P * (rho * M - (M - 1))) :=
      mfKappaCrit_symm (by linarith) (le_of_lt hrho)
    set kc := mfKappaCrit beta gamC P rho M M
    set p : MFParams := ⟨beta, gamC, pLam * kc, P, rho, M, M⟩
    set a := mfThreshA beta gamC sMin
    set b := mfThreshB beta gamC sMax
    set sBar := mfMeanS sMin sMax
    have hkc_pos : 0 < kc := by rw [hkc]; positivity
    have hkap_pos : 0 < p.kappa := mul_pos (by linarith) hkc_pos
    set At := mfAp p
    set Bt := mfBp p
    have hAm_eq : mfAm p = At := rfl
    have hBm_eq : mfBm p = Bt := rfl
    have hAt_nn : 0 ≤ At := by
      unfold At mfAp; dsimp only [p]
      have h1 : 0 ≤ M - 1 := by linarith
      positivity
    have hBt_pos : 0 < Bt := by unfold Bt mfBp; dsimp only [p]; positivity
    have hBA : Bt - At = pLam * beta := by
      unfold Bt At mfBp mfAp; dsimp only [p]; rw [hkc]
      field_simp [ne_of_gt hgam, ne_of_gt hP, ne_of_gt hdenom]
    have hdet_neg : mfDet p < 0 := by
      unfold mfDet; rw [hAm_eq, hBm_eq]
      have hfac : (beta + At) * (beta + At) - Bt * Bt = (beta + At - Bt) * (beta + At + Bt) := by ring
      change (beta + At) * (beta + At) - Bt * Bt < 0
      rw [hfac]
      have hba_lt : beta + At - Bt < 0 := by
        have h1 : beta < pLam * beta := by
          have := mul_lt_mul_of_pos_right hpLam hb
          linarith
        linarith
      exact mul_neg_of_neg_of_pos hba_lt (by linarith)
    have hc := mf_spectral_core p hb hgam hkap_pos hP hrho hM hM
    have hl1_pos : 0 < mfEig1 p := hc.2.2.2.2.2.2.2.2.mpr hdet_neg
    have hba : b < a := by
      simp only [a, b, mfThreshA, mfThreshB]
      have : beta * sMin / gamC < beta * sMax / gamC :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsLt hb) hgam
      linarith
    have ha_neg : a < 0 := neg_lt_zero.mpr (div_pos (mul_pos hb hsMin) hgam)
    have hb_neg : b < 0 := lt_trans hba ha_neg
    have hab_pos : 0 < a - b := by linarith
    have hsBar_eq : beta * sBar = -(gamC * (a + b) / 2) := by
      simp only [a, b, sBar, mfThreshA, mfThreshB, mfMeanS]
      field_simp [ne_of_gt hgam]; ring
    refine ⟨hl1_pos, ?_, ?_⟩
    · -- Only (0, 0) in the linear zone
      intro sigP sigM huP huM hrhs
      unfold mfRHS at hrhs
      dsimp only [p] at hrhs
      rw [add_zero] at hrhs
      have hr1 : -beta * sigP + phiExact beta gamC sMin sMax
          (-p.kappa * P * ((M - 1) * sigP + rho * M * sigM)) = 0 := congr_arg Prod.fst hrhs
      have hr2 : -beta * sigM + phiExact beta gamC sMin sMax
          (-p.kappa * P * (rho * M * sigP + (M - 1) * sigM)) = 0 := congr_arg Prod.snd hrhs
      unfold phiExact at hr1 hr2; dsimp only at hr1 hr2
      rw [if_pos huP] at hr1
      rw [if_pos huM] at hr2
      have he1 : (beta + At) * sigP + Bt * sigM = 0 := by
        unfold At Bt mfAp mfBp; dsimp only [p]; linarith
      have he2 : Bt * sigP + (beta + At) * sigM = 0 := by
        unfold At Bt mfAp mfBp; dsimp only [p]; linarith
      have hdet_ne : (beta + At) ^ 2 - Bt ^ 2 ≠ 0 := by
        have : mfDet p = (beta + At) ^ 2 - Bt ^ 2 := by
          unfold mfDet; rw [hAm_eq, hBm_eq]; dsimp only [p]; ring
        linarith
      have hsp : ((beta + At) ^ 2 - Bt ^ 2) * sigP = 0 := by
        calc ((beta + At) ^ 2 - Bt ^ 2) * sigP
            = (beta + At) * ((beta + At) * sigP + Bt * sigM) -
                Bt * (Bt * sigP + (beta + At) * sigM) := by ring
          _ = (beta + At) * 0 - Bt * 0 := by rw [he1, he2]
          _ = 0 := by ring
      have hsm : ((beta + At) ^ 2 - Bt ^ 2) * sigM = 0 := by
        calc ((beta + At) ^ 2 - Bt ^ 2) * sigM
            = (beta + At) * (Bt * sigP + (beta + At) * sigM) -
                Bt * ((beta + At) * sigP + Bt * sigM) := by ring
          _ = (beta + At) * 0 - Bt * 0 := by rw [he1, he2]
          _ = 0 := by ring
      exact ⟨(mul_eq_zero.mp hsp).resolve_left hdet_ne,
        (mul_eq_zero.mp hsm).resolve_left hdet_ne⟩
    · -- Exact pair of symmetric nontrivial equilibria
      set r := (Bt ^ 2 - At * (beta + At)) / (beta + At)
      have hr_gt_beta : beta < r := by
        dsimp only [r]
        rw [lt_div_iff₀ (by linarith)]
        have : Bt ^ 2 - (beta + At) ^ 2 = -mfDet p := by
          unfold mfDet; rw [hAm_eq, hBm_eq]; dsimp only [p]; ring
        linarith
      have hr_pos : 0 < r := lt_trans hb hr_gt_beta
      set eps := 1 - beta / r
      have heps_pos : 0 < eps := by
        dsimp only [eps]; rw [sub_pos, div_lt_one hr_pos]; exact hr_gt_beta
      have heps_lt1 : eps < 1 := by
        dsimp only [eps]; have : 0 < beta / r := div_pos hb hr_pos; linarith
      set epsSat := (a - b) / (-2 * b)
      have hsym_rhs : ∀ sigP sigM : ℝ,
          mfRHS p sMin sMax 0 sigP sigM = (0, 0) → mfRHS p sMin sMax 0 sigM sigP = (0, 0) := by
        intro sigP sigM h
        unfold mfRHS at h ⊢; dsimp only [p] at h ⊢
        rw [add_zero] at h ⊢
        have h1 := congr_arg Prod.fst h
        have h2 := congr_arg Prod.snd h
        ext <;> dsimp only
        · convert h2 using 2; ring
        · convert h1 using 2; ring
      have hbuild_uP : ∀ sigM : ℝ,
          -p.kappa * P * ((M - 1) * (-(Bt / (beta + At)) * sigM) + rho * M * sigM) =
            (beta / gamC) * (-(Bt / (beta + At)) * sigM) := fun sigM => by
        have hden_ne : beta + At ≠ 0 := ne_of_gt (by linarith)
        have hlin : gamC * (-p.kappa * P * ((M - 1) * (-(Bt / (beta + At)) * sigM) + rho * M * sigM)) =
            -(At * (-(Bt / (beta + At)) * sigM) + Bt * sigM) := by
          unfold At Bt mfAp mfBp; dsimp only [p]; ring
        have h1 : -(At * (-(Bt / (beta + At)) * sigM) + Bt * sigM) =
            beta * (-(Bt / (beta + At)) * sigM) := by
          field_simp [hden_ne]; ring
        have h2 : gamC * (-p.kappa * P * ((M - 1) * (-(Bt / (beta + At)) * sigM) + rho * M * sigM)) =
            beta * (-(Bt / (beta + At)) * sigM) := by rw [hlin, h1]
        rw [show (beta / gamC) * (-(Bt / (beta + At)) * sigM) =
            beta * (-(Bt / (beta + At)) * sigM) / gamC by ring]
        exact (eq_div_iff (ne_of_gt hgam)).mpr (by linarith)
      have hbuild_uM : ∀ sigM : ℝ,
          -p.kappa * P * (rho * M * (-(Bt / (beta + At)) * sigM) + (M - 1) * sigM) =
            (r / gamC) * sigM := fun sigM => by
        have hden_ne : beta + At ≠ 0 := ne_of_gt (by linarith)
        have hlin : gamC * (-p.kappa * P * (rho * M * (-(Bt / (beta + At)) * sigM) + (M - 1) * sigM)) =
            -(Bt * (-(Bt / (beta + At)) * sigM) + At * sigM) := by
          unfold At Bt mfAp mfBp; dsimp only [p]; ring
        have h1 : -(Bt * (-(Bt / (beta + At)) * sigM) + At * sigM) = r * sigM := by
          dsimp only [r]; field_simp [hden_ne]; ring
        have h2 : gamC * (-p.kappa * P * (rho * M * (-(Bt / (beta + At)) * sigM) + (M - 1) * sigM)) =
            r * sigM := by rw [hlin, h1]
        rw [show (r / gamC) * sigM = r * sigM / gamC by ring]
        exact (eq_div_iff (ne_of_gt hgam)).mpr (by linarith)
      by_cases hsat : epsSat ≤ eps
      · -- Saturated branch: sigM = -sBar
        set sigM := -sBar
        set sigP := -(Bt / (beta + At)) * sigM
        have hsigM_lt : sigM < -sMin := by unfold sigM sBar mfMeanS; linarith
        have hsigP_pos : 0 < sigP := by
          dsimp only [sigP, sigM]
          have hsBar_pos : 0 < sBar := by unfold sBar mfMeanS; linarith
          have hrat_pos : 0 < Bt / (beta + At) := div_pos hBt_pos (by linarith)
          rw [show -(Bt / (beta + At)) * -sBar = (Bt / (beta + At)) * sBar by ring]
          exact mul_pos hrat_pos hsBar_pos
        have huM_le_b : (r / gamC) * sigM ≤ b := by
          have h1 : (a - b) / (-2 * b) ≤ 1 - beta / r := hsat
          have h2 : beta / r ≤ 1 - (a - b) / (-2 * b) := by linarith
          have h3 : 1 - (a - b) / (-2 * b) = -(a + b) / (-2 * b) := by
            field_simp [ne_of_lt hb_neg]; ring
          rw [h3] at h2
          have h4 : beta * (-2 * b) ≤ r * (-(a + b)) := by
            have := (div_le_div_iff₀ hr_pos (by linarith : 0 < -2 * b)).mp h2
            linarith
          have h5 : r * (-(a + b) / 2) ≥ beta * (-b) := by linarith
          have h6 : -(a + b) / 2 = beta * sBar / gamC := by
            rw [hsBar_eq]; field_simp [ne_of_gt hgam]
          rw [h6] at h5
          have h7 : r * sBar / gamC ≥ -b := by
            have h8 : beta * (r * sBar / gamC) ≥ beta * (-b) := by
              rw [show beta * (r * sBar / gamC) = r * (beta * sBar / gamC) by ring]
              exact h5
            exact le_of_mul_le_mul_left h8 hb
          dsimp only [sigM]
          linarith [show r / gamC * (-sBar) = -(r * sBar / gamC) by ring]
        have hrhs : mfRHS p sMin sMax 0 sigP sigM = (0, 0) := by
          unfold mfRHS; dsimp only [p]; rw [add_zero]
          have huP_eq : -(pLam * kc) * P * ((M - 1) * sigP + rho * M * sigM) = (beta / gamC) * sigP :=
            hbuild_uP sigM
          have huM_eq : -(pLam * kc) * P * (rho * M * sigP + (M - 1) * sigM) = (r / gamC) * sigM :=
            hbuild_uM sigM
          rw [huP_eq, huM_eq]
          have huP_ge : a ≤ (beta / gamC) * sigP := by
            have : 0 < (beta / gamC) * sigP := by positivity
            linarith
          ext
          · dsimp only; unfold phiExact; dsimp only; rw [if_pos huP_ge]
            field_simp [ne_of_gt hgam]; ring
          · dsimp only; unfold phiExact; dsimp only
            by_cases heqb : (r / gamC) * sigM = b
            · rw [heqb, if_neg (not_le.mpr hba), if_pos (le_refl b)]
              dsimp only [sigM]; ring
            · have hltb : (r / gamC) * sigM < b := lt_of_le_of_ne huM_le_b heqb
              rw [if_neg (not_le.mpr (lt_trans hltb hba)), if_neg (not_le.mpr hltb)]
              dsimp only [sigM]; ring
        exact ⟨sigP, sigM, hsigP_pos, hsigM_lt, hrhs, hsym_rhs sigP sigM hrhs⟩
      · -- Partial-silencing branch: 0 < eps < epsSat
        push Not at hsat
        set y := (a - b) * eps + Real.sqrt (((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps)
        have hrad_pos : 0 < ((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps := by
          have h1 : 0 ≤ ((a - b) * eps) ^ 2 := sq_nonneg _
          have h2 : 0 < 2 * (a - b) * (-a) * eps := by
            have : 0 < -a := by linarith
            positivity
          linarith
        have hy_pos : 0 < y := by
          dsimp only [y]
          have h1 : 0 < (a - b) * eps := mul_pos hab_pos heps_pos
          have h2 : 0 < Real.sqrt (((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps) :=
            Real.sqrt_pos.mpr hrad_pos
          linarith
        have hy_lt : y < a - b := by
          dsimp only [y]
          have hsq : ((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps < ((a - b) * (1 - eps)) ^ 2 := by
            have h1 : eps * (-2 * b) < a - b := (lt_div_iff₀ (by linarith : 0 < -2 * b)).mp hsat
            have hdiff : ((a - b) * (1 - eps)) ^ 2 -
                (((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps) =
                (a - b) * ((a - b) - eps * (-2 * b)) := by ring
            have hpos := mul_pos hab_pos (by linarith : 0 < (a - b) - eps * (-2 * b))
            linarith
          have hrt := Real.sqrt_lt_sqrt (le_of_lt hrad_pos) hsq
          rw [Real.sqrt_sq (mul_nonneg (le_of_lt hab_pos) (by linarith))] at hrt
          linarith
        have hy_quad : y ^ 2 = 2 * (a - b) * eps * (y - a) := by
          have hsq : (y - (a - b) * eps) ^ 2 =
              ((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps := by
            have hsub : y - (a - b) * eps =
                Real.sqrt (((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps) := by
              dsimp only [y]; ring
            rw [hsub, Real.sq_sqrt (le_of_lt hrad_pos)]
          have hexp : y ^ 2 - 2 * (a - b) * eps * y + ((a - b) * eps) ^ 2 =
              ((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps := by
            linarith [show (y - (a - b) * eps) ^ 2 =
              y ^ 2 - 2 * (a - b) * eps * y + ((a - b) * eps) ^ 2 by ring]
          have hgoal : y ^ 2 - 2 * (a - b) * eps * (y - a) =
              (y ^ 2 - 2 * (a - b) * eps * y + ((a - b) * eps) ^ 2) -
                (((a - b) * eps) ^ 2 + 2 * (a - b) * (-a) * eps) := by ring
          linarith
        set uM := a - y
        set sigM := (gamC / r) * uM
        set sigP := -(Bt / (beta + At)) * sigM
        have huM_lt_a : uM < a := by dsimp only [uM]; linarith
        have huM_gt_b : b < uM := by dsimp only [uM]; linarith
        have hphi_eq : phiExact beta gamC sMin sMax uM = beta * sigM := by
          unfold phiExact; dsimp only
          rw [if_neg (not_le.mpr huM_lt_a), if_pos (le_of_lt huM_gt_b)]
          rw [hsBar_eq]
          have h1 : (gamC / (a - b)) * ((uM - b) ^ 2 / 2) - -(gamC * (a + b) / 2) =
              gamC * uM + gamC / (2 * (a - b)) * (a - uM) ^ 2 := by
            field_simp [ne_of_gt hab_pos]; ring
          rw [h1]
          have h2 : a - uM = y := by dsimp only [uM]; ring
          rw [h2, hy_quad]
          have h3 : y - a = -uM := by dsimp only [uM]; ring
          rw [h3]
          dsimp only [sigM, eps]
          field_simp [ne_of_gt hab_pos, ne_of_gt hr_pos]; ring
        have hsigM_lt : sigM < -sMin := by
          have hphi_lt : phiExact beta gamC sMin sMax uM < gamC * a := by
            unfold phiExact; dsimp only
            rw [if_neg (not_le.mpr huM_lt_a), if_pos (le_of_lt huM_gt_b), hsBar_eq]
            have h1 : (gamC / (a - b)) * ((uM - b) ^ 2 / 2) - -(gamC * (a + b) / 2) - gamC * a =
                -(gamC / (2 * (a - b))) * ((a - b) ^ 2 - (uM - b) ^ 2) := by
              field_simp [ne_of_gt hab_pos]; ring
            have h2 : 0 < (a - b) ^ 2 - (uM - b) ^ 2 := by
              rw [show (a - b) ^ 2 - (uM - b) ^ 2 = (a - uM) * ((a - b) + (uM - b)) by ring]
              exact mul_pos (by linarith) (by linarith)
            have h3 : 0 < gamC / (2 * (a - b)) * ((a - b) ^ 2 - (uM - b) ^ 2) := by positivity
            linarith
          rw [hphi_eq] at hphi_lt
          have hga : gamC * a = -(beta * sMin) := by
            simp only [a, mfThreshA]; field_simp [ne_of_gt hgam]
          rw [hga] at hphi_lt
          exact lt_of_mul_lt_mul_left (by linarith : beta * sigM < beta * (-sMin)) (le_of_lt hb)
        have hsigP_pos : 0 < sigP := by
          dsimp only [sigP]
          have hsigM_neg : sigM < 0 := by linarith
          have h1 : 0 < Bt / (beta + At) := div_pos hBt_pos (by linarith)
          exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr h1) hsigM_neg
        have hrhs : mfRHS p sMin sMax 0 sigP sigM = (0, 0) := by
          unfold mfRHS; dsimp only [p]; rw [add_zero]
          have huP_eq : -(pLam * kc) * P * ((M - 1) * sigP + rho * M * sigM) = (beta / gamC) * sigP :=
            hbuild_uP sigM
          have huM_eq : -(pLam * kc) * P * (rho * M * sigP + (M - 1) * sigM) = (r / gamC) * sigM :=
            hbuild_uM sigM
          have huM_simp : (r / gamC) * sigM = uM := by
            dsimp only [sigM]; field_simp [ne_of_gt hgam, ne_of_gt hr_pos]
          rw [huP_eq, huM_eq, huM_simp, hphi_eq]
          have huP_ge : a ≤ (beta / gamC) * sigP := by
            have : 0 < (beta / gamC) * sigP := by positivity
            linarith
          ext
          · dsimp only; unfold phiExact; dsimp only; rw [if_pos huP_ge]
            field_simp [ne_of_gt hgam]; ring
          · dsimp only; ring
        exact ⟨sigP, sigM, hsigP_pos, hsigM_lt, hrhs, hsym_rhs sigP sigM hrhs⟩

theorem solution_mean_field_bifurcation_gain_erratum_and_dynamic_range :
    StatementMeanFieldBifurcationGainErratumAndDynamicRange :=
  ⟨mf_parts1_to_4.1, mf_parts1_to_4.2.1, mf_parts1_to_4.2.2.1, mf_parts1_to_4.2.2.2,
    mf_part5_dr_fixed_points, mf_part6_dr_divergence, mf_part7_homogeneity,
    mf_part8_weak_dip, mf_part9_supercritical⟩

end BioProblems.MultiscaleInhibitoryBifurcation
