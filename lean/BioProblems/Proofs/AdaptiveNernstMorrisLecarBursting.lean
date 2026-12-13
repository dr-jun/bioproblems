import BioProblems.Statements.AdaptiveNernstMorrisLecarBursting

/-!
# Verified Proofs for Adaptive Nernst Morris–Lecar Bursting & FHN Time Rescaling

Machine-checked Lean 4 proofs for Meier SR, Lancaster JL & Starobin JM (2015), *PLoS ONE*
10(3):e0122401 (`PMC4379183`):
1. `solution_charge_depletion_and_morris_lecar_convex_hull`
2. `solution_adaptive_nernst_removable_singularity_and_shift`
3. `solution_cable_diffusion_scaling_and_fhn_time_rescaling`
-/

namespace BioProblems.Proofs.AdaptiveNernstMorrisLecarBursting

open BioProblems.Statements.AdaptiveNernstMorrisLecarBursting

private lemma tanh_bounds (x : ℝ) : -1 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < (Real.exp x + Real.exp (-x)) / 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

private lemma half_one_add_tanh_eq_inv (x : ℝ) :
    (1 + Real.tanh x) / 2 = (1 + Real.exp (-(2 * x)))⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden1 : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := ne_of_gt (by linarith)
  have hden2 : 1 + Real.exp (-(2 * x)) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-(2 * x))])
  have hexp : Real.exp (-(2 * x)) = Real.exp (-x) * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have hx_ne : Real.exp x ≠ 0 := ne_of_gt h1
  field_simp [hden1, hden2, hx_ne]
  ring

theorem solution_charge_depletion_and_morris_lecar_convex_hull :
    TargetChargeDepletionAndMorrisLecarConvexHull := by
  refine ⟨?_, ?_, ?_⟩
  · intro V C F M d L _hV _hC hF hM hd hL
    unfold surfaceCharge internalCharge
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hF_ne : F ≠ 0 := ne_of_gt hF
    have hM_ne : M ≠ 0 := ne_of_gt hM
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hL_ne : L ≠ 0 := ne_of_gt hL
    field_simp [hpi, hF_ne, hM_ne, hd_ne, hL_ne]
  · intro V C F M d1 d2 L hV hC hF hM hd1 hlt hL
    have hd2 : 0 < d2 := lt_trans hd1 hlt
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hF_ne : F ≠ 0 := ne_of_gt hF
    have hM_ne : M ≠ 0 := ne_of_gt hM
    have hL_ne : L ≠ 0 := ne_of_gt hL
    have hrew1 : surfaceCharge V C d1 L / internalCharge F M d1 L = (4 * V * C / (F * M)) * (1 / d1) := by
      unfold surfaceCharge internalCharge
      field_simp [hpi, hF_ne, hM_ne, ne_of_gt hd1, hL_ne]
    have hrew2 : surfaceCharge V C d2 L / internalCharge F M d2 L = (4 * V * C / (F * M)) * (1 / d2) := by
      unfold surfaceCharge internalCharge
      field_simp [hpi, hF_ne, hM_ne, ne_of_gt hd2, hL_ne]
    rw [hrew1, hrew2]
    have hbeta : 0 < 4 * V * C / (F * M) := div_pos (by positivity) (mul_pos hF hM)
    have hinv : 1 / d2 < 1 / d1 := one_div_lt_one_div_of_lt hd1 hlt
    exact mul_lt_mul_of_pos_left hinv hbeta
  · intro p hp V W hW
    rcases hp with ⟨_, hphi, hgCa, hgK, hgL, _, _⟩
    have hm_b := tanh_bounds ((V - p.V1) / p.V2)
    have hw_b := tanh_bounds ((V - p.V3) / p.V4)
    have hm_pos : 0 < mInf p V := by unfold mInf; linarith
    have hm_lt1 : mInf p V < 1 := by unfold mInf; linarith
    have hw_pos : 0 < wInf p V := by unfold wInf; linarith
    have hw_lt1 : wInf p V < 1 := by unfold wInf; linarith
    have hcosh_ge : 1 ≤ Real.cosh ((V - p.V3) / (2 * p.V4)) :=
      Real.one_le_cosh _
    have htau_ge : 1 / p.phi ≤ tauW p V := by
      unfold tauW
      exact div_le_div_of_nonneg_right hcosh_ge (le_of_lt hphi)
    have htau_pos : 0 < tauW p V := lt_of_lt_of_le (div_pos one_pos hphi) htau_ge
    have hg_pos : 0 < gEff p V W := by
      unfold gEff
      have h1 : 0 < p.gCa * mInf p V := mul_pos hgCa hm_pos
      have h2 : 0 ≤ p.gK * W := mul_nonneg (le_of_lt hgK) hW
      linarith
    have hlo : min p.VCa (min p.VK p.VL) ≤ vEq p V W := by
      unfold vEq
      rw [le_div_iff₀ hg_pos]
      set mV : ℝ := min p.VCa (min p.VK p.VL)
      have hCa : mV ≤ p.VCa := min_le_left _ _
      have hK : mV ≤ p.VK := le_trans (min_le_right _ _) (min_le_left _ _)
      have hL : mV ≤ p.VL := le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 : mV * (p.gCa * mInf p V) ≤ p.gCa * mInf p V * p.VCa := by
        nlinarith [mul_pos hgCa hm_pos]
      have h2 : mV * (p.gK * W) ≤ p.gK * W * p.VK := by
        nlinarith [mul_nonneg (le_of_lt hgK) hW]
      have h3 : mV * p.gL ≤ p.gL * p.VL := by nlinarith
      unfold gEff
      linarith
    have hhi : vEq p V W ≤ max p.VCa (max p.VK p.VL) := by
      unfold vEq
      rw [div_le_iff₀ hg_pos]
      set MV : ℝ := max p.VCa (max p.VK p.VL)
      have hCa : p.VCa ≤ MV := le_max_left _ _
      have hK : p.VK ≤ MV := le_trans (le_max_left _ _) (le_max_right _ _)
      have hL : p.VL ≤ MV := le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : p.gCa * mInf p V * p.VCa ≤ MV * (p.gCa * mInf p V) := by
        nlinarith [mul_pos hgCa hm_pos]
      have h2 : p.gK * W * p.VK ≤ MV * (p.gK * W) := by
        nlinarith [mul_nonneg (le_of_lt hgK) hW]
      have h3 : p.gL * p.VL ≤ MV * p.gL := by nlinarith
      unfold gEff
      linarith
    exact ⟨hm_pos, hm_lt1, hw_pos, hw_lt1, htau_ge, htau_pos, hg_pos, hlo, hhi⟩

theorem solution_adaptive_nernst_removable_singularity_and_shift :
    TargetAdaptiveNernstRemovableSingularityAndShift := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α V0 V Veq Geff hα hne
    unfold zetaShift vDelta vEqAdaptive
    have hsub_ne : V - Veq ≠ 0 := sub_ne_zero.mpr hne
    have h1α_ne : 1 + α ≠ 0 := ne_of_gt (by linarith)
    field_simp [hsub_ne, h1α_ne]
    ring
  · intro α V0 V Veq Geff hα hG
    unfold vEqAdaptive
    have h1α_pos : 0 < 1 + α := by linarith
    have h1α_ne : 1 + α ≠ 0 := ne_of_gt h1α_pos
    have hfac_ne : -(1 + α) * Geff ≠ 0 := ne_of_lt (by nlinarith)
    constructor
    · intro h0
      have hsub : V - (Veq + α * V0) / (1 + α) = 0 := (mul_eq_zero.mp h0).resolve_left hfac_ne
      field_simp [h1α_ne] at hsub
      linarith
    · intro heq
      have hsub : V - (Veq + α * V0) / (1 + α) = 0 := by
        field_simp [h1α_ne]
        linarith
      rw [hsub, mul_zero]
  · intro V0 Veq α1 α2 hlt hα1 hαlt
    unfold vEqAdaptive
    have hd1 : 0 < 1 + α1 := by linarith
    have hd2 : 0 < 1 + α2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hd1]; nlinarith
    · rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
    · rw [div_lt_iff₀ hd2]; nlinarith
  · dsimp only
    unfold wInf
    dsimp only
    rw [half_one_add_tanh_eq_inv]
    -- Show -(2 * ((-22.9764 - 2) / 30)) > 8 / 5 and exp(8/5) > 47/10 so (1 + exp)^(-1) < 10/57 < 0.1770
    have harg_gt : (8 : ℝ) / 5 < -(2 * ((-(229764 / 10000 : ℝ) - 2) / 30)) := by norm_num
    have hexp_one : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hexp8 : ((47 : ℝ) / 10) ^ 5 < Real.exp 8 := by
      have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h8]
      have hpow : ((2.7182818283 : ℝ)) ^ 8 < (Real.exp 1) ^ 8 :=
        pow_lt_pow_left₀ hexp_one (by norm_num) (by norm_num)
      have hnum : ((47 : ℝ) / 10) ^ 5 < ((2.7182818283 : ℝ)) ^ 8 := by norm_num
      linarith
    have hexp85 : (47 : ℝ) / 10 < Real.exp (8 / 5) := by
      have h5 : (Real.exp (8 / 5)) ^ 5 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hnn : 0 ≤ Real.exp (8 / 5) := le_of_lt (Real.exp_pos _)
      by_contra hle
      have hle' : Real.exp (8 / 5) ≤ (47 : ℝ) / 10 := le_of_not_gt hle
      have hpow : (Real.exp (8 / 5)) ^ 5 ≤ ((47 : ℝ) / 10) ^ 5 :=
        pow_le_pow_left₀ hnn hle' 5
      linarith
    have hexp_arg : (47 : ℝ) / 10 < Real.exp (-(2 * ((-(229764 / 10000 : ℝ) - 2) / 30))) :=
      lt_trans hexp85 (Real.exp_lt_exp.mpr harg_gt)
    have hden_gt : (57 : ℝ) / 10 < 1 + Real.exp (-(2 * ((-(229764 / 10000 : ℝ) - 2) / 30))) := by
      linarith
    have hinv_lt : (1 + Real.exp (-(2 * ((-(229764 / 10000 : ℝ) - 2) / 30))))⁻¹ < ((57 : ℝ) / 10)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hden_gt
    have hcmp : ((57 : ℝ) / 10)⁻¹ < (1770 : ℝ) / 10000 := by norm_num
    linarith

theorem solution_cable_diffusion_scaling_and_fhn_time_rescaling :
    TargetCableDiffusionScalingAndFHNTimeRescaling := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D dx Vi Vp Vm hdx
    field_simp [hdx]
    ring
  · intro D D' L hD hD' hL
    dsimp only
    have hratio_pos : 0 < D / D' := div_pos hD hD'
    have hsqrt_pos : 0 < Real.sqrt (D / D') := Real.sqrt_pos.mpr hratio_pos
    have hL'_pos : 0 < L * Real.sqrt (D / D') := mul_pos hL hsqrt_pos
    refine ⟨hL'_pos, ?_⟩
    rw [mul_pow, Real.sq_sqrt (le_of_lt hratio_pos)]
    have hL_ne : L ≠ 0 := ne_of_gt hL
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hD'_ne : D' ≠ 0 := ne_of_gt hD'
    field_simp [hL_ne, hD_ne, hD'_ne]
  · intro lam u hlam
    unfold fhnRescaleG
    have h1 := tanh_bounds ((u + 4 / 100) / (1 / 100))
    have h2 := tanh_bounds ((u - 75 / 100) / (1 / 10))
    have hbr_pos : 0 < 2 - Real.tanh ((u + 4 / 100) / (1 / 100)) +
        Real.tanh ((u - 75 / 100) / (1 / 10)) := by linarith
    have hbr_lt4 : 2 - Real.tanh ((u + 4 / 100) / (1 / 100)) +
        Real.tanh ((u - 75 / 100) / (1 / 10)) < 4 := by linarith
    have hg_gt1 : 1 < 1 + lam * (2 - Real.tanh ((u + 4 / 100) / (1 / 100)) +
        Real.tanh ((u - 75 / 100) / (1 / 10))) := by nlinarith
    have hg_lt : 1 + lam * (2 - Real.tanh ((u + 4 / 100) / (1 / 100)) +
        Real.tanh ((u - 75 / 100) / (1 / 10))) < 1 + 4 * lam := by nlinarith
    have hg_pos : 0 < 1 + lam * (2 - Real.tanh ((u + 4 / 100) / (1 / 100)) +
        Real.tanh ((u - 75 / 100) / (1 / 10))) := by linarith
    refine ⟨hg_gt1, hg_lt, ?_, ?_⟩
    · exact one_div_lt_one_div_of_lt hg_pos hg_lt
    · rw [div_lt_one hg_pos]
      exact hg_gt1
  · intro lam eps0 zeta t fVal dU dV tau u v U V hlam htau hu hv hUeq hVeq hU hV
    have hg_gt1 : 1 < fhnRescaleG lam (u t) := by
      unfold fhnRescaleG
      have h1 := tanh_bounds ((u t + 4 / 100) / (1 / 100))
      have h2 := tanh_bounds ((u t - 75 / 100) / (1 / 10))
      nlinarith
    have hg_ne : fhnRescaleG lam (u t) ≠ 0 := ne_of_gt (by linarith)
    have hcompU : HasDerivAt u (dU * fhnRescaleG lam (u t)) t := by
      have hcomp := hU.comp t htau
      have hfn : (U ∘ tau) = u := by
        funext s; exact (hUeq s).symm
      rwa [hfn] at hcomp
    have hcompV : HasDerivAt v (dV * fhnRescaleG lam (u t)) t := by
      have hcomp := hV.comp t htau
      have hfn : (V ∘ tau) = v := by
        funext s; exact (hVeq s).symm
      rwa [hfn] at hcomp
    have hEqU : dU * fhnRescaleG lam (u t) = fVal - v t := hcompU.unique hu
    have hEqV : dV * fhnRescaleG lam (u t) = eps0 * fhnRescaleG lam (u t) * (zeta * u t - v t) :=
      hcompV.unique hv
    constructor
    · field_simp [hg_ne]
      linarith
    · have hEqV' : (dV - eps0 * (zeta * u t - v t)) * fhnRescaleG lam (u t) = 0 := by linarith
      have h0 : dV - eps0 * (zeta * u t - v t) = 0 := (mul_eq_zero.mp hEqV').resolve_right hg_ne
      linarith

end BioProblems.Proofs.AdaptiveNernstMorrisLecarBursting
