import BioProblems.Statements.ConsciousBifurcationDynamics

/-!
# Verified Proofs for Bifurcation in Brain Dynamics & Conscious Processing

Machine-checked Lean 4 proofs for Sergent, Corazzol, Labouret, Stockart, Wexler, King, Meyniel &
Pressnitzer (2021), *Nature Communications* 12:1149 (`PMC7895979`, Eqs. 1–9):
1. Law of total variance & unique threshold variability burst (`solution_threshold_variability_burst`).
2. Exact threshold bimodality criterion `|μ_H - μ_0| > 2 σ` (`solution_exact_bimodality_threshold`).
3. Trial-by-trial log Bayes factor linearity & boundary (`solution_trial_bayes_factor_linearity`).
-/

namespace BioProblems.Proofs.ConsciousBifurcationDynamics

open BioProblems.Statements.ConsciousBifurcationDynamics

theorem solution_threshold_variability_burst : TargetThresholdVariabilityBurst := by
  constructor
  · intro β μ0 μH σ
    unfold mixtureVarExpanded mixtureVarClosed mixtureMean
    ring
  · intro k θ snr μ0 μH σ hk hne
    dsimp only
    have hexp_pos : 0 < Real.exp (-k * (snr - θ)) := Real.exp_pos _
    have hden_pos : 0 < 1 + Real.exp (-k * (snr - θ)) := by linarith
    have hβ_pos : 0 < betaHigh k θ snr := div_pos one_pos hden_pos
    have hβ_lt1 : betaHigh k θ snr < 1 := by
      unfold betaHigh
      exact (div_lt_one hden_pos).mpr (by linarith)
    have hΔ_sq : 0 < (μH - μ0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    have hcomp : mixtureVarClosed (betaHigh k θ snr) μ0 μH σ =
        σ ^ 2 + (μH - μ0) ^ 2 / 4 - (betaHigh k θ snr - 1 / 2) ^ 2 * (μH - μ0) ^ 2 := by
      unfold mixtureVarClosed
      ring
    refine ⟨hβ_pos, hβ_lt1, ?_, ?_⟩
    · rw [hcomp]
      have hsq : 0 ≤ (betaHigh k θ snr - 1 / 2) ^ 2 * (μH - μ0) ^ 2 := by positivity
      linarith
    · rw [hcomp]
      constructor
      · intro heq
        have hzero : (betaHigh k θ snr - 1 / 2) ^ 2 * (μH - μ0) ^ 2 = 0 := by linarith
        have hsq0 : (betaHigh k θ snr - 1 / 2) ^ 2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hΔ_sq)
        have hhalf : betaHigh k θ snr = 1 / 2 := by
          have := sq_eq_zero_iff.mp hsq0
          linarith
        unfold betaHigh at hhalf
        have hden_eq2 : 1 + Real.exp (-k * (snr - θ)) = 2 := by
          have hrew : 1 / (1 + Real.exp (-k * (snr - θ))) = 1 / 2 := hhalf
          have hmul : 1 = (1 + Real.exp (-k * (snr - θ))) / 2 := by
            have := congrArg (fun x => x * (1 + Real.exp (-k * (snr - θ)))) hrew
            rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at this
            linarith
          linarith
        have hexp1 : Real.exp (-k * (snr - θ)) = 1 := by linarith
        have harg0 : -k * (snr - θ) = 0 := Real.exp_injective (by rwa [Real.exp_zero])
        have hsub0 : snr - θ = 0 := (mul_eq_zero.mp harg0).resolve_left (by linarith)
        linarith
      · intro hsnr
        rw [hsnr]
        have hhalf : betaHigh k θ θ = 1 / 2 := by
          unfold betaHigh
          simp
          norm_num
        rw [hhalf]
        ring

private lemma gaussPDF_hasDerivAt (μ σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (gaussPDF μ σ) (-((x - μ) / σ ^ 2) * gaussPDF μ σ x) x := by
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ)
  have hsub : HasDerivAt (fun u : ℝ => u - μ) 1 x := (hasDerivAt_id x).sub_const μ
  have hsq : HasDerivAt (fun u : ℝ => (u - μ) ^ 2) (2 * (x - μ)) x := by
    have h : HasDerivAt (fun u : ℝ => (u - μ) * (u - μ)) (1 * (x - μ) + (x - μ) * 1) x :=
      hsub.mul hsub
    have hfn : (fun u : ℝ => (u - μ) * (u - μ)) = (fun u : ℝ => (u - μ) ^ 2) := by
      funext u; ring
    have hval : 1 * (x - μ) + (x - μ) * 1 = 2 * (x - μ) := by ring
    rw [hfn, hval] at h
    exact h
  have harg : HasDerivAt (fun u : ℝ => -((u - μ) ^ 2) / (2 * σ ^ 2)) (-(x - μ) / σ ^ 2) x := by
    have h := hsq.neg.div_const (2 * σ ^ 2)
    have hval : -(2 * (x - μ)) / (2 * σ ^ 2) = -(x - μ) / σ ^ 2 := by
      field_simp [hσ2_ne]
    rwa [hval] at h
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-((u - μ) ^ 2) / (2 * σ ^ 2)))
      (Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2)) * (-(x - μ) / σ ^ 2)) x :=
    (Real.hasDerivAt_exp _).comp x harg
  have hdiv := hexp.div_const (σ * Real.sqrt (2 * Real.pi))
  have hval : Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2)) * (-(x - μ) / σ ^ 2) /
      (σ * Real.sqrt (2 * Real.pi)) = -((x - μ) / σ ^ 2) * gaussPDF μ σ x := by
    unfold gaussPDF
    ring
  rwa [hval] at hdiv

private lemma gaussPDF_deriv_hasDerivAt (μ σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun u => -((u - μ) / σ ^ 2) * gaussPDF μ σ u)
      ((((x - μ) ^ 2 - σ ^ 2) / σ ^ 4) * gaussPDF μ σ x) x := by
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ)
  have hσ4_ne : σ ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hσ)
  have hf : HasDerivAt (fun u : ℝ => -((u - μ) / σ ^ 2)) (-(1 / σ ^ 2)) x := by
    have h := ((hasDerivAt_id x).sub_const μ).div_const (σ ^ 2)
    exact h.neg
  have hg := gaussPDF_hasDerivAt μ σ x hσ
  have hp := hf.mul hg
  have hval : -(1 / σ ^ 2) * gaussPDF μ σ x +
      -((x - μ) / σ ^ 2) * (-((x - μ) / σ ^ 2) * gaussPDF μ σ x) =
      (((x - μ) ^ 2 - σ ^ 2) / σ ^ 4) * gaussPDF μ σ x := by
    field_simp [hσ2_ne, hσ4_ne]
    ring
  rwa [hval] at hp

theorem solution_exact_bimodality_threshold : TargetExactBimodalityThreshold := by
  intro μ0 μH σ hσ
  dsimp only
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hσ4_pos : 0 < σ ^ 4 := pow_pos hσ 4
  have hmid_dist : ((μ0 + μH) / 2 - μH) ^ 2 = ((μ0 + μH) / 2 - μ0) ^ 2 := by ring
  have hg_eq : gaussPDF μH σ ((μ0 + μH) / 2) = gaussPDF μ0 σ ((μ0 + μH) / 2) := by
    unfold gaussPDF
    rw [hmid_dist]
  have hg_pos : 0 < gaussPDF μ0 σ ((μ0 + μH) / 2) := by
    unfold gaussPDF
    exact div_pos (Real.exp_pos _) (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · exact ((gaussPDF_hasDerivAt μH σ x hσ).const_mul (1 / 2)).add
        ((gaussPDF_hasDerivAt μ0 σ x hσ).const_mul (1 / 2))
    · exact ((gaussPDF_deriv_hasDerivAt μH σ x hσ).const_mul (1 / 2)).add
        ((gaussPDF_deriv_hasDerivAt μ0 σ x hσ).const_mul (1 / 2))
  · unfold halfMixturePDFDeriv
    rw [hg_eq]
    ring
  · unfold halfMixturePDFSecondDeriv
    rw [hg_eq]
    have hfac :
        (1 / 2) * ((((μ0 + μH) / 2 - μH) ^ 2 - σ ^ 2) / σ ^ 4 * gaussPDF μ0 σ ((μ0 + μH) / 2)) +
        (1 / 2) * ((((μ0 + μH) / 2 - μ0) ^ 2 - σ ^ 2) / σ ^ 4 * gaussPDF μ0 σ ((μ0 + μH) / 2)) =
        (((μH - μ0) ^ 2 - 4 * σ ^ 2) / (4 * σ ^ 4)) * gaussPDF μ0 σ ((μ0 + μH) / 2) := by
      field_simp [ne_of_gt hσ4_pos]
      ring
    rw [hfac]
    have hden4 : 0 < 4 * σ ^ 4 := by positivity
    constructor
    · intro hpos
      have hquot : 0 < ((μH - μ0) ^ 2 - 4 * σ ^ 2) / (4 * σ ^ 4) :=
        pos_of_mul_pos_left hpos (le_of_lt hg_pos)
      have hnum : 0 < (μH - μ0) ^ 2 - 4 * σ ^ 2 := (div_pos_iff_of_pos_right hden4).mp hquot
      have hsq : (2 * σ) ^ 2 < |μH - μ0| ^ 2 := by
        rw [sq_abs]
        linarith
      nlinarith [abs_nonneg (μH - μ0)]
    · intro hgt
      have hsq : (2 * σ) ^ 2 < |μH - μ0| ^ 2 := by nlinarith [abs_nonneg (μH - μ0)]
      rw [sq_abs] at hsq
      have hnum : 0 < (μH - μ0) ^ 2 - 4 * σ ^ 2 := by linarith
      exact mul_pos (div_pos hnum hden4) hg_pos

theorem solution_trial_bayes_factor_linearity : TargetTrialBayesFactorLinearity := by
  intro μ0 μH σ hσ hlt
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hσ2_ne : σ ^ 2 ≠ 0 := ne_of_gt hσ2_pos
  have hden_pos : 0 < σ * Real.sqrt (2 * Real.pi) :=
    mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hden_ne : σ * Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt hden_pos
  have hbf_eq : ∀ x : ℝ, trialBayesFactor μ0 μH σ x =
      Real.exp (((μH - μ0) / σ ^ 2) * (x - (μ0 + μH) / 2)) := by
    intro x
    unfold trialBayesFactor gaussPDF
    rw [div_div_div_cancel_right₀ hden_ne, ← Real.exp_sub]
    congr 1
    field_simp [hσ2_ne]
    ring
  constructor
  · intro x
    rw [hbf_eq x]
    refine ⟨Real.exp_pos _, Real.log_exp _, ?_⟩
    rw [Real.exp_eq_one_iff]
    have hslope_pos : 0 < (μH - μ0) / σ ^ 2 := div_pos (by linarith) hσ2_pos
    constructor
    · intro h0
      have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hslope_pos)
      linarith
    · intro hx
      rw [hx]
      ring
  · intro x1 x2 h12
    rw [hbf_eq x1, hbf_eq x2]
    have hslope_pos : 0 < (μH - μ0) / σ ^ 2 := div_pos (by linarith) hσ2_pos
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hslope_pos)

end BioProblems.Proofs.ConsciousBifurcationDynamics
