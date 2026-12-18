import BioProblems.Statements.EIBalancedCriticalHopfMeanField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Hopf Bifurcation in Mean Field & Critical Avalanches in E-I Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 7 theorem suites and 6
published-paper errata audits for Liang, Zhou & Zhou (2020), *Frontiers in Systems
Neuroscience* 14:580011 (DOI: 10.3389/fnsys.2020.580011, PMC7725680, PMID: 33324179).
-/

namespace BioProblems.EIBalancedCriticalHopfMeanField

noncomputable section

open MeasureTheory Set Filter Topology

/-! ### Helper lemmas for calculus, improper integrals, and determinants -/

private lemma hasDerivAt_exp_neg_div (τ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s / τ)) (-Real.exp (-t / τ) / τ) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
    simpa [neg_div] using (hasDerivAt_id' t).neg.div_const τ
  have h2 := h1.exp
  refine h2.congr_deriv ?_
  ring

private lemma tendsto_exp_neg_div_atTop {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t : ℝ => Real.exp (-t / τ)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ => t / τ) atTop atTop :=
    Filter.Tendsto.atTop_div_const hτ tendsto_id
  have hneg : Tendsto (fun t : ℝ => -(t / τ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hdiv
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(t / τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  refine hexp.congr fun t => ?_
  rw [neg_div]

private lemma tendsto_mul_exp_neg_div_atTop {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t : ℝ => t * Real.exp (-t / τ)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ => t / τ) atTop atTop :=
    Filter.Tendsto.atTop_div_const hτ tendsto_id
  have h0 : Tendsto (fun u : ℝ => u ^ 1 * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h1 : Tendsto (fun t : ℝ => (t / τ) ^ 1 * Real.exp (-(t / τ))) atTop (𝓝 0) :=
    h0.comp hdiv
  have h2 : Tendsto (fun t : ℝ => τ * ((t / τ) ^ 1 * Real.exp (-(t / τ)))) atTop (𝓝 (τ * 0)) :=
    h1.const_mul τ
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  rw [pow_one, neg_div]
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp [hτ0]

private lemma biExpKernel_symm (τd τr t : ℝ) :
    biExpKernel τd τr t = biExpKernel τr τd t := by
  unfold biExpKernel
  by_cases h : τd = τr
  · subst h; simp
  · have h1 : τd - τr ≠ 0 := sub_ne_zero.mpr h
    have h2 : τr - τd ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]
    ring

private lemma biExpKernel_pos {τd τr t : ℝ} (hτd : 0 < τd) (hτr : 0 < τr)
    (hne : τd ≠ τr) (ht : 0 < t) : 0 < biExpKernel τd τr t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [biExpKernel_symm]
    unfold biExpKernel
    have hden : 0 < τr - τd := sub_pos.mpr hlt
    have hexp : Real.exp (-t / τd) < Real.exp (-t / τr) := by
      apply Real.exp_lt_exp.mpr
      have h1 : t / τr < t / τd := div_lt_div_of_pos_left ht hτd hlt
      linarith [neg_div τd t, neg_div τr t]
    exact div_pos (sub_pos.mpr hexp) hden
  · unfold biExpKernel
    have hden : 0 < τd - τr := sub_pos.mpr hgt
    have hexp : Real.exp (-t / τr) < Real.exp (-t / τd) := by
      apply Real.exp_lt_exp.mpr
      have h1 : t / τd < t / τr := div_lt_div_of_pos_left ht hτr hgt
      linarith [neg_div τd t, neg_div τr t]
    exact div_pos (sub_pos.mpr hexp) hden

private lemma biExpKernel_hasDerivAt {τd τr : ℝ} (t : ℝ) :
    HasDerivAt (biExpKernel τd τr) (biExpKernelDeriv τd τr t) t := by
  unfold biExpKernel biExpKernelDeriv
  have hd := ((hasDerivAt_exp_neg_div τd t).sub
    (hasDerivAt_exp_neg_div τr t)).div_const (τd - τr)
  refine hd.congr_deriv ?_
  ring

private lemma biExpKernelDeriv_hasDerivAt {τd τr : ℝ} (hτd : τd ≠ 0) (hτr : τr ≠ 0) (t : ℝ) :
    HasDerivAt (biExpKernelDeriv τd τr) (biExpKernelSecondDeriv τd τr t) t := by
  unfold biExpKernelDeriv biExpKernelSecondDeriv
  have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-s / τd) / τd)
      (Real.exp (-t / τd) / τd ^ 2) t := by
    have ha := (hasDerivAt_exp_neg_div τd t).neg.div_const τd
    refine ha.congr_deriv ?_
    field_simp [hτd]
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / τr) / τr)
      (-Real.exp (-t / τr) / τr ^ 2) t := by
    have hb := (hasDerivAt_exp_neg_div τr t).div_const τr
    refine hb.congr_deriv ?_
    field_simp [hτr]
  have h3 := (h1.add h2).div_const (τd - τr)
  refine h3.congr_deriv ?_
  ring

private lemma biExpPeakTime_pos {τd τr : ℝ} (hτd : 0 < τd) (hτr : 0 < τr) (hne : τd ≠ τr) :
    0 < biExpPeakTime τd τr := by
  unfold biExpPeakTime
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hden : τd - τr < 0 := sub_neg.mpr hlt
    have hlog : Real.log (τd / τr) < 0 :=
      Real.log_neg (div_pos hτd hτr) ((div_lt_one hτr).mpr hlt)
    exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (mul_pos hτd hτr) hden) hlog
  · have hden : 0 < τd - τr := sub_pos.mpr hgt
    have hlog : 0 < Real.log (τd / τr) :=
      Real.log_pos ((one_lt_div hτr).mpr hgt)
    exact mul_pos (div_pos (mul_pos hτd hτr) hden) hlog

private lemma biExpKernelDeriv_sign_factor {τd τr : ℝ} (hτd : 0 < τd) (hτr : 0 < τr)
    (hne : τd ≠ τr) (t : ℝ) :
    biExpKernelDeriv τd τr t =
      (Real.exp (-t / τr) / (τd * τr * (τd - τr))) *
        (τd - τr * Real.exp (t * (τd - τr) / (τd * τr))) := by
  unfold biExpKernelDeriv
  have hτd0 : τd ≠ 0 := ne_of_gt hτd
  have hτr0 : τr ≠ 0 := ne_of_gt hτr
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr hne
  have hexp : Real.exp (-t / τr) * Real.exp (t * (τd - τr) / (τd * τr)) = Real.exp (-t / τd) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hτd0, hτr0]
    ring
  calc
    (-Real.exp (-t / τd) / τd + Real.exp (-t / τr) / τr) / (τd - τr)
        = (τd * Real.exp (-t / τr) - τr * Real.exp (-t / τd)) / (τd * τr * (τd - τr)) := by
          field_simp [hτd0, hτr0, hsub]
          ring
    _ = (τd * Real.exp (-t / τr) -
          τr * (Real.exp (-t / τr) * Real.exp (t * (τd - τr) / (τd * τr)))) /
          (τd * τr * (τd - τr)) := by
          rw [hexp]
    _ = (Real.exp (-t / τr) / (τd * τr * (τd - τr))) *
          (τd - τr * Real.exp (t * (τd - τr) / (τd * τr))) := by
          ring

private lemma biExpKernelDeriv_pos_of_lt {τd τr t : ℝ} (hτd : 0 < τd) (hτr : 0 < τr)
    (hne : τd ≠ τr) (ht : t < biExpPeakTime τd τr) : 0 < biExpKernelDeriv τd τr t := by
  rw [biExpKernelDeriv_sign_factor hτd hτr hne t]
  have hτd0 : τd ≠ 0 := ne_of_gt hτd
  have hτr0 : τr ≠ 0 := ne_of_gt hτr
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hden : τd * τr * (τd - τr) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hτd hτr) (sub_neg.mpr hlt)
    have hfac : Real.exp (-t / τr) / (τd * τr * (τd - τr)) < 0 :=
      div_neg_of_pos_of_neg (Real.exp_pos _) hden
    have harg : Real.log (τd / τr) < t * (τd - τr) / (τd * τr) := by
      have hratio : (τd - τr) / (τd * τr) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos hτd hτr)
      have hmul : biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) < t * ((τd - τr) / (τd * τr)) :=
        mul_lt_mul_of_neg_right ht hratio
      have hsimp : biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) = Real.log (τd / τr) := by
        unfold biExpPeakTime
        field_simp [hτd0, hτr0, hsub]
      rw [hsimp] at hmul
      simpa [mul_div_assoc] using hmul
    have hexp : τd / τr < Real.exp (t * (τd - τr) / (τd * τr)) := by
      have := Real.exp_lt_exp.mpr harg
      rwa [Real.exp_log (div_pos hτd hτr)] at this
    have hbr : τd - τr * Real.exp (t * (τd - τr) / (τd * τr)) < 0 := by
      have := (div_lt_iff₀ hτr).mp hexp
      linarith
    exact mul_pos_of_neg_of_neg hfac hbr
  · have hden : 0 < τd * τr * (τd - τr) :=
      mul_pos (mul_pos hτd hτr) (sub_pos.mpr hgt)
    have hfac : 0 < Real.exp (-t / τr) / (τd * τr * (τd - τr)) :=
      div_pos (Real.exp_pos _) hden
    have harg : t * (τd - τr) / (τd * τr) < Real.log (τd / τr) := by
      have hratio : 0 < (τd - τr) / (τd * τr) :=
        div_pos (sub_pos.mpr hgt) (mul_pos hτd hτr)
      have hmul : t * ((τd - τr) / (τd * τr)) < biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) :=
        mul_lt_mul_of_pos_right ht hratio
      have hsimp : biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) = Real.log (τd / τr) := by
        unfold biExpPeakTime
        field_simp [hτd0, hτr0, hsub]
      rw [hsimp] at hmul
      simpa [mul_div_assoc] using hmul
    have hexp : Real.exp (t * (τd - τr) / (τd * τr)) < τd / τr := by
      have := Real.exp_lt_exp.mpr harg
      rwa [Real.exp_log (div_pos hτd hτr)] at this
    have hbr : 0 < τd - τr * Real.exp (t * (τd - τr) / (τd * τr)) := by
      have := (lt_div_iff₀ hτr).mp hexp
      linarith
    exact mul_pos hfac hbr

private lemma biExpKernelDeriv_neg_of_gt {τd τr t : ℝ} (hτd : 0 < τd) (hτr : 0 < τr)
    (hne : τd ≠ τr) (ht : biExpPeakTime τd τr < t) : biExpKernelDeriv τd τr t < 0 := by
  rw [biExpKernelDeriv_sign_factor hτd hτr hne t]
  have hτd0 : τd ≠ 0 := ne_of_gt hτd
  have hτr0 : τr ≠ 0 := ne_of_gt hτr
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hden : τd * τr * (τd - τr) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hτd hτr) (sub_neg.mpr hlt)
    have hfac : Real.exp (-t / τr) / (τd * τr * (τd - τr)) < 0 :=
      div_neg_of_pos_of_neg (Real.exp_pos _) hden
    have harg : t * (τd - τr) / (τd * τr) < Real.log (τd / τr) := by
      have hratio : (τd - τr) / (τd * τr) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos hτd hτr)
      have hmul : t * ((τd - τr) / (τd * τr)) < biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) :=
        mul_lt_mul_of_neg_right ht hratio
      have hsimp : biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) = Real.log (τd / τr) := by
        unfold biExpPeakTime
        field_simp [hτd0, hτr0, hsub]
      rw [hsimp] at hmul
      simpa [mul_div_assoc] using hmul
    have hexp : Real.exp (t * (τd - τr) / (τd * τr)) < τd / τr := by
      have := Real.exp_lt_exp.mpr harg
      rwa [Real.exp_log (div_pos hτd hτr)] at this
    have hbr : 0 < τd - τr * Real.exp (t * (τd - τr) / (τd * τr)) := by
      have := (lt_div_iff₀ hτr).mp hexp
      linarith
    exact mul_neg_of_neg_of_pos hfac hbr
  · have hden : 0 < τd * τr * (τd - τr) :=
      mul_pos (mul_pos hτd hτr) (sub_pos.mpr hgt)
    have hfac : 0 < Real.exp (-t / τr) / (τd * τr * (τd - τr)) :=
      div_pos (Real.exp_pos _) hden
    have harg : Real.log (τd / τr) < t * (τd - τr) / (τd * τr) := by
      have hratio : 0 < (τd - τr) / (τd * τr) :=
        div_pos (sub_pos.mpr hgt) (mul_pos hτd hτr)
      have hmul : biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) < t * ((τd - τr) / (τd * τr)) :=
        mul_lt_mul_of_pos_right ht hratio
      have hsimp : biExpPeakTime τd τr * ((τd - τr) / (τd * τr)) = Real.log (τd / τr) := by
        unfold biExpPeakTime
        field_simp [hτd0, hτr0, hsub]
      rw [hsimp] at hmul
      simpa [mul_div_assoc] using hmul
    have hexp : τd / τr < Real.exp (t * (τd - τr) / (τd * τr)) := by
      have := Real.exp_lt_exp.mpr harg
      rwa [Real.exp_log (div_pos hτd hτr)] at this
    have hbr : τd - τr * Real.exp (t * (τd - τr) / (τd * τr)) < 0 := by
      have := (div_lt_iff₀ hτr).mp hexp
      linarith
    exact mul_neg_of_pos_of_neg hfac hbr

/-! ### Theorem 1: Bi-exponential synaptic filter kernel (Eq. (2) & Green's operator) -/

/-- Exact analysis of the bi-exponential synaptic filter kernel `F^α(t)` (Eq. (2)):
    1. Symmetry `F(τd, τr, t) = F(τr, τd, t)`, `F(0) = 0`, and strict positivity for all `t > 0`.
    2. Exact second-order Green's function ODE `(τd d/dt + 1)(τr d/dt + 1) F = 0` on `ℝ`
       with initial jump slope `F'(0) = 1 / (τd τr)`.
    3. Unique global peak at `t_peak = (τd τr / (τd - τr)) ln(τd / τr) > 0` with exact peak height
       `(1 / τd) exp(-(τr / (τd - τr)) ln(τd / τr))` and strict maximality on `[0, ∞)`.
    4. Exact unit normalization `∫_0^∞ F(t) dt = 1` and exact mean synaptic delay `∫_0^∞ t F(t) dt = τd + τr`.
    5. Exact removable singularity alpha-synapse limit `lim_{τd → τr} F(τd, τr, t) = (t / τr^2) exp(-t / τr)`. -/
theorem solution_biexp_synaptic_filter_kernel
    {τd τr : ℝ} (hτd : 0 < τd) (hτr : 0 < τr) (hne : τd ≠ τr) :
    (∀ t : ℝ, biExpKernel τd τr t = biExpKernel τr τd t) ∧
    biExpKernel τd τr 0 = 0 ∧
    (∀ t : ℝ, 0 < t → 0 < biExpKernel τd τr t) ∧
    (∀ t : ℝ, HasDerivAt (biExpKernel τd τr) (biExpKernelDeriv τd τr t) t ∧
      HasDerivAt (biExpKernelDeriv τd τr) (biExpKernelSecondDeriv τd τr t) t ∧
      τd * τr * biExpKernelSecondDeriv τd τr t +
        (τd + τr) * biExpKernelDeriv τd τr t + biExpKernel τd τr t = 0) ∧
    biExpKernelDeriv τd τr 0 = 1 / (τd * τr) ∧
    (0 < biExpPeakTime τd τr ∧
      biExpKernelDeriv τd τr (biExpPeakTime τd τr) = 0 ∧
      biExpKernel τd τr (biExpPeakTime τd τr) =
        (1 / τd) * Real.exp (-(τr / (τd - τr)) * Real.log (τd / τr)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ biExpPeakTime τd τr →
        biExpKernel τd τr t < biExpKernel τd τr (biExpPeakTime τd τr))) ∧
    (∫ t in Ioi (0 : ℝ), biExpKernel τd τr t) = 1 ∧
    (∫ t in Ioi (0 : ℝ), t * biExpKernel τd τr t) = τd + τr ∧
    (∀ t : ℝ, Tendsto (fun τ : ℝ => biExpKernel τ τr t) (𝓝[≠] τr)
      (𝓝 (alphaSynapseKernel τr t))) := by
  have hτd0 : τd ≠ 0 := ne_of_gt hτd
  have hτr0 : τr ≠ 0 := ne_of_gt hτr
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨fun t => biExpKernel_symm τd τr t, ?_, fun t ht => biExpKernel_pos hτd hτr hne ht,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold biExpKernel; simp
  · intro t
    refine ⟨biExpKernel_hasDerivAt t, biExpKernelDeriv_hasDerivAt hτd0 hτr0 t, ?_⟩
    unfold biExpKernelSecondDeriv biExpKernelDeriv biExpKernel
    field_simp [hτd0, hτr0, hsub]
    ring
  · unfold biExpKernelDeriv
    simp only [neg_zero, zero_div, Real.exp_zero]
    field_simp [hτd0, hτr0, hsub]
    ring
  · refine ⟨biExpPeakTime_pos hτd hτr hne, ?_, ?_, ?_⟩
    · rw [biExpKernelDeriv_sign_factor hτd hτr hne (biExpPeakTime τd τr)]
      have harg : biExpPeakTime τd τr * (τd - τr) / (τd * τr) = Real.log (τd / τr) := by
        unfold biExpPeakTime
        field_simp [hτd0, hτr0, hsub]
      rw [harg, Real.exp_log (div_pos hτd hτr)]
      field_simp [hτr0]
      ring
    · unfold biExpKernel biExpPeakTime
      have h1 : -((τd * τr / (τd - τr)) * Real.log (τd / τr)) / τd =
          -(τr / (τd - τr)) * Real.log (τd / τr) := by
        field_simp [hτd0, hsub]
      have h2 : -((τd * τr / (τd - τr)) * Real.log (τd / τr)) / τr =
          -(τr / (τd - τr)) * Real.log (τd / τr) - Real.log (τd / τr) := by
        field_simp [hτr0, hsub]
        ring
      rw [h1, h2, Real.exp_sub, Real.exp_log (div_pos hτd hτr)]
      field_simp [hτd0, hτr0, hsub]
    · intro t _ hne_t
      rcases lt_or_gt_of_ne hne_t with hlt | hgt
      · have hmono : StrictMonoOn (biExpKernel τd τr) (Icc t (biExpPeakTime τd τr)) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
          · exact (fun x _ => (biExpKernel_hasDerivAt x).continuousAt.continuousWithinAt)
          · intro x hx
            rw [interior_Icc] at hx
            rw [(biExpKernel_hasDerivAt x).deriv]
            exact biExpKernelDeriv_pos_of_lt hτd hτr hne hx.2
        exact hmono (left_mem_Icc.mpr (le_of_lt hlt)) (right_mem_Icc.mpr (le_of_lt hlt)) hlt
      · have hanti : StrictAntiOn (biExpKernel τd τr) (Icc (biExpPeakTime τd τr) t) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
          · exact (fun x _ => (biExpKernel_hasDerivAt x).continuousAt.continuousWithinAt)
          · intro x hx
            rw [interior_Icc] at hx
            rw [(biExpKernel_hasDerivAt x).deriv]
            exact biExpKernelDeriv_neg_of_gt hτd hτr hne hx.1
        exact hanti (left_mem_Icc.mpr (le_of_lt hgt)) (right_mem_Icc.mpr (le_of_lt hgt)) hgt
  · let G : ℝ → ℝ := fun t => -(τd * Real.exp (-t / τd) - τr * Real.exp (-t / τr)) / (τd - τr)
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (biExpKernel τd τr x) x := by
      intro x _
      have ha := (hasDerivAt_exp_neg_div τd x).const_mul τd
      have hb := (hasDerivAt_exp_neg_div τr x).const_mul τr
      have hc := (ha.sub hb).neg.div_const (τd - τr)
      refine hc.congr_deriv ?_
      unfold biExpKernel
      field_simp [hτd0, hτr0, hsub]
      ring
    have hcont : ContinuousWithinAt G (Ici 0) 0 := by
      have ha := (hasDerivAt_exp_neg_div τd 0).const_mul τd
      have hb := (hasDerivAt_exp_neg_div τr 0).const_mul τr
      exact ((ha.sub hb).neg.div_const (τd - τr)).continuousAt.continuousWithinAt
    have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ biExpKernel τd τr x :=
      fun x hx => le_of_lt (biExpKernel_pos hτd hτr hne hx)
    have htend : Tendsto G atTop (𝓝 0) := by
      have h1 := (tendsto_exp_neg_div_atTop hτd).const_mul τd
      have h2 := (tendsto_exp_neg_div_atTop hτr).const_mul τr
      have h3 := ((h1.sub h2).neg).div_const (τd - τr)
      simpa [G] using h3
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend
    rw [hint]
    simp only [G, neg_zero, zero_div, Real.exp_zero, mul_one]
    field_simp [hsub]
    ring
  · let H : ℝ → ℝ := fun t =>
      -(τd * (t + τd) * Real.exp (-t / τd) - τr * (t + τr) * Real.exp (-t / τr)) / (τd - τr)
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (x * biExpKernel τd τr x) x := by
      intro x _
      have hp1 : HasDerivAt (fun s : ℝ => τd * (s + τd)) τd x := by
        simpa using ((hasDerivAt_id' x).add_const τd).const_mul τd
      have hp2 : HasDerivAt (fun s : ℝ => τr * (s + τr)) τr x := by
        simpa using ((hasDerivAt_id' x).add_const τr).const_mul τr
      have ha := hp1.mul (hasDerivAt_exp_neg_div τd x)
      have hb := hp2.mul (hasDerivAt_exp_neg_div τr x)
      have hc := (ha.sub hb).neg.div_const (τd - τr)
      refine hc.congr_deriv ?_
      unfold biExpKernel
      field_simp [hτd0, hτr0, hsub]
      ring
    have hcont : ContinuousWithinAt H (Ici 0) 0 := by
      have hp1 : HasDerivAt (fun s : ℝ => τd * (s + τd)) τd 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).add_const τd).const_mul τd
      have hp2 : HasDerivAt (fun s : ℝ => τr * (s + τr)) τr 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).add_const τr).const_mul τr
      have ha := hp1.mul (hasDerivAt_exp_neg_div τd 0)
      have hb := hp2.mul (hasDerivAt_exp_neg_div τr 0)
      exact ((ha.sub hb).neg.div_const (τd - τr)).continuousAt.continuousWithinAt
    have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * biExpKernel τd τr x :=
      fun x hx => mul_nonneg (le_of_lt hx) (le_of_lt (biExpKernel_pos hτd hτr hne hx))
    have htend : Tendsto H atTop (𝓝 0) := by
      have hterm : ∀ τ : ℝ, 0 < τ →
          Tendsto (fun t : ℝ => τ * (t + τ) * Real.exp (-t / τ)) atTop (𝓝 0) := by
        intro τ hτ
        have ha := (tendsto_mul_exp_neg_div_atTop hτ).const_mul τ
        have hb := (tendsto_exp_neg_div_atTop hτ).const_mul (τ ^ 2)
        have hc := ha.add hb
        simp only [mul_zero, add_zero] at hc
        refine hc.congr fun t => ?_
        ring
      have h1 := hterm τd hτd
      have h2 := hterm τr hτr
      have h3 := ((h1.sub h2).neg).div_const (τd - τr)
      simpa [H] using h3
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend
    rw [hint]
    simp only [H, neg_zero, zero_div, Real.exp_zero, mul_one, zero_add]
    field_simp [hsub]
    ring
  · intro t
    have hdiv : HasDerivAt (fun τ : ℝ => -t / τ) (t / τr ^ 2) τr := by
      have hi := (hasDerivAt_inv hτr0).const_mul (-t)
      refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun τ => by rw [div_eq_mul_inv])).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-t / τ)) (alphaSynapseKernel τr t) τr := by
      refine hdiv.exp.congr_deriv ?_
      unfold alphaSynapseKernel
      ring
    have hslope := hasDerivAt_iff_tendsto_slope.mp hexp
    refine hslope.congr' (Eventually.of_forall fun τ => ?_)
    simp only [slope_def_field, biExpKernel]

/-! ### Theorem 2: Logistic sigmoid transfer Eqs. (8)-(10) & OU / Eq. (6) / firing-rate errata -/

/-- Exact logistic sigmoid transfer identities (Eqs. (9)-(10)) and rigorous audits of:
    - Erratum 4 (Fig. 2B / Sec. 3.2): exact OU stationary variance integral `∫_0^∞ D exp(-2s/τ) ds = D τ / 2`
      gives `σ_pub = √2 σ_true` (paper omits factor `1/2` in variance);
    - Erratum 1 (Eq. (6)): upper integration limit `t * Δt` gives `r t (1 - 1/Δt) → -∞` as `Δt → 0+`
      instead of `r`;
    - Erratum 6 (Methods): `q_α = N_α / (n_α Δt)` with `n_α = p N_α` inflates rate by `1/p` (`5x` at `p=0.2`). -/
theorem solution_sigmoid_transfer_and_ou_variance_erratum :
    (∀ Vth σ V : ℝ, 0 < σ →
      sigmoidTanhForm Vth σ V = sigmoidRate Vth σ V ∧
      0 < sigmoidRate Vth σ V ∧ sigmoidRate Vth σ V < 1 ∧
      HasDerivAt (sigmoidRate Vth σ) (sigmoidRateDeriv Vth σ V) V ∧
      sigmoidRateDeriv Vth σ V =
        sigmoidKappa σ * sigmoidRate Vth σ V * (1 - sigmoidRate Vth σ V) ∧
      0 < sigmoidRateDeriv Vth σ V) ∧
    (∀ Vth Vss Qss : ℝ, Vss < Vth → 0 < Qss → Qss < (1 : ℝ) / 2 →
      0 < effectiveSigmaEq10 Vth Vss Qss ∧
      sigmoidRate Vth (effectiveSigmaEq10 Vth Vss Qss) Vss = Qss) ∧
    Real.log (((1 : ℝ) / 2)⁻¹ - 1) = 0 ∧
    (∀ Jao no Qo τα : ℝ, 0 < Jao → 0 < no → 0 < Qo → 0 < τα →
      (∫ s in Ioi (0 : ℝ), Jao ^ 2 * no * Qo * Real.exp (-2 * s / τα)) =
        ouVarTrue Jao no Qo τα ∧
      ouVarPublished Jao no Qo τα = 2 * ouVarTrue Jao no Qo τα ∧
      ouSigmaPublished Jao no Qo τα = Real.sqrt 2 * ouSigmaTrue Jao no Qo τα ∧
      ouSigmaTrue Jao no Qo τα < ouSigmaPublished Jao no Qo τα) ∧
    (ouVarPublished (9 / 20) 1600 (1 / 200) 20 = 162 / 5 ∧
      ouVarTrue (9 / 20) 1600 (1 / 200) 20 = 81 / 5) ∧
    (∀ r t dt : ℝ, 0 < r → 0 < t → 0 < dt → dt < 1 →
      eq6IntegralRepaired r t dt = r ∧
      eq6IntegralPublished r t dt = r * t * (1 - 1 / dt) ∧
      eq6IntegralPublished r t dt < 0) ∧
    (∀ r t : ℝ, 0 < r → 0 < t →
      Tendsto (eq6IntegralPublished r t) (𝓝[>] 0) atBot) ∧
    (∀ Ncount Nα p dt : ℝ, 0 < Ncount → 0 < Nα → 0 < p → 0 < dt →
      popRatePublished Ncount (p * Nα) dt = (1 / p) * popRateRepaired Ncount Nα dt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Vth σ V hσ
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hprod : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have h12 : (6 : ℝ) * 2 = 2 ^ 2 * 3 := by norm_num
      rw [h12, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have harg : (Real.pi / Real.sqrt 6) * ((Vth - V) / (Real.sqrt 2 * σ)) =
        sigmoidKappa σ * (Vth - V) / 2 := by
      unfold sigmoidKappa
      have h1 : Real.sqrt 6 ≠ 0 := ne_of_gt hsq6
      have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2
      have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3
      have hσ0 : σ ≠ 0 := ne_of_gt hσ
      calc
        (Real.pi / Real.sqrt 6) * ((Vth - V) / (Real.sqrt 2 * σ))
            = Real.pi * (Vth - V) / ((Real.sqrt 6 * Real.sqrt 2) * σ) := by
              field_simp [h1, h2, hσ0]
        _ = Real.pi * (Vth - V) / ((2 * Real.sqrt 3) * σ) := by rw [hprod]
        _ = (Real.pi / (Real.sqrt 3 * σ)) * (Vth - V) / 2 := by
              field_simp [h3, hσ0]
    have htanh_eq : sigmoidTanhForm Vth σ V = sigmoidRate Vth σ V := by
      unfold sigmoidTanhForm sigmoidRate
      rw [harg, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      set u : ℝ := sigmoidKappa σ * (Vth - V) / 2
      have hu2 : sigmoidKappa σ * (Vth - V) = 2 * u := by ring
      rw [hu2]
      have he1 : 0 < Real.exp u := Real.exp_pos u
      have he2 : 0 < Real.exp (-u) := Real.exp_pos (-u)
      have he3 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      have he4 : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
      rw [he3, he4]
      have hden1 : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by positivity
      have hden2 : 1 + Real.exp u * Real.exp u ≠ 0 := by positivity
      have he0 : Real.exp u ≠ 0 := ne_of_gt he1
      field_simp [hden1, hden2, he0]
      ring
    have hpos_e : 0 < Real.exp (sigmoidKappa σ * (Vth - V)) := Real.exp_pos _
    have hQpos : 0 < sigmoidRate Vth σ V := one_div_pos.mpr (by linarith)
    have hQlt1 : sigmoidRate Vth σ V < 1 := by
      unfold sigmoidRate
      rw [div_lt_one (by linarith)]
      linarith
    have hderiv : HasDerivAt (sigmoidRate Vth σ) (sigmoidRateDeriv Vth σ V) V := by
      unfold sigmoidRate sigmoidRateDeriv
      have hlin : HasDerivAt (fun x : ℝ => sigmoidKappa σ * (Vth - x)) (-sigmoidKappa σ) V := by
        have h1 : HasDerivAt (fun x : ℝ => Vth - x) (-1) V := by
          have := (hasDerivAt_const V Vth).sub (hasDerivAt_id' V)
          exact this.congr_deriv (by ring)
        exact (h1.const_mul (sigmoidKappa σ)).congr_deriv (by ring)
      have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (sigmoidKappa σ * (Vth - x)))
          (Real.exp (sigmoidKappa σ * (Vth - V)) * (-sigmoidKappa σ)) V := by
        have := (hasDerivAt_const V (1 : ℝ)).add hlin.exp
        exact this.congr_deriv (by ring)
      have hne0 : 1 + Real.exp (sigmoidKappa σ * (Vth - V)) ≠ 0 := by linarith
      have hinv := (hasDerivAt_const V (1 : ℝ)).div hden hne0
      refine hinv.congr_deriv ?_
      ring
    have hfact : sigmoidRateDeriv Vth σ V =
        sigmoidKappa σ * sigmoidRate Vth σ V * (1 - sigmoidRate Vth σ V) := by
      unfold sigmoidRateDeriv sigmoidRate
      have hne0 : 1 + Real.exp (sigmoidKappa σ * (Vth - V)) ≠ 0 := by linarith
      field_simp [hne0]
      ring
    have hkpos : 0 < sigmoidKappa σ := by
      unfold sigmoidKappa
      exact div_pos Real.pi_pos (mul_pos hsq3 hσ)
    have hdpos : 0 < sigmoidRateDeriv Vth σ V := by
      rw [hfact]
      exact mul_pos (mul_pos hkpos hQpos) (sub_pos.mpr hQlt1)
    exact ⟨htanh_eq, hQpos, hQlt1, hderiv, hfact, hdpos⟩
  · intro Vth Vss Qss hV hQ0 hQhalf
    have hinv_gt : 1 < Qss⁻¹ - 1 := by
      have h2 : (2 : ℝ) < Qss⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hQ0]
        linarith
      linarith
    have hlog_pos : 0 < Real.log (Qss⁻¹ - 1) := Real.log_pos hinv_gt
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hσpos : 0 < effectiveSigmaEq10 Vth Vss Qss := by
      unfold effectiveSigmaEq10
      exact mul_pos (div_pos (sub_pos.mpr hV) hlog_pos) (div_pos Real.pi_pos hsq3)
    refine ⟨hσpos, ?_⟩
    unfold sigmoidRate sigmoidKappa effectiveSigmaEq10
    have harg : Real.pi / (Real.sqrt 3 * (((Vth - Vss) / Real.log (Qss⁻¹ - 1)) *
        (Real.pi / Real.sqrt 3))) * (Vth - Vss) = Real.log (Qss⁻¹ - 1) := by
      have h1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have h2 : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3
      have h3 : Vth - Vss ≠ 0 := ne_of_gt (sub_pos.mpr hV)
      have h4 : Real.log (Qss⁻¹ - 1) ≠ 0 := ne_of_gt hlog_pos
      field_simp [h1, h2, h3, h4]
    rw [harg, Real.exp_log (by linarith)]
    have hQ0' : Qss ≠ 0 := ne_of_gt hQ0
    field_simp [hQ0']
    ring
  · norm_num
  · intro Jao no Qo τα hJ hno hQo hτα
    have hτ0 : τα ≠ 0 := ne_of_gt hτα
    let F : ℝ → ℝ := fun s => -((1 : ℝ) / 2) * Jao ^ 2 * no * Qo * τα * Real.exp (-2 * s / τα)
    have hderiv : ∀ s ∈ Ioi (0 : ℝ),
        HasDerivAt F (Jao ^ 2 * no * Qo * Real.exp (-2 * s / τα)) s := by
      intro s _
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * x / τα))
          ((-2 / τα) * Real.exp (-2 * s / τα)) s := by
        have hlin : HasDerivAt (fun x : ℝ => -2 * x / τα) (-2 / τα) s := by
          have h1 := ((hasDerivAt_id s).const_mul (-2 : ℝ)).div_const τα
          simpa using h1
        simpa [mul_comm] using hlin.exp
      have hF := hexp.const_mul (-((1 : ℝ) / 2) * Jao ^ 2 * no * Qo * τα)
      refine hF.congr_deriv ?_
      field_simp [hτ0]
    have hcont : ContinuousWithinAt F (Ici 0) 0 := by
      have hlin : HasDerivAt (fun x : ℝ => -2 * x / τα) (-2 / τα) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)).div_const τα
      exact (hlin.exp.const_mul (-((1 : ℝ) / 2) * Jao ^ 2 * no * Qo * τα)).continuousAt.continuousWithinAt
    have hnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ Jao ^ 2 * no * Qo * Real.exp (-2 * s / τα) := by
      intro s _; positivity
    have htend : Tendsto F atTop (𝓝 0) := by
      have hτhalf : 0 < τα / 2 := half_pos hτα
      have hexp : Tendsto (fun s : ℝ => Real.exp (-2 * s / τα)) atTop (𝓝 0) := by
        refine (tendsto_exp_neg_div_atTop hτhalf).congr fun s => ?_
        congr 1; field_simp [hτ0]
      have hmul := hexp.const_mul (-((1 : ℝ) / 2) * Jao ^ 2 * no * Qo * τα)
      rw [mul_zero] at hmul
      exact hmul.congr fun _ => rfl
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend
    have hvar : (∫ s in Ioi (0 : ℝ), Jao ^ 2 * no * Qo * Real.exp (-2 * s / τα)) =
        ouVarTrue Jao no Qo τα := by
      rw [hint]
      simp only [F, ouVarTrue, mul_zero, zero_div, Real.exp_zero, mul_one]
      ring
    have hrel : ouVarPublished Jao no Qo τα = 2 * ouVarTrue Jao no Qo τα := by
      unfold ouVarPublished ouVarTrue; ring
    have hvp : 0 < ouVarTrue Jao no Qo τα := by unfold ouVarTrue; positivity
    have hsig : ouSigmaPublished Jao no Qo τα = Real.sqrt 2 * ouSigmaTrue Jao no Qo τα := by
      unfold ouSigmaPublished ouSigmaTrue
      rw [hrel, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hlt : ouSigmaTrue Jao no Qo τα < ouSigmaPublished Jao no Qo τα := by
      rw [hsig]
      have hsq2 : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hspos : 0 < ouSigmaTrue Jao no Qo τα := Real.sqrt_pos.mpr hvp
      nlinarith
    exact ⟨hvar, hrel, hsig, hlt⟩
  · unfold ouVarPublished ouVarTrue; norm_num
  · intro r t dt hr ht hdt hdt1
    have hdt0 : dt ≠ 0 := ne_of_gt hdt
    have hrep : eq6IntegralRepaired r t dt = r := by
      unfold eq6IntegralRepaired
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp [hdt0]
      ring
    have hpub : eq6IntegralPublished r t dt = r * t * (1 - 1 / dt) := by
      unfold eq6IntegralPublished
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp [hdt0]
    have hneg : eq6IntegralPublished r t dt < 0 := by
      rw [hpub]
      have h1 : 1 < 1 / dt := (one_lt_div hdt).mpr hdt1
      have h2 : 1 - 1 / dt < 0 := by linarith
      exact mul_neg_of_pos_of_neg (mul_pos hr ht) h2
    exact ⟨hrep, hpub, hneg⟩
  · intro r t hr ht
    have h_eq : ∀ᶠ dt in 𝓝[>] (0 : ℝ), eq6IntegralPublished r t dt = -((r * t) * dt⁻¹) + r * t := by
      filter_upwards [self_mem_nhdsWithin] with dt hdt
      have hdt0 : dt ≠ 0 := ne_of_gt hdt
      unfold eq6IntegralPublished
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp [hdt0]
      ring
    rw [tendsto_congr' h_eq]
    have hinv : Tendsto (fun dt : ℝ => dt⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun dt : ℝ => (r * t) * dt⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop (mul_pos hr ht) hinv
    have hneg : Tendsto (fun dt : ℝ => -((r * t) * dt⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    exact Filter.Tendsto.atBot_add hneg (tendsto_const_nhds (x := r * t))
  · intro Ncount Nα p dt _ hNα hp hdt
    unfold popRatePublished popRateRepaired
    have h1 : Nα ≠ 0 := ne_of_gt hNα
    have h2 : p ≠ 0 := ne_of_gt hp
    have h3 : dt ≠ 0 := ne_of_gt hdt
    field_simp [h1, h2, h3]

/-! ### Theorem 3: E-I balanced steady state (Eq. (14)) & ascending-branch saddle instability -/

/-- Exact E-I balanced steady-state analysis (Eq. (14)) and Erratum 3 audit:
    1. Exact determinant factorization `det(W) = J_IE (-J_II) (r_I - r_E)`.
    2. Eq. (14) admits a unique strictly positive solution `(Q_E, Q_I)` iff the ratio sequence
       `(r_O, r_I, r_E)` is strictly monotonic (`r_O > r_I > r_E` or `r_O < r_I < r_E`), with exact
       linear response `Q_α ∝ Q_o`.
    3. At Liang, Zhou & Zhou (2020)'s weights (`paperParams`), `r_O = 5/8 > r_I = 9/16 > r_E = 1/2`,
       yielding exact linear rates `Q_E = Q_o` and `Q_I = 4 Q_o` (`5 Hz, 20 Hz` at `Q_o = 5 Hz`).
    4. Erratum 3 (ascending-branch saddle instability): on `r_O < r_I < r_E`, `det(W) < 0`; under
       strong coupling, `charPoly6DScaledReal ... 0 < 0` forces a strictly positive real eigenvalue
       `λ* > 0` by IVT, so the ascending branch cannot yield a stable balanced state. -/
theorem solution_balanced_steady_state_and_ascending_instability :
    (∀ JEE JIE JEI JII : ℝ, JIE ≠ 0 → JII ≠ 0 →
      recurrentDet JEE JIE JEI JII = JIE * (-JII) * (ratioI JEI JII - ratioE JEE JIE)) ∧
    (∀ JEO JIO JEE JIE JEI JII no nE nI Qo : ℝ,
      0 < JEO → 0 < JIO → 0 < JEE → 0 < JIE → JEI < 0 → JII < 0 →
      0 < no → 0 < nE → 0 < nI → 0 < Qo →
      ((∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
          balancedEqE JEO JEE JEI no nE nI Qo p.1 p.2 = 0 ∧
          balancedEqI JIO JIE JII no nE nI Qo p.1 p.2 = 0) ↔
        ((ratioO JEO JIO > ratioI JEI JII ∧ ratioI JEI JII > ratioE JEE JIE) ∨
         (ratioO JEO JIO < ratioI JEI JII ∧ ratioI JEI JII < ratioE JEE JIE)))) ∧
    (∀ Qo : ℝ, let p := paperParams
      ratioO p.JEO p.JIO = 5 / 8 ∧ ratioI p.JEI p.JII = 9 / 16 ∧ ratioE p.JEE p.JIE = 1 / 2 ∧
      balancedRateE p.JEO p.JIO p.JEE p.JIE p.JEI p.JII p.no p.nE Qo = Qo ∧
      balancedRateI p.JEO p.JIO p.JEE p.JIE p.JEI p.JII p.no p.nI Qo = 4 * Qo) ∧
    (∀ τE τI τdE τdI τr JEO JIO JEE JIE JEI JII gE gI : ℝ,
      0 < τE → 0 < τI → 0 < τdE → 0 < τdI → 0 < τr →
      0 < JEO → 0 < JIO → 0 < JEE → 0 < JIE → JEI < 0 → JII < 0 →
      0 < gE → 0 < gI →
      ratioO JEO JIO < ratioI JEI JII → ratioI JEI JII < ratioE JEE JIE →
      1 / (τE * τI) + (-JII) * gI / τE - JEE * gE / τI <
        gE * gI * (-recurrentDet JEE JIE JEI JII) →
      recurrentDet JEE JIE JEI JII < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        charPoly6DScaledReal τE τI τdE τdI τr JEE JIE JEI JII gE gI lam = 0) := by
  have hdet_fac : ∀ JEE JIE JEI JII : ℝ, JIE ≠ 0 → JII ≠ 0 →
      recurrentDet JEE JIE JEI JII = JIE * (-JII) * (ratioI JEI JII - ratioE JEE JIE) := by
    intro JEE JIE JEI JII hJIE hJII
    unfold recurrentDet ratioI ratioE
    field_simp [hJIE, hJII]
    ring
  refine ⟨hdet_fac, ?_, ?_, ?_⟩
  · intro JEO JIO JEE JIE JEI JII no nE nI Qo hJEO hJIO hJEE hJIE hJEI hJII hno hnE hnI hQo
    have hJIO0 : JIO ≠ 0 := ne_of_gt hJIO
    have hJIE0 : JIE ≠ 0 := ne_of_gt hJIE
    have hJII0 : JII ≠ 0 := ne_of_lt hJII
    have hnE0 : nE ≠ 0 := ne_of_gt hnE
    have hnI0 : nI ≠ 0 := ne_of_gt hnI
    have hdet_eq := hdet_fac JEE JIE JEI JII hJIE0 hJII0
    constructor
    · rintro ⟨⟨QE, QI⟩, ⟨hQE, hQI, hEqE, hEqI⟩, huniq⟩
      have hdet_ne : recurrentDet JEE JIE JEI JII ≠ 0 := by
        intro hdet0
        have hrat : ratioI JEI JII = ratioE JEE JIE := by
          rw [hdet_eq] at hdet0
          have hpos : 0 < JIE * (-JII) := mul_pos hJIE (neg_pos.mpr hJII)
          linarith [mul_eq_zero.mp hdet0 |>.resolve_left (ne_of_gt hpos)]
        -- If det(W) = 0, shifting (QE, QI) along nullspace gives a second positive solution!
        let eps : ℝ := min (QE / 2) (QI * nI * (-JII) / (2 * nE * JIE))
        have heps : 0 < eps := by
          apply lt_min (half_pos hQE)
          exact div_pos (mul_pos (mul_pos hQI hnI) (neg_pos.mpr hJII)) (by positivity)
        let QE2 := QE + eps
        let QI2 := QI + eps * nE * JIE / (nI * (-JII))
        have hQE2 : 0 < QE2 := by dsimp [QE2]; linarith
        have hQI2 : 0 < QI2 := by
          dsimp [QI2]
          have : 0 < eps * nE * JIE / (nI * (-JII)) := by
            exact div_pos (mul_pos (mul_pos heps hnE) hJIE) (mul_pos hnI (neg_pos.mpr hJII))
          linarith
        have hJEI_eq : JEI = JEE * JII / JIE := by
          unfold ratioI ratioE at hrat
          field_simp [hJIE0, hJII0] at hrat ⊢
          linarith
        have hE2 : balancedEqE JEO JEE JEI no nE nI Qo QE2 QI2 = 0 := by
          unfold balancedEqE at hEqE ⊢
          dsimp [QE2, QI2]
          rw [hJEI_eq]
          have hneg : -JII ≠ 0 := ne_of_gt (neg_pos.mpr hJII)
          field_simp [hJIE0, hnI0, hneg]
          have hEqE' : (JEO * no * Qo + JEE * nE * QE) * JIE + JEE * JII * nI * QI = 0 := by
            rw [hJEI_eq] at hEqE
            field_simp [hJIE0] at hEqE
            linarith
          nlinarith
        have hI2 : balancedEqI JIO JIE JII no nE nI Qo QE2 QI2 = 0 := by
          unfold balancedEqI at hEqI ⊢
          dsimp [QE2, QI2]
          have hneg : -JII ≠ 0 := ne_of_gt (neg_pos.mpr hJII)
          field_simp [hnI0, hneg]
          nlinarith
        have heq_pair := huniq (QE2, QI2) ⟨hQE2, hQI2, hE2, hI2⟩
        have : QE2 = QE := congrArg Prod.fst heq_pair
        dsimp [QE2] at this
        linarith
      -- Solve for QE and QI explicitly from hEqE, hEqI:
      have hQE_sol : QE = (JIO / JIE) * ((ratioO JEO JIO - ratioI JEI JII) /
          (ratioI JEI JII - ratioE JEE JIE)) * (no * Qo / nE) := by
        have hcomb : JII * balancedEqE JEO JEE JEI no nE nI Qo QE QI -
            JEI * balancedEqI JIO JIE JII no nE nI Qo QE QI = 0 := by
          rw [hEqE, hEqI]; ring
        unfold balancedEqE balancedEqI at hcomb
        unfold ratioO ratioI ratioE
        have hdiff : JEI / JII - JEE / JIE ≠ 0 := by
          intro hz
          apply hdet_ne
          rw [hdet_eq, ratioI, ratioE, hz, mul_zero]
        have hdet' : JEE * JII - JEI * JIE ≠ 0 := by
          unfold recurrentDet at hdet_ne; exact hdet_ne
        have hlin : (JEE * JII - JEI * JIE) * (nE * QE) = (JEI * JIO - JEO * JII) * (no * Qo) := by
          linarith
        have hdiff_mul : JIE * JEI - JII * JEE ≠ 0 := by
          intro h; apply hdet'; linarith
        field_simp [hJIO0, hJIE0, hJII0, hnE0, hdiff_mul]
        linear_combination -hlin
      have hQI_sol : QI = (JIO / (-JII)) * ((ratioO JEO JIO - ratioE JEE JIE) /
          (ratioI JEI JII - ratioE JEE JIE)) * (no * Qo / nI) := by
        have hcomb : JIE * balancedEqE JEO JEE JEI no nE nI Qo QE QI -
            JEE * balancedEqI JIO JIE JII no nE nI Qo QE QI = 0 := by
          rw [hEqE, hEqI]; ring
        unfold balancedEqE balancedEqI at hcomb
        unfold ratioO ratioI ratioE
        have hdet' : JEE * JII - JEI * JIE ≠ 0 := by
          unfold recurrentDet at hdet_ne; exact hdet_ne
        have hdiff_mul : JIE * JEI - JII * JEE ≠ 0 := by
          intro h; apply hdet'; linarith
        have hneg : -JII ≠ 0 := ne_of_gt (neg_pos.mpr hJII)
        have hlin : (JEI * JIE - JEE * JII) * (nI * QI) = (JEE * JIO - JEO * JIE) * (no * Qo) := by
          linarith
        field_simp [hJIO0, hJIE0, hJII0, hnI0, hneg, hdiff_mul]
        linear_combination hlin
      have hc1 : 0 < (ratioO JEO JIO - ratioI JEI JII) / (ratioI JEI JII - ratioE JEE JIE) := by
        rw [hQE_sol] at hQE
        have ha : 0 < JIO / JIE := div_pos hJIO hJIE
        have hb : 0 < no * Qo / nE := div_pos (mul_pos hno hQo) hnE
        by_contra hle; push Not at hle
        have : (JIO / JIE) * ((ratioO JEO JIO - ratioI JEI JII) /
            (ratioI JEI JII - ratioE JEE JIE)) * (no * Qo / nE) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hle) (le_of_lt hb)
        linarith
      have hne_IE : ratioI JEI JII ≠ ratioE JEE JIE := by
        intro heq; apply hdet_ne; rw [hdet_eq, heq, sub_self, mul_zero]
      rcases lt_or_gt_of_ne hne_IE with hlt | hgt
      · right
        have hnum : ratioO JEO JIO - ratioI JEI JII < 0 := by
          by_contra hge; push Not at hge
          have : (ratioO JEO JIO - ratioI JEI JII) / (ratioI JEI JII - ratioE JEE JIE) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hge (le_of_lt (sub_neg.mpr hlt))
          linarith
        exact ⟨by linarith, hlt⟩
      · left
        have hnum : 0 < ratioO JEO JIO - ratioI JEI JII := by
          have := (div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp hc1
          linarith
        exact ⟨by linarith, hgt⟩
    · intro hord
      have hdet_ne : recurrentDet JEE JIE JEI JII ≠ 0 := by
        rw [hdet_eq]
        rcases hord with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ne_of_gt (mul_pos (mul_pos hJIE (neg_pos.mpr hJII)) (sub_pos.mpr h2))
        · exact ne_of_lt (mul_neg_of_pos_of_neg (mul_pos hJIE (neg_pos.mpr hJII)) (sub_neg.mpr h2))
      refine ⟨(balancedRateE JEO JIO JEE JIE JEI JII no nE Qo,
               balancedRateI JEO JIO JEE JIE JEI JII no nI Qo), ?_, ?_⟩
      · have hQE_pos : 0 < balancedRateE JEO JIO JEE JIE JEI JII no nE Qo := by
          unfold balancedRateE
          have hnum : -(JEO * JII - JEI * JIO) = JIO * (-JII) * (ratioO JEO JIO - ratioI JEI JII) := by
            unfold ratioO ratioI; field_simp [hJIO0, hJII0]
          rw [hnum, hdet_eq]
          rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_pos (mul_pos (mul_pos (mul_pos hJIO (neg_pos.mpr hJII)) (sub_pos.mpr h1)) (mul_pos hno hQo))
              (mul_pos hnE (mul_pos (mul_pos hJIE (neg_pos.mpr hJII)) (sub_pos.mpr h2)))
          · exact div_pos_of_neg_of_neg
              (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hJIO (neg_pos.mpr hJII)) (sub_neg.mpr h1)) (mul_pos hno hQo))
              (mul_neg_of_pos_of_neg hnE (mul_neg_of_pos_of_neg (mul_pos hJIE (neg_pos.mpr hJII)) (sub_neg.mpr h2)))
        have hQI_pos : 0 < balancedRateI JEO JIO JEE JIE JEI JII no nI Qo := by
          unfold balancedRateI
          have hnum : -(JEE * JIO - JEO * JIE) = JIO * JIE * (ratioO JEO JIO - ratioE JEE JIE) := by
            unfold ratioO ratioE; field_simp [hJIO0, hJIE0]; ring
          rw [hnum, hdet_eq]
          rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_pos (mul_pos (mul_pos (mul_pos hJIO hJIE) (sub_pos.mpr (lt_trans h2 h1))) (mul_pos hno hQo))
              (mul_pos hnI (mul_pos (mul_pos hJIE (neg_pos.mpr hJII)) (sub_pos.mpr h2)))
          · exact div_pos_of_neg_of_neg
              (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hJIO hJIE) (sub_neg.mpr (lt_trans h1 h2))) (mul_pos hno hQo))
              (mul_neg_of_pos_of_neg hnI (mul_neg_of_pos_of_neg (mul_pos hJIE (neg_pos.mpr hJII)) (sub_neg.mpr h2)))
        have hEqE : balancedEqE JEO JEE JEI no nE nI Qo
            (balancedRateE JEO JIO JEE JIE JEI JII no nE Qo)
            (balancedRateI JEO JIO JEE JIE JEI JII no nI Qo) = 0 := by
          unfold balancedEqE balancedRateE balancedRateI
          unfold recurrentDet at hdet_ne ⊢
          field_simp [hnE0, hnI0, hdet_ne]
          ring
        have hEqI : balancedEqI JIO JIE JII no nE nI Qo
            (balancedRateE JEO JIO JEE JIE JEI JII no nE Qo)
            (balancedRateI JEO JIO JEE JIE JEI JII no nI Qo) = 0 := by
          unfold balancedEqI balancedRateE balancedRateI
          unfold recurrentDet at hdet_ne ⊢
          have h1 : JIE * nE * (-(JEO * JII - JEI * JIO) * (no * Qo) / (nE * (JEE * JII - JEI * JIE))) =
              JIE * (-(JEO * JII - JEI * JIO) * (no * Qo)) / (JEE * JII - JEI * JIE) := by
            field_simp [hnE0, hdet_ne]
          have h2 : JII * nI * (-(JEE * JIO - JEO * JIE) * (no * Qo) / (nI * (JEE * JII - JEI * JIE))) =
              JII * (-(JEE * JIO - JEO * JIE) * (no * Qo)) / (JEE * JII - JEI * JIE) := by
            field_simp [hnI0, hdet_ne]
          rw [h1, h2]
          apply mul_right_cancel₀ hdet_ne
          rw [zero_mul, add_mul, add_mul, div_mul_cancel₀ _ hdet_ne, div_mul_cancel₀ _ hdet_ne]
          ring
        exact ⟨hQE_pos, hQI_pos, hEqE, hEqI⟩
      · rintro ⟨QE, QI⟩ ⟨_, _, hEqE, hEqI⟩
        apply Prod.ext
        · unfold balancedRateE
          have hcomb : JII * balancedEqE JEO JEE JEI no nE nI Qo QE QI -
              JEI * balancedEqI JIO JIE JII no nE nI Qo QE QI = 0 := by
            rw [hEqE, hEqI]; ring
          unfold balancedEqE balancedEqI at hcomb
          unfold recurrentDet at hdet_ne ⊢
          have hden : nE * (JEE * JII - JEI * JIE) ≠ 0 := mul_ne_zero hnE0 hdet_ne
          rw [eq_div_iff hden]
          linear_combination hcomb
        · unfold balancedRateI
          have hcomb : JIE * balancedEqE JEO JEE JEI no nE nI Qo QE QI -
              JEE * balancedEqI JIO JIE JII no nE nI Qo QE QI = 0 := by
            rw [hEqE, hEqI]; ring
          unfold balancedEqE balancedEqI at hcomb
          unfold recurrentDet at hdet_ne ⊢
          have hden : nI * (JEE * JII - JEI * JIE) ≠ 0 := mul_ne_zero hnI0 hdet_ne
          rw [eq_div_iff hden]
          linear_combination -hcomb
  · intro Qo
    dsimp only [paperParams, ratioO, ratioI, ratioE, balancedRateE, balancedRateI, recurrentDet]
    refine ⟨by norm_num, by norm_num, by norm_num, by ring, by ring⟩
  · intro τE τI τdE τdI τr JEO JIO JEE JIE JEI JII gE gI
      hτE hτI hτdE hτdI hτr _ _ _ hJIE _ hJII hgE hgI _ hIE hstrong
    have hdet_neg : recurrentDet JEE JIE JEI JII < 0 := by
      rw [hdet_fac JEE JIE JEI JII (ne_of_gt hJIE) (ne_of_lt hJII)]
      exact mul_neg_of_pos_of_neg (mul_pos hJIE (neg_pos.mpr hJII)) (sub_neg.mpr hIE)
    refine ⟨hdet_neg, ?_⟩
    let P : ℝ → ℝ := charPoly6DScaledReal τE τI τdE τdI τr JEE JIE JEI JII gE gI
    have hP0 : P 0 < 0 := by
      dsimp only [P, charPoly6DScaledReal]
      unfold recurrentDet at hstrong
      have hrew : ((0 + 1 / τE) * (τdE * 0 + 1) * (τr * 0 + 1) - JEE * gE) *
          ((0 + 1 / τI) * (τdI * 0 + 1) * (τr * 0 + 1) - JII * gI) - JEI * JIE * gE * gI =
          (1 / (τE * τI) + (-JII) * gI / τE - JEE * gE / τI) -
            gE * gI * (-(JEE * JII - JEI * JIE)) := by
        have h1 : τE ≠ 0 := ne_of_gt hτE
        have h2 : τI ≠ 0 := ne_of_gt hτI
        field_simp [h1, h2]
        ring
      linarith
    have hlead : Tendsto P atTop atTop := by
      -- For large lam, both factors in P tend to +∞!
      have hfac : ∀ τ τd J g : ℝ, 0 < τd → 0 < τr →
          Tendsto (fun lam : ℝ => (lam + 1 / τ) * (τd * lam + 1) * (τr * lam + 1) - J * g)
            atTop atTop := by
        intro τ τd J g hτd_pos hτr_pos
        have h1 : Tendsto (fun lam : ℝ => lam + 1 / τ) atTop atTop :=
          Filter.Tendsto.atTop_add tendsto_id tendsto_const_nhds
        have h2 : Tendsto (fun lam : ℝ => τd * lam + 1) atTop atTop :=
          Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hτd_pos tendsto_id) tendsto_const_nhds
        have h3 : Tendsto (fun lam : ℝ => τr * lam + 1) atTop atTop :=
          Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hτr_pos tendsto_id) tendsto_const_nhds
        have h123 := (h1.atTop_mul_atTop₀ h2).atTop_mul_atTop₀ h3
        simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add h123 tendsto_const_nhds
      have hA := hfac τE τdE JEE gE hτdE hτr
      have hB := hfac τI τdI JII gI hτdI hτr
      have hAB := Filter.Tendsto.atTop_add (hA.atTop_mul_atTop₀ hB)
        (tendsto_const_nhds (x := -(JEI * JIE * gE * gI)))
      refine hAB.congr fun x => ?_
      dsimp only [P, charPoly6DScaledReal]
      ring
    obtain ⟨R, hR⟩ := (tendsto_atTop.mp hlead 1).exists_forall_of_atTop
    let M := max R 1
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hPM : 0 < P M := lt_of_lt_of_le zero_lt_one (hR M (le_max_left R 1))
    have hcont : ContinuousOn P (Icc 0 M) := by
      unfold P charPoly6DScaledReal
      fun_prop
    have h0mem : (0 : ℝ) ∈ Icc (P 0) (P M) := ⟨le_of_lt hP0, le_of_lt hPM⟩
    obtain ⟨lam, hlam_mem, hPlam⟩ := intermediate_value_Icc (le_of_lt hM0) hcont h0mem
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam_mem.1 with h0 | hpos
      · exfalso; rw [← h0] at hPlam; linarith
      · exact hpos
    exact ⟨lam, hlam_pos, hPlam⟩

/-! ### Theorem 4: Exact 6D/4D/2D Jacobians & Published Eq. (15) Catastrophic Erratum Audit -/

/-- Exact determinant of a 4x4 matrix via Laplace expansion along row 0. -/
private lemma det_fin4_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := by decide
  have hs01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := by decide
  have hs02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := by decide
  have hs10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
  have hs11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
  have hs12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have hs20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
  have hs21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
  have hs22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have hs30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
  have hs31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
  have hs32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  have hsf0 : Fin.succ (0 : Fin 3) = 1 := by decide
  have hsf1 : Fin.succ (1 : Fin 3) = 2 := by decide
  have hsf2 : Fin.succ (2 : Fin 3) = 3 := by decide
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hsf0, hsf1, hsf2]
  norm_num
  ring

/-- Fast exact characteristic determinant of the true 6D mean-field Jacobian `J_true`. -/
private lemma det_char_jacobian6DTrue (τE τI τdE τdI τr JEE JIE JEI JII gE gI lam : ℝ)
    (hτdE : τdE ≠ 0) (hτdI : τdI ≠ 0) (hτr : τr ≠ 0) :
    (τdE * τdI * τr ^ 2) *
      (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).det =
      charPoly6DScaledReal τE τI τdE τdI τr JEE JIE JEI JII gE gI lam := by
  set M := lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
    jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI
  -- Expand along sparse row 2 (only entries at cols 2 and 3 are nonzero)
  have hrow2 : M.det =
      ∑ j : Fin 6, (-1 : ℝ) ^ (2 + (j : ℕ)) * M 2 j *
        (M.submatrix (Fin.succAbove 2) (Fin.succAbove j)).det := by
    simpa using Matrix.det_succ_row M 2
  have hM20 : M 2 0 = 0 := by simp [M, jacobian6DTrue]
  have hM21 : M 2 1 = 0 := by simp [M, jacobian6DTrue]
  have hM22 : M 2 2 = lam := by simp [M, jacobian6DTrue]
  have hM23 : M 2 3 = -1 := by simp [M, jacobian6DTrue]
  have hM24 : M 2 4 = 0 := by simp [M, jacobian6DTrue]
  have hM25 : M 2 5 = 0 := by simp [M, jacobian6DTrue]
  rw [hrow2, Fin.sum_univ_six, hM20, hM21, hM22, hM23, hM24, hM25]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  -- Now expand each of the two 5x5 minors along their sparse row 3 (original row 4: cols 4, 5 only)
  have hexp5 : ∀ j : Fin 6,
      (M.submatrix (Fin.succAbove 2) (Fin.succAbove j)).det =
        ∑ k : Fin 5, (-1 : ℝ) ^ (3 + (k : ℕ)) *
          (M.submatrix (Fin.succAbove 2) (Fin.succAbove j)) 3 k *
          ((M.submatrix (Fin.succAbove 2) (Fin.succAbove j)).submatrix
            (Fin.succAbove 3) (Fin.succAbove k)).det := fun j => by
    simpa using Matrix.det_succ_row (M.submatrix (Fin.succAbove 2) (Fin.succAbove j)) 3
  rw [hexp5 2, hexp5 3]
  simp only [Fin.sum_univ_five]
  -- Evaluate the sparse row 3 entries and compute only the 4 surviving 4x4 minors!
  have hzero_ent :
      M 4 0 = 0 ∧ M 4 1 = 0 ∧ M 4 2 = 0 ∧ M 4 3 = 0 ∧ M 4 4 = lam ∧ M 4 5 = -1 := by
    simp [M, jacobian6DTrue]
  simp only [Matrix.submatrix_apply]
  have hs23 : Fin.succAbove (2 : Fin 6) (3 : Fin 5) = 4 := by decide
  have hs20 : Fin.succAbove (2 : Fin 6) (0 : Fin 5) = 0 := by decide
  have hs21 : Fin.succAbove (2 : Fin 6) (1 : Fin 5) = 1 := by decide
  have hs22 : Fin.succAbove (2 : Fin 6) (2 : Fin 5) = 3 := by decide
  have hs24 : Fin.succAbove (2 : Fin 6) (4 : Fin 5) = 5 := by decide
  have hs30 : Fin.succAbove (3 : Fin 6) (0 : Fin 5) = 0 := by decide
  have hs31 : Fin.succAbove (3 : Fin 6) (1 : Fin 5) = 1 := by decide
  have hs32 : Fin.succAbove (3 : Fin 6) (2 : Fin 5) = 2 := by decide
  have hs33 : Fin.succAbove (3 : Fin 6) (3 : Fin 5) = 4 := by decide
  have hs34 : Fin.succAbove (3 : Fin 6) (4 : Fin 5) = 5 := by decide
  rw [hs23, hs20, hs21, hs22, hs24, hs30, hs31, hs32, hs33, hs34]
  rw [hzero_ent.1, hzero_ent.2.1, hzero_ent.2.2.1, hzero_ent.2.2.2.1,
    hzero_ent.2.2.2.2.1, hzero_ent.2.2.2.2.2]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  -- Only 4 determinants of 4x4 matrices remain!
  rw [det_fin4_expand, det_fin4_expand, det_fin4_expand, det_fin4_expand]
  simp only [Matrix.submatrix_apply]
  have hf30 : Fin.succAbove (3 : Fin 5) (0 : Fin 4) = 0 := by decide
  have hf31 : Fin.succAbove (3 : Fin 5) (1 : Fin 4) = 1 := by decide
  have hf32 : Fin.succAbove (3 : Fin 5) (2 : Fin 4) = 2 := by decide
  have hf33 : Fin.succAbove (3 : Fin 5) (3 : Fin 4) = 4 := by decide
  have hf40 : Fin.succAbove (4 : Fin 5) (0 : Fin 4) = 0 := by decide
  have hf41 : Fin.succAbove (4 : Fin 5) (1 : Fin 4) = 1 := by decide
  have hf42 : Fin.succAbove (4 : Fin 5) (2 : Fin 4) = 2 := by decide
  have hf43 : Fin.succAbove (4 : Fin 5) (3 : Fin 4) = 3 := by decide
  rw [hf30, hf31, hf32, hf33, hf40, hf41, hf42, hf43,
    hs20, hs21, hs22, hs23, hs24, hs30, hs31, hs32, hs33, hs34]
  simp [M, jacobian6DTrue]
  unfold charPoly6DScaledReal
  field_simp [hτdE, hτdI, hτr]
  ring

/-- Universal Hurwitz lemma: if a monic degree-4 polynomial over `ℝ` has positive constant term `a0 > 0`
    and nonpositive linear term `a1 ≤ 0`, it CANNOT have all 4 roots in the open left half-plane. -/
private lemma not_hurwitz_deg4_of_a1_le_zero {a3 a2 a1 a0 : ℝ} (ha0 : 0 < a0) (ha1 : a1 ≤ 0) :
    ¬ ∃ z1 z2 z3 z4 : ℂ,
      (∀ z : ℂ, (z - z1) * (z - z2) * (z - z3) * (z - z4) =
        z ^ 4 + (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z + (a0 : ℂ)) ∧
      z1.re < 0 ∧ z2.re < 0 ∧ z3.re < 0 ∧ z4.re < 0 := by
  rintro ⟨z1, z2, z3, z4, hfac, h1, h2, h3, h4⟩
  have hw_pos : ∀ w : ℂ, w.re < 0 → 0 < ((-w)⁻¹).re := by
    intro w hw
    rw [Complex.inv_re]
    have hre : 0 < (-w).re := by simp; linarith
    have hns : 0 < Complex.normSq (-w) := Complex.normSq_pos.mpr (by
      intro hz; have := congrArg Complex.re hz; simp at this; linarith)
    exact div_pos hre hns
  have hne : ∀ w : ℂ, w.re < 0 → -w ≠ 0 := by
    intro w hw hz; have := congrArg Complex.re hz; simp at this; linarith
  -- Match constant and linear coefficients via evaluation at 0 and derivative at 0:
  have ha0_eq : (-z1) * (-z2) * (-z3) * (-z4) = (a0 : ℂ) := by
    have h0 := hfac 0
    simpa using h0
  have ha1_eq : (-z2) * (-z3) * (-z4) + (-z1) * (-z3) * (-z4) +
      (-z1) * (-z2) * (-z4) + (-z1) * (-z2) * (-z3) = (a1 : ℂ) := by
    have hpoly : ∀ z : ℂ,
        ((z - z1) * (z - z2) * (z - z3) * (z - z4) - (a0 : ℂ)) =
        z * (z ^ 3 + (a3 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a1 : ℂ)) := by
      intro z; rw [hfac z]; ring
    have hlim : ∀ z : ℂ, z ≠ 0 →
        z ^ 3 + (-(z1 + z2 + z3 + z4)) * z ^ 2 +
          (z1 * z2 + z1 * z3 + z1 * z4 + z2 * z3 + z2 * z4 + z3 * z4) * z +
          ((-z2) * (-z3) * (-z4) + (-z1) * (-z3) * (-z4) +
            (-z1) * (-z2) * (-z4) + (-z1) * (-z2) * (-z3)) =
        z ^ 3 + (a3 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a1 : ℂ) := by
      intro z hz
      apply mul_left_cancel₀ hz
      have hp := hpoly z
      rw [← ha0_eq] at hp
      linear_combination hp
    have h1' := hlim 1 one_ne_zero
    have hm1 := hlim (-1) (by norm_num)
    have h2' := hlim 2 (by norm_num)
    have hm2 := hlim (-2) (by norm_num)
    linear_combination (4 * h1' + 4 * hm1 - h2' - hm2) / 6
  have hdiv_eq : (a1 : ℂ) / (a0 : ℂ) = (-z1)⁻¹ + (-z2)⁻¹ + (-z3)⁻¹ + (-z4)⁻¹ := by
    rw [← ha0_eq, ← ha1_eq]
    have hne1 : z1 ≠ 0 := neg_ne_zero.mp (hne z1 h1)
    have hne2 : z2 ≠ 0 := neg_ne_zero.mp (hne z2 h2)
    have hne3 : z3 ≠ 0 := neg_ne_zero.mp (hne z3 h3)
    have hne4 : z4 ≠ 0 := neg_ne_zero.mp (hne z4 h4)
    field_simp [hne1, hne2, hne3, hne4]
  have hre := congrArg Complex.re hdiv_eq
  have hLHS : ((a1 : ℂ) / (a0 : ℂ)).re = a1 / a0 := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hLHS, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have hsum_pos : 0 < ((-z1)⁻¹).re + ((-z2)⁻¹).re + ((-z3)⁻¹).re + ((-z4)⁻¹).re := by
    linarith [hw_pos z1 h1, hw_pos z2 h2, hw_pos z3 h3, hw_pos z4 h4]
  have hle : a1 / a0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha1 (le_of_lt ha0)
  linarith

/-- Exact factorization of the 6D, 4D, and 2D mean-field Jacobians and rigorous audit of
    Erratum 2 (catastrophic column-split/shift errors in published Eq. (15)):
    1. Exact 6D & 4D characteristic polynomials and determinant invariance
       `det(J_6) = det(J_2) / (τdE τdI τr^2)`, `det(J_4) = det(J_2) / (τdE τdI)`.
    2. Uncoupled (`gE = gI = 0`) `J_true` factors completely with all 6 strictly negative real eigenvalues.
    3. Published Eq. (15) `J_pub` has trace error `tr(J_pub) - tr(J_true) = 1/τdI + 1/τr > 0`
       (`-53/20` vs `-299/60` at paper params `τdI = 3, τr = 0.5`).
    4. Published uncoupled synaptic block `B_pub` has dimensional determinant defect
       `det(B_pub) = τr * det(B_true)` and linear coefficient `(τdI - τdE + τr^2)/(τdE τdI τr^2)`.
    5. At the paper's fast-inhibition benchmark `(τdE, τdI, τr) = (2, 1, 1/2)`, `B_pub` has
       `a_1 = -3/2 < 0` and CANNOT have all eigenvalues in the open left half-plane! -/
theorem solution_jacobian_factorization_and_eq15_erratum :
    (∀ τE τI τdE τdI τr JEE JIE JEI JII gE gI lam : ℝ,
      0 < τE → 0 < τI → 0 < τdE → 0 < τdI → 0 < τr →
      (τdE * τdI * τr ^ 2) *
        (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
          jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).det =
        charPoly6DScaledReal τE τI τdE τdI τr JEE JIE JEI JII gE gI lam ∧
      (τdE * τdI) *
        (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          jacobian4D τE τI τdE τdI JEE JIE JEI JII gE gI).det =
        ((lam + 1 / τE) * (τdE * lam + 1) - JEE * gE) *
          ((lam + 1 / τI) * (τdI * lam + 1) - JII * gI) - JEI * JIE * gE * gI) ∧
    (∀ τE τI τdE τdI τr JEE JIE JEI JII gE gI : ℝ,
      0 < τE → 0 < τI → 0 < τdE → 0 < τdI → 0 < τr →
      (jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).det =
        (jacobian2D τE τI JEE JIE JEI JII gE gI).det / (τdE * τdI * τr ^ 2) ∧
      (jacobian4D τE τI τdE τdI JEE JIE JEI JII gE gI).det =
        (jacobian2D τE τI JEE JIE JEI JII gE gI).det / (τdE * τdI) ∧
      (jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).trace =
        -(1 / τE) - 1 / τI - 1 / τdE - 1 / τdI - 2 / τr ∧
      (jacobian6DPublished τE τI τdE τdI τr JEE JIE JEI JII gE gI).trace =
        -(1 / τE) - 1 / τI - 1 / τdE - 1 / τr ∧
      (jacobian6DPublished τE τI τdE τdI τr JEE JIE JEI JII gE gI).trace -
        (jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).trace =
        1 / τdI + 1 / τr) ∧
    (∀ τdE τdI τr lam : ℝ, 0 < τdE → 0 < τdI → 0 < τr →
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - synapticBlockTrue τdE τdI τr).det =
        (lam + 1 / τdE) * (lam + 1 / τdI) * (lam + 1 / τr) ^ 2 ∧
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - synapticBlockPublished τdE τdI τr).det =
        lam ^ 4 + (1 / τdE + 1 / τr) * lam ^ 3 + (2 / (τdE * τr) + 1 / τdI) * lam ^ 2 +
          ((τdI - τdE + τr ^ 2) / (τdE * τdI * τr ^ 2)) * lam + 1 / (τdE * τdI * τr) ∧
      (synapticBlockPublished τdE τdI τr).det = τr * (synapticBlockTrue τdE τdI τr).det) ∧
    (∀ lam : ℝ,
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - synapticBlockPublished 2 1 (1 / 2)).det =
        lam ^ 4 + (5 / 2) * lam ^ 3 + 3 * lam ^ 2 + (-(3 / 2)) * lam + 1) ∧
    (¬ ∃ z1 z2 z3 z4 : ℂ,
      (∀ z : ℂ, (z - z1) * (z - z2) * (z - z3) * (z - z4) =
        z ^ 4 + ((5 / 2 : ℝ) : ℂ) * z ^ 3 + ((3 : ℝ) : ℂ) * z ^ 2 +
          ((-(3 / 2) : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ)) ∧
      z1.re < 0 ∧ z2.re < 0 ∧ z3.re < 0 ∧ z4.re < 0) := by
  have hchar : ∀ τE τI τdE τdI τr JEE JIE JEI JII gE gI lam : ℝ,
      0 < τE → 0 < τI → 0 < τdE → 0 < τdI → 0 < τr →
      (τdE * τdI * τr ^ 2) *
        (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
          jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).det =
        charPoly6DScaledReal τE τI τdE τdI τr JEE JIE JEI JII gE gI lam ∧
      (τdE * τdI) *
        (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          jacobian4D τE τI τdE τdI JEE JIE JEI JII gE gI).det =
        ((lam + 1 / τE) * (τdE * lam + 1) - JEE * gE) *
          ((lam + 1 / τI) * (τdI * lam + 1) - JII * gI) - JEI * JIE * gE * gI := by
    intro τE τI τdE τdI τr JEE JIE JEI JII gE gI lam _ _ hτdE hτdI hτr
    refine ⟨det_char_jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI lam
      (ne_of_gt hτdE) (ne_of_gt hτdI) (ne_of_gt hτr), ?_⟩
    rw [det_fin4_expand]
    simp [jacobian4D]
    have h1 : τdE ≠ 0 := ne_of_gt hτdE
    have h2 : τdI ≠ 0 := ne_of_gt hτdI
    field_simp [h1, h2]
    ring
  refine ⟨hchar, ?_, ?_, ?_, not_hurwitz_deg4_of_a1_le_zero (by norm_num) (by norm_num)⟩
  · intro τE τI τdE τdI τr JEE JIE JEI JII gE gI hτE hτI hτdE hτdI hτr
    obtain ⟨h6, h4⟩ := hchar τE τI τdE τdI τr JEE JIE JEI JII gE gI 0 hτE hτI hτdE hτdI hτr
    have hdet2 : (jacobian2D τE τI JEE JIE JEI JII gE gI).det =
        charPoly6DScaledReal τE τI τdE τdI τr JEE JIE JEI JII gE gI 0 := by
      simp only [jacobian2D, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, charPoly6DScaledReal]
      ring
    have hneg6 : ((0 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).det =
        (jacobian6DTrue τE τI τdE τdI τr JEE JIE JEI JII gE gI).det := by
      simp [Matrix.det_neg, Fintype.card_fin]
      norm_num
    have hneg4 : ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        jacobian4D τE τI τdE τdI JEE JIE JEI JII gE gI).det =
        (jacobian4D τE τI τdE τdI JEE JIE JEI JII gE gI).det := by
      simp [Matrix.det_neg, Fintype.card_fin]
      norm_num
    have hden6 : τdE * τdI * τr ^ 2 ≠ 0 := by positivity
    have hden4 : τdE * τdI ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hneg6] at h6
      rw [hdet2, ← h6, mul_div_cancel_left₀ _ hden6]
    · rw [hneg4] at h4
      have h4_eq : ((0 + 1 / τE) * (τdE * 0 + 1) - JEE * gE) *
          ((0 + 1 / τI) * (τdI * 0 + 1) - JII * gI) - JEI * JIE * gE * gI =
          (jacobian2D τE τI JEE JIE JEI JII gE gI).det := by
        rw [hdet2]; unfold charPoly6DScaledReal; ring
      rw [h4_eq] at h4
      rw [← h4, mul_div_cancel_left₀ _ hden4]
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, jacobian6DTrue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, jacobian6DPublished,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, jacobian6DTrue, jacobian6DPublished,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  · intro τdE τdI τr lam hτdE hτdI hτr
    have h1 : τdE ≠ 0 := ne_of_gt hτdE
    have h2 : τdI ≠ 0 := ne_of_gt hτdI
    have h3 : τr ≠ 0 := ne_of_gt hτr
    have hBT : ∀ l : ℝ,
        (l • (1 : Matrix (Fin 4) (Fin 4) ℝ) - synapticBlockTrue τdE τdI τr).det =
          (l + 1 / τdE) * (l + 1 / τdI) * (l + 1 / τr) ^ 2 := by
      intro l
      rw [det_fin4_expand]
      simp [synapticBlockTrue]
      field_simp [h1, h2, h3]
      ring
    have hBP : ∀ l : ℝ,
        (l • (1 : Matrix (Fin 4) (Fin 4) ℝ) - synapticBlockPublished τdE τdI τr).det =
          l ^ 4 + (1 / τdE + 1 / τr) * l ^ 3 + (2 / (τdE * τr) + 1 / τdI) * l ^ 2 +
            ((τdI - τdE + τr ^ 2) / (τdE * τdI * τr ^ 2)) * l + 1 / (τdE * τdI * τr) := by
      intro l
      rw [det_fin4_expand]
      simp [synapticBlockPublished]
      field_simp [h1, h2, h3]
      ring
    refine ⟨hBT lam, hBP lam, ?_⟩
    have h0T := hBT 0
    have h0P := hBP 0
    simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin,
      Even.neg_pow (by decide : Even 4), one_pow, one_mul, zero_add] at h0T h0P
    rw [h0T, h0P]
    field_simp [h1, h2, h3]
    ring
  · intro lam
    rw [det_fin4_expand]
    simp [synapticBlockPublished]
    ring

/-! ### Theorem 5: 2D stability impossibility vs. 6D slow-inhibition Hopf bifurcation -/

private lemma hurwitzMinor4_formula (c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    hurwitzMinor4 c0 c1 c2 c3 c4 c5 c6 =
      -c0 ^ 2 * c5 ^ 2 - c0 * c1 * c3 * c6 + 2 * c0 * c1 * c4 * c5 + c0 * c2 * c3 * c5 -
        c0 * c3 ^ 2 * c4 + c1 ^ 2 * c2 * c6 - c1 ^ 2 * c4 ^ 2 - c1 * c2 ^ 2 * c5 +
        c1 * c2 * c3 * c4 := by
  unfold hurwitzMinor4
  rw [det_fin4_expand]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hurwitzMinor5_formula (c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    hurwitzMinor5 c0 c1 c2 c3 c4 c5 c6 =
      -c0 ^ 2 * c5 ^ 3 - 3 * c0 * c1 * c3 * c5 * c6 + 2 * c0 * c1 * c4 * c5 ^ 2 +
        c0 * c2 * c3 * c5 ^ 2 + c0 * c3 ^ 3 * c6 - c0 * c3 ^ 2 * c4 * c5 -
        c1 ^ 3 * c6 ^ 2 + 2 * c1 ^ 2 * c2 * c5 * c6 + c1 ^ 2 * c3 * c4 * c6 -
        c1 ^ 2 * c4 ^ 2 * c5 - c1 * c2 ^ 2 * c5 ^ 2 - c1 * c2 * c3 ^ 2 * c6 +
        c1 * c2 * c3 * c4 * c5 := by
  unfold hurwitzMinor5
  rw [Matrix.det_succ_column _ 4]
  simp only [Fin.sum_univ_five]
  have hz0 : (!![ c1, c3, c5, 0,  0;
                  c0, c2, c4, c6, 0;
                  0,  c1, c3, c5, 0;
                  0,  c0, c2, c4, c6;
                  0,  0,  c1, c3, c5 ] : Matrix (Fin 5) (Fin 5) ℝ) 0 4 = 0 := by
    simp [Matrix.of_apply, Matrix.cons_val]
  have hz1 : (!![ c1, c3, c5, 0,  0;
                  c0, c2, c4, c6, 0;
                  0,  c1, c3, c5, 0;
                  0,  c0, c2, c4, c6;
                  0,  0,  c1, c3, c5 ] : Matrix (Fin 5) (Fin 5) ℝ) 1 4 = 0 := by
    simp [Matrix.of_apply, Matrix.cons_val]
  have hz2 : (!![ c1, c3, c5, 0,  0;
                  c0, c2, c4, c6, 0;
                  0,  c1, c3, c5, 0;
                  0,  c0, c2, c4, c6;
                  0,  0,  c1, c3, c5 ] : Matrix (Fin 5) (Fin 5) ℝ) 2 4 = 0 := by
    simp [Matrix.of_apply, Matrix.cons_val]
  rw [hz0, hz1, hz2]
  simp only [mul_zero, zero_mul, zero_add]
  rw [det_fin4_expand, det_fin4_expand]
  simp only [Matrix.submatrix_apply]
  have hf30 : Fin.succAbove (3 : Fin 5) (0 : Fin 4) = 0 := by decide
  have hf31 : Fin.succAbove (3 : Fin 5) (1 : Fin 4) = 1 := by decide
  have hf32 : Fin.succAbove (3 : Fin 5) (2 : Fin 4) = 2 := by decide
  have hf33 : Fin.succAbove (3 : Fin 5) (3 : Fin 4) = 4 := by decide
  have hf40 : Fin.succAbove (4 : Fin 5) (0 : Fin 4) = 0 := by decide
  have hf41 : Fin.succAbove (4 : Fin 5) (1 : Fin 4) = 1 := by decide
  have hf42 : Fin.succAbove (4 : Fin 5) (2 : Fin 4) = 2 := by decide
  have hf43 : Fin.succAbove (4 : Fin 5) (3 : Fin 4) = 3 := by decide
  rw [hf30, hf31, hf32, hf33, hf40, hf41, hf42, hf43]
  simp
  ring

private lemma bench_hurwitz_positive_at {τdI : ℝ}
    (h1 : 0 < hurwitzD1 (benchC1 τdI))
    (h2 : 0 < hurwitzD2 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI))
    (h3 : 0 < hurwitzMinor3 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
      (benchC4 τdI) (benchC5 τdI))
    (h4 : 0 < hurwitzMinor4 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
      (benchC4 τdI) (benchC5 τdI) benchC6)
    (h5 : 0 < hurwitzMinor5 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
      (benchC4 τdI) (benchC5 τdI) benchC6) :
    0 < hurwitzD1 (benchC1 τdI) ∧
    0 < hurwitzD2 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI) ∧
    0 < hurwitzMinor3 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
      (benchC4 τdI) (benchC5 τdI) ∧
    0 < hurwitzMinor4 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
      (benchC4 τdI) (benchC5 τdI) benchC6 ∧
    0 < hurwitzMinor5 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
      (benchC4 τdI) (benchC5 τdI) benchC6 :=
  ⟨h1, h2, h3, h4, h5⟩

/-- Exact 2D vs. 6D Hopf bifurcation theorem at Liang, Zhou & Zhou (2020)'s E-I balanced benchmark:
    1. Exact 2D instantaneous Hopf characterization (requiring `J_EE g_E = 1/τE + 1/τI + (-J_II) g_I`
       and `(-J_EI) J_IE g_E g_I > (1/τI + (-J_II) g_I)^2`), proving the paper's benchmark
       `(gE = 18/5, gI = 5/2)` is strictly stable in 2D (`tr = -1227/500 < 0`, `det = 3193/5000 > 0`),
       so slow inhibitory synaptic kinetics are mathematically essential for oscillation.
    2. Exact complex affine decomposition `P_6(λ; τdI) = τdI M(λ) + N(λ)` and exact complex
       derivative `HasDerivAt P_6 (∂_λ P_6) λ`.
    3. Exact polynomial expansion of `charPoly6DScaledReal` in terms of `benchC0..benchC6`,
       strictly positive constant term `benchC6 = 3193/5000 > 0` (excluding saddle-node),
       all 5 Hurwitz minors strictly positive at `τdI ∈ {1, 2, 3}`, and sign flip of `D_5 < 0`
       at `τdI ∈ {7/2, 4}` (yielding a Hurwitz zero in `(3, 7/2)`).
    4. Exact existence of a simple purely imaginary Hopf pair `±i ω_c` with
       `ω_c ∈ (0.612, 0.614)` rad/ms (`f_c ≈ 97.5 Hz`, gamma band), `τdI_c ∈ (3.0, 3.2)` ms,
       `P_6(i ω_c; τdI_c) = 0`, `∂_λ P_6(i ω_c; τdI_c) ≠ 0`, and strictly positive Hopf
       transversality `Re(-M(i ω_c) / ∂_λ P_6(i ω_c; τdI_c)) > 0`. -/
theorem solution_2d_stability_vs_6d_hopf_bifurcation :
    (∀ τE τI JEE JIE JEI JII gE gI : ℝ,
      ((jacobian2D τE τI JEE JIE JEI JII gE gI).trace = 0 ∧
        0 < (jacobian2D τE τI JEE JIE JEI JII gE gI).det) ↔
      (JEE * gE = 1 / τE + 1 / τI + (-JII) * gI ∧
        (1 / τI + (-JII) * gI) ^ 2 < (-JEI) * JIE * gE * gI)) ∧
    ((jacobian2D 20 10 (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25)) (18 / 5) (5 / 2)).trace =
        -(1227 / 500) ∧
      (jacobian2D 20 10 (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25)) (18 / 5) (5 / 2)).det =
        3193 / 5000) ∧
    (∀ τE τI τdE τdI τr JEE JIE JEI JII gE gI : ℝ, ∀ lam : ℂ,
      charPoly6DScaledComplex τE τI τdE τdI τr JEE JIE JEI JII gE gI lam =
        (τdI : ℂ) * charPoly6D_M τE τI τdE τr JEE gE lam +
          charPoly6D_N τE τI τdE τr JEE JIE JEI JII gE gI lam ∧
      HasDerivAt (charPoly6DScaledComplex τE τI τdE τdI τr JEE JIE JEI JII gE gI)
        (charPoly6D_dLam τE τI τdE τdI τr JEE JII gE gI lam) lam) ∧
    (∀ τdI lam : ℝ,
      charPoly6DScaledReal 20 10 2 τdI (1 / 2) (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25))
        (18 / 5) (5 / 2) lam =
      benchC0 τdI * lam ^ 6 + benchC1 τdI * lam ^ 5 + benchC2 τdI * lam ^ 4 +
        benchC3 τdI * lam ^ 3 + benchC4 τdI * lam ^ 2 + benchC5 τdI * lam + benchC6) ∧
    ((0 < hurwitzMinor5 (benchC0 1) (benchC1 1) (benchC2 1) (benchC3 1) (benchC4 1) (benchC5 1) benchC6 ∧
      0 < hurwitzMinor5 (benchC0 2) (benchC1 2) (benchC2 2) (benchC3 2) (benchC4 2) (benchC5 2) benchC6 ∧
      0 < hurwitzMinor5 (benchC0 3) (benchC1 3) (benchC2 3) (benchC3 3) (benchC4 3) (benchC5 3) benchC6) ∧
     (hurwitzMinor5 (benchC0 (7 / 2)) (benchC1 (7 / 2)) (benchC2 (7 / 2)) (benchC3 (7 / 2))
        (benchC4 (7 / 2)) (benchC5 (7 / 2)) benchC6 < 0 ∧
      hurwitzMinor5 (benchC0 4) (benchC1 4) (benchC2 4) (benchC3 4)
        (benchC4 4) (benchC5 4) benchC6 < 0) ∧
     (∀ τdI ∈ ({1, 2, 3, (7 : ℝ) / 2, 4} : Set ℝ),
      0 < hurwitzD1 (benchC1 τdI) ∧
      0 < hurwitzD2 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI) ∧
      0 < hurwitzMinor3 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
        (benchC4 τdI) (benchC5 τdI) ∧
      0 < hurwitzMinor4 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
        (benchC4 τdI) (benchC5 τdI) benchC6)) ∧
    (∃ τc : ℝ, 3 < τc ∧ τc < 7 / 2 ∧
      hurwitzMinor5 (benchC0 τc) (benchC1 τc) (benchC2 τc) (benchC3 τc)
        (benchC4 τc) (benchC5 τc) benchC6 = 0) ∧
    (∃ ωc τc : ℝ, 153 / 250 < ωc ∧ ωc < 307 / 500 ∧ 3 < τc ∧ τc < 16 / 5 ∧
      charPoly6DScaledComplex 20 10 2 τc (1 / 2) (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25))
        (18 / 5) (5 / 2) (Complex.I * (ωc : ℂ)) = 0 ∧
      charPoly6D_dLam 20 10 2 τc (1 / 2) (9 / 25) (-(36 / 25)) (18 / 5) (5 / 2)
        (Complex.I * (ωc : ℂ)) ≠ 0 ∧
      0 < (-(charPoly6D_M 20 10 2 (1 / 2) (9 / 25) (18 / 5) (Complex.I * (ωc : ℂ))) /
        charPoly6D_dLam 20 10 2 τc (1 / 2) (9 / 25) (-(36 / 25)) (18 / 5) (5 / 2)
          (Complex.I * (ωc : ℂ))).re) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τE τI JEE JIE JEI JII gE gI
    simp only [jacobian2D, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [neg_div, neg_div]
    constructor
    · rintro ⟨htr, hdet⟩
      have h1 : JEE * gE = 1 / τE + 1 / τI + (-JII) * gI := by linarith
      refine ⟨h1, ?_⟩
      have hsum : -(1 / τE) + JEE * gE = 1 / τI + (-JII) * gI := by linarith
      have hneg : -(1 / τI) + JII * gI = -(1 / τI + (-JII) * gI) := by ring
      rw [hsum, hneg] at hdet
      nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      have hsum : -(1 / τE) + JEE * gE = 1 / τI + (-JII) * gI := by linarith
      have hneg : -(1 / τI) + JII * gI = -(1 / τI + (-JII) * gI) := by ring
      rw [hsum, hneg]
      nlinarith
  · simp only [jacobian2D, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro τE τI τdE τdI τr JEE JIE JEI JII gE gI lam
    refine ⟨?_, ?_⟩
    · unfold charPoly6DScaledComplex charPoly6D_M charPoly6D_N
      ring
    · unfold charPoly6DScaledComplex charPoly6D_dLam
      have hA1 : HasDerivAt (fun z : ℂ => z + (1 / τE : ℂ)) 1 lam := by
        simpa using (hasDerivAt_id' lam).add_const (1 / τE : ℂ)
      have hA2 : HasDerivAt (fun z : ℂ => (τdE : ℂ) * z + 1) (τdE : ℂ) lam := by
        have := ((hasDerivAt_id' lam).const_mul (τdE : ℂ)).add_const (1 : ℂ)
        exact this.congr_deriv (by ring)
      have hA3 : HasDerivAt (fun z : ℂ => (τr : ℂ) * z + 1) (τr : ℂ) lam := by
        have := ((hasDerivAt_id' lam).const_mul (τr : ℂ)).add_const (1 : ℂ)
        exact this.congr_deriv (by ring)
      have hAE : HasDerivAt
          (fun z : ℂ => (z + (1 / τE : ℂ)) * ((τdE : ℂ) * z + 1) * ((τr : ℂ) * z + 1) - (JEE * gE : ℂ))
          (((τdE : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) +
            (lam + (1 / τE : ℂ)) * (τdE : ℂ) * ((τr : ℂ) * lam + 1) +
            (lam + (1 / τE : ℂ)) * ((τdE : ℂ) * lam + 1) * (τr : ℂ)) lam := by
        have hm := ((hA1.mul hA2).mul hA3).sub_const (JEE * gE : ℂ)
        refine hm.congr_deriv ?_
        simp only [Pi.mul_apply]
        ring
      have hB1 : HasDerivAt (fun z : ℂ => z + (1 / τI : ℂ)) 1 lam := by
        simpa using (hasDerivAt_id' lam).add_const (1 / τI : ℂ)
      have hB2 : HasDerivAt (fun z : ℂ => (τdI : ℂ) * z + 1) (τdI : ℂ) lam := by
        have := ((hasDerivAt_id' lam).const_mul (τdI : ℂ)).add_const (1 : ℂ)
        exact this.congr_deriv (by ring)
      have hAI : HasDerivAt
          (fun z : ℂ => (z + (1 / τI : ℂ)) * ((τdI : ℂ) * z + 1) * ((τr : ℂ) * z + 1) - (JII * gI : ℂ))
          (((τdI : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) +
            (lam + (1 / τI : ℂ)) * (τdI : ℂ) * ((τr : ℂ) * lam + 1) +
            (lam + (1 / τI : ℂ)) * ((τdI : ℂ) * lam + 1) * (τr : ℂ)) lam := by
        have hm := ((hB1.mul hB2).mul hA3).sub_const (JII * gI : ℂ)
        refine hm.congr_deriv ?_
        simp only [Pi.mul_apply]
        ring
      have hP := (hAE.mul hAI).sub_const (JEI * JIE * gE * gI : ℂ)
      refine hP.congr_deriv ?_
      ring
  · intro τdI lam
    unfold charPoly6DScaledReal benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6
    ring
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hurwitzMinor5_formula]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    · rw [hurwitzMinor5_formula]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    · rw [hurwitzMinor5_formula]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    · rw [hurwitzMinor5_formula]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    · rw [hurwitzMinor5_formula]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    · intro τdI hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      · refine ⟨?_, ?_, ?_, ?_⟩
        · unfold hurwitzD1 benchC1; norm_num
        · unfold hurwitzD2 benchC0 benchC1 benchC2 benchC3; norm_num
        · unfold hurwitzMinor3 benchC0 benchC1 benchC2 benchC3 benchC4 benchC5; norm_num
        · rw [hurwitzMinor4_formula]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
  · let D5 : ℝ → ℝ := fun τdI =>
      hurwitzMinor5 (benchC0 τdI) (benchC1 τdI) (benchC2 τdI) (benchC3 τdI)
        (benchC4 τdI) (benchC5 τdI) benchC6
    have hD5_eq : ∀ τdI : ℝ, D5 τdI =
        -(benchC0 τdI) ^ 2 * (benchC5 τdI) ^ 3 -
          3 * benchC0 τdI * benchC1 τdI * benchC3 τdI * benchC5 τdI * benchC6 +
          2 * benchC0 τdI * benchC1 τdI * benchC4 τdI * (benchC5 τdI) ^ 2 +
          benchC0 τdI * benchC2 τdI * benchC3 τdI * (benchC5 τdI) ^ 2 +
          benchC0 τdI * (benchC3 τdI) ^ 3 * benchC6 -
          benchC0 τdI * (benchC3 τdI) ^ 2 * benchC4 τdI * benchC5 τdI -
          (benchC1 τdI) ^ 3 * benchC6 ^ 2 +
          2 * (benchC1 τdI) ^ 2 * benchC2 τdI * benchC5 τdI * benchC6 +
          (benchC1 τdI) ^ 2 * benchC3 τdI * benchC4 τdI * benchC6 -
          (benchC1 τdI) ^ 2 * (benchC4 τdI) ^ 2 * benchC5 τdI -
          benchC1 τdI * (benchC2 τdI) ^ 2 * (benchC5 τdI) ^ 2 -
          benchC1 τdI * benchC2 τdI * (benchC3 τdI) ^ 2 * benchC6 +
          benchC1 τdI * benchC2 τdI * benchC3 τdI * benchC4 τdI * benchC5 τdI :=
      fun τdI => hurwitzMinor5_formula _ _ _ _ _ _ _
    have hcont : ContinuousOn D5 (Icc 3 (7 / 2)) := by
      have hfun : D5 = fun τdI =>
        -(benchC0 τdI) ^ 2 * (benchC5 τdI) ^ 3 -
          3 * benchC0 τdI * benchC1 τdI * benchC3 τdI * benchC5 τdI * benchC6 +
          2 * benchC0 τdI * benchC1 τdI * benchC4 τdI * (benchC5 τdI) ^ 2 +
          benchC0 τdI * benchC2 τdI * benchC3 τdI * (benchC5 τdI) ^ 2 +
          benchC0 τdI * (benchC3 τdI) ^ 3 * benchC6 -
          benchC0 τdI * (benchC3 τdI) ^ 2 * benchC4 τdI * benchC5 τdI -
          (benchC1 τdI) ^ 3 * benchC6 ^ 2 +
          2 * (benchC1 τdI) ^ 2 * benchC2 τdI * benchC5 τdI * benchC6 +
          (benchC1 τdI) ^ 2 * benchC3 τdI * benchC4 τdI * benchC6 -
          (benchC1 τdI) ^ 2 * (benchC4 τdI) ^ 2 * benchC5 τdI -
          benchC1 τdI * (benchC2 τdI) ^ 2 * (benchC5 τdI) ^ 2 -
          benchC1 τdI * benchC2 τdI * (benchC3 τdI) ^ 2 * benchC6 +
          benchC1 τdI * benchC2 τdI * benchC3 τdI * benchC4 τdI * benchC5 τdI :=
        funext hD5_eq
      rw [hfun]
      unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6
      fun_prop
    have hpos3 : 0 < D5 3 := by
      rw [hD5_eq]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    have hneg35 : D5 (7 / 2) < 0 := by
      rw [hD5_eq]; unfold benchC0 benchC1 benchC2 benchC3 benchC4 benchC5 benchC6; norm_num
    have h0mem : (0 : ℝ) ∈ Icc (D5 (7 / 2)) (D5 3) := ⟨le_of_lt hneg35, le_of_lt hpos3⟩
    obtain ⟨τc, hmem, hzero⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 7 / 2) hcont h0mem
    have hlt1 : 3 < τc := by
      rcases eq_or_lt_of_le hmem.1 with h | h
      · exfalso; rw [← h] at hzero; linarith
      · exact h
    have hlt2 : τc < 7 / 2 := by
      rcases eq_or_lt_of_le hmem.2 with h | h
      · exfalso; rw [h] at hzero; linarith
      · exact h
    exact ⟨τc, hlt1, hlt2, hzero⟩
  · -- Exact 6D Hopf frequency ωc ∈ (153/250, 307/500), threshold τc ∈ (3, 16/5), and transversality > 0
    let MR : ℝ → ℝ := fun u => -(1 / 2) * u ^ 3 + (167 / 50) * u ^ 2 + (5979 / 5000) * u
    let MI : ℝ → ℝ := fun w => w * ((93 / 40) * w ^ 4 - (3253 / 4000) * w ^ 2 - (623 / 5000))
    let NR : ℝ → ℝ := fun u => (93 / 40) * u ^ 2 - (39973 / 4000) * u + (3193 / 5000)
    let NI : ℝ → ℝ := fun w => w * ((1 / 2) * w ^ 4 - (347 / 50) * w ^ 2 + (14271 / 5000))
    let Ered : ℝ → ℝ := fun w =>
      -(1 / 4) * w ^ 10 - (17 / 64) * w ^ 8 + (17861 / 16000) * w ^ 6 -
        (129406153 / 16000000) * w ^ 4 + (134361743 / 50000000) * w ^ 2 + (1989239 / 25000000)
    have hE_rel : ∀ w : ℝ, MR (w ^ 2) * NI w - MI w * NR (w ^ 2) = w * Ered w := by
      intro w; dsimp only [MR, MI, NR, NI, Ered]; ring
    have hM_re_im : ∀ w : ℝ,
        (charPoly6D_M 20 10 2 (1 / 2) (9 / 25) (18 / 5) (Complex.I * (w : ℂ))).re = MR (w ^ 2) ∧
        (charPoly6D_M 20 10 2 (1 / 2) (9 / 25) (18 / 5) (Complex.I * (w : ℂ))).im = MI w := by
      intro w
      unfold charPoly6D_M
      dsimp only [MR, MI]
      constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
    have hN_re_im : ∀ w : ℝ,
        (charPoly6D_N 20 10 2 (1 / 2) (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25))
          (18 / 5) (5 / 2) (Complex.I * (w : ℂ))).re = NR (w ^ 2) ∧
        (charPoly6D_N 20 10 2 (1 / 2) (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25))
          (18 / 5) (5 / 2) (Complex.I * (w : ℂ))).im = NI w := by
      intro w
      unfold charPoly6D_N
      dsimp only [NR, NI]
      constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
    have hE_lo : 0 < Ered (153 / 250) := by dsimp only [Ered]; norm_num
    have hE_hi : Ered (307 / 500) < 0 := by dsimp only [Ered]; norm_num
    have hE_cont : ContinuousOn Ered (Icc (153 / 250) (307 / 500)) := by
      dsimp only [Ered]; fun_prop
    obtain ⟨ωc, hω_mem, hE_zero⟩ := intermediate_value_Icc' (by norm_num : (153 / 250 : ℝ) ≤ 307 / 500)
      hE_cont ⟨le_of_lt hE_hi, le_of_lt hE_lo⟩
    have hω_lo : 153 / 250 < ωc := by
      rcases eq_or_lt_of_le hω_mem.1 with h | h
      · exfalso; rw [← h] at hE_zero; linarith
      · exact h
    have hω_hi : ωc < 307 / 500 := by
      rcases eq_or_lt_of_le hω_mem.2 with h | h
      · exfalso; rw [h] at hE_zero; linarith
      · exact h
    set u : ℝ := ωc ^ 2
    have hu_lo : (153 / 250 : ℝ) ^ 2 < u := by nlinarith
    have hu_hi : u < (307 / 500 : ℝ) ^ 2 := by nlinarith
    have hu_pos : 0 < u := by nlinarith
    have hu2_lo : ((153 / 250 : ℝ) ^ 2) ^ 2 < u ^ 2 := by nlinarith
    have hu2_hi : u ^ 2 < ((307 / 500 : ℝ) ^ 2) ^ 2 := by nlinarith
    have hu3_lo : ((153 / 250 : ℝ) ^ 2) ^ 3 < u ^ 3 := by nlinarith
    have hu3_hi : u ^ 3 < ((307 / 500 : ℝ) ^ 2) ^ 3 := by nlinarith
    have hu4_lo : ((153 / 250 : ℝ) ^ 2) ^ 4 < u ^ 4 := by nlinarith
    have hu4_hi : u ^ 4 < ((307 / 500 : ℝ) ^ 2) ^ 4 := by nlinarith
    have hu5_lo : ((153 / 250 : ℝ) ^ 2) ^ 5 < u ^ 5 := by nlinarith
    have hu5_hi : u ^ 5 < ((307 / 500 : ℝ) ^ 2) ^ 5 := by nlinarith
    have hMR_pos : 0 < MR u := by dsimp only [MR]; linarith
    have hNR_3 : NR u + 3 * MR u < 0 := by dsimp only [NR, MR]; linarith
    have hNR_32 : 0 < NR u + (16 / 5) * MR u := by dsimp only [NR, MR]; linarith
    let τc : ℝ := -NR u / MR u
    have hτ_lo : 3 < τc := by
      dsimp only [τc]
      rw [lt_div_iff₀ hMR_pos]
      linarith
    have hτ_hi : τc < 16 / 5 := by
      dsimp only [τc]
      rw [div_lt_iff₀ hMR_pos]
      linarith
    have hP_zero : charPoly6DScaledComplex 20 10 2 τc (1 / 2) (9 / 25) (18 / 25)
        (-(81 / 100)) (-(36 / 25)) (18 / 5) (5 / 2) (Complex.I * (ωc : ℂ)) = 0 := by
      have haff : charPoly6DScaledComplex 20 10 2 τc (1 / 2) (9 / 25) (18 / 25)
          (-(81 / 100)) (-(36 / 25)) (18 / 5) (5 / 2) (Complex.I * (ωc : ℂ)) =
          (τc : ℂ) * charPoly6D_M 20 10 2 (1 / 2) (9 / 25) (18 / 5) (Complex.I * (ωc : ℂ)) +
          charPoly6D_N 20 10 2 (1 / 2) (9 / 25) (18 / 25) (-(81 / 100)) (-(36 / 25))
            (18 / 5) (5 / 2) (Complex.I * (ωc : ℂ)) := by
        unfold charPoly6DScaledComplex charPoly6D_M charPoly6D_N; ring
      rw [haff]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.zero_re]
        rw [(hM_re_im ωc).1, (hN_re_im ωc).1]
        dsimp only [τc, u]
        have hMR0 : MR (ωc ^ 2) ≠ 0 := ne_of_gt hMR_pos
        field_simp [hMR0]
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.zero_im]
        rw [(hM_re_im ωc).2, (hN_re_im ωc).2]
        have hrel := hE_rel ωc
        rw [hE_zero, mul_zero] at hrel
        dsimp only [τc, u]
        have hMR0 : MR (ωc ^ 2) ≠ 0 := ne_of_gt hMR_pos
        field_simp [hMR0]
        linarith
    -- Compute transversality numerator T_num = -(M.re * dP.re + M.im * dP.im) > 0:
    set Mv := charPoly6D_M 20 10 2 (1 / 2) (9 / 25) (18 / 5) (Complex.I * (ωc : ℂ))
    set dPv := charPoly6D_dLam 20 10 2 τc (1 / 2) (9 / 25) (-(36 / 25)) (18 / 5) (5 / 2)
      (Complex.I * (ωc : ℂ))
    have hT_eq : -(Mv.re * dPv.re + Mv.im * dPv.im) =
        τc * (-(93 / 80) * u ^ 5 - (10473 / 1600) * u ^ 4 - (537273 / 50000) * u ^ 3 -
          (5520153 / 20000000) * u ^ 2 - (3724917 / 25000000) * u) +
        (5 / 4) * u ^ 5 + (229 / 80) * u ^ 4 + (223113 / 16000) * u ^ 3 +
          (243670153 / 8000000) * u ^ 2 - (46136723 / 50000000) * u := by
      dsimp only [Mv, dPv, u]
      unfold charPoly6D_M charPoly6D_dLam
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      norm_num
      ring
    have hT_pos : 0 < -(Mv.re * dPv.re + Mv.im * dPv.im) := by
      rw [hT_eq]
      have hcoef_neg :
          -(93 / 80) * u ^ 5 - (10473 / 1600) * u ^ 4 - (537273 / 50000) * u ^ 3 -
            (5520153 / 20000000) * u ^ 2 - (3724917 / 25000000) * u < 0 := by
        nlinarith
      have hstep : (16 / 5) * (-(93 / 80) * u ^ 5 - (10473 / 1600) * u ^ 4 -
          (537273 / 50000) * u ^ 3 - (5520153 / 20000000) * u ^ 2 - (3724917 / 25000000) * u) <
          τc * (-(93 / 80) * u ^ 5 - (10473 / 1600) * u ^ 4 -
          (537273 / 50000) * u ^ 3 - (5520153 / 20000000) * u ^ 2 - (3724917 / 25000000) * u) :=
        mul_lt_mul_of_neg_right hτ_hi hcoef_neg
      linarith
    have hdP_ne : dPv ≠ 0 := by
      intro hz
      rw [hz, Complex.zero_re, Complex.zero_im] at hT_pos
      norm_num at hT_pos
    have htransv : 0 < (-Mv / dPv).re := by
      rw [Complex.div_re, Complex.neg_re, Complex.neg_im]
      have hns : 0 < Complex.normSq dPv := Complex.normSq_pos.mpr hdP_ne
      have hcomb : -Mv.re * dPv.re / Complex.normSq dPv + -Mv.im * dPv.im / Complex.normSq dPv =
          (-(Mv.re * dPv.re + Mv.im * dPv.im)) / Complex.normSq dPv := by ring
      rw [hcomb]
      exact div_pos hT_pos hns
    exact ⟨ωc, τc, hω_lo, hω_hi, hτ_lo, hτ_hi, hP_zero, hdP_ne, htransv⟩

/-! ### Theorem 6: Crackling-noise scaling (Eq. (16)) & supercritical Hopf normal form (Eq. (19)) -/

/-- Exact derivation of the crackling-noise scaling relation Eq. (16) and global bifurcation
    analysis of the supercritical Hopf amplitude normal form Eq. (19):
    1. Power-law change-of-variables conservation `P_S(c t^γ) (c γ t^{γ-1}) = P_T(t)` for all `t > 0`
       holds iff `(α - 1)/(τ - 1) = γ` (Eq. (16)) and `C_T = C_S γ c^{1 - τ}`.
    2. Directed Percolation exponents `(τ, α, 1/(σ ν z)) = (3/2, 2, 2)` satisfy Eq. (16).
    3. An affine family `α(τ) = m τ + b` obeys Eq. (16) with constant slope `γ = m` across all
       `τ > 1` iff `b = 1 - m` (passing through `(1, 1)`), quantifying the empirical offsets of
       Liang et al.'s model (`+0.056`) and in vitro slice (`-0.01`) fits vs. Fontenele et al. (`0`).
    4. Exact supercritical pitchfork/Hopf amplitude bifurcation of `dX/dt = a X - X^3` on `X ≥ 0`:
       unique globally attracting fixed point `X = 0` for `a ≤ 0` (`dV/dt < 0` on `X > 0`), and
       unstable `X = 0` (`f'(0) = a > 0`) with unique globally attracting limit-cycle amplitude
       `X* = √a` (`f'(√a) = -2a < 0`) for `a > 0`. -/
theorem solution_avalanche_scaling_and_hopf_normal_form :
    (∀ CS CT c γ τ α : ℝ, 0 < CS → 0 < CT → 0 < c → 0 < γ → 1 < τ → 1 < α →
      ((∀ t : ℝ, 0 < t → CS * (c * t ^ γ) ^ (-τ) * (c * γ * t ^ (γ - 1)) = CT * t ^ (-α)) ↔
        (cracklingScalingRel τ α γ ∧ CT = CS * γ * c ^ (1 - τ)))) ∧
    cracklingScalingRel (3 / 2) 2 2 ∧
    (∀ m b : ℝ, (∀ τ : ℝ, 1 < τ → cracklingScalingRel τ (m * τ + b) m) ↔ b = 1 - m) ∧
    ((-(7 / 25) : ℝ) = 1 - 32 / 25 ∧
      (-(77 / 500) : ℝ) - (1 - 121 / 100) = 7 / 125 ∧
      (-(37 / 100) : ℝ) - (1 - 34 / 25) = -(1 / 100)) ∧
    (∀ a : ℝ, a ≤ 0 →
      (∀ X : ℝ, 0 ≤ X → (hopfNormalFormRHS a X = 0 ↔ X = 0)) ∧
      (∀ X : ℝ, 0 < X → X * hopfNormalFormRHS a X < 0)) ∧
    (∀ a : ℝ, 0 < a →
      hopfNormalFormRHS a 0 = 0 ∧
      HasDerivAt (hopfNormalFormRHS a) a 0 ∧
      hopfNormalFormRHS a (Real.sqrt a) = 0 ∧
      HasDerivAt (hopfNormalFormRHS a) (-2 * a) (Real.sqrt a) ∧
      (∀ X : ℝ, 0 < X → (hopfNormalFormRHS a X = 0 ↔ X = Real.sqrt a)) ∧
      (∀ X : ℝ, 0 < X → X < Real.sqrt a → 0 < hopfNormalFormRHS a X) ∧
      (∀ X : ℝ, Real.sqrt a < X → hopfNormalFormRHS a X < 0)) := by
  refine ⟨?_, by unfold cracklingScalingRel; norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro CS CT c γ τ α hCS hCT hc hγ hτ hα
    have hsimp : ∀ t : ℝ, 0 < t →
        CS * (c * t ^ γ) ^ (-τ) * (c * γ * t ^ (γ - 1)) =
          (CS * γ * c ^ (1 - τ)) * t ^ (γ * (1 - τ) - 1) := by
      intro t ht
      have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht γ
      rw [Real.mul_rpow (le_of_lt hc) (le_of_lt htγ), ← Real.rpow_mul (le_of_lt ht)]
      have hc1 : c ^ (-τ) * c = c ^ (1 - τ) := by
        conv_lhs => rhs; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc]
        congr 1; ring
      have ht1 : t ^ (γ * -τ) * t ^ (γ - 1) = t ^ (γ * (1 - τ) - 1) := by
        rw [← Real.rpow_add ht]
        congr 1; ring
      calc
        CS * (c ^ (-τ) * t ^ (γ * -τ)) * (c * γ * t ^ (γ - 1))
            = (CS * γ * (c ^ (-τ) * c)) * (t ^ (γ * -τ) * t ^ (γ - 1)) := by ring
        _ = (CS * γ * c ^ (1 - τ)) * t ^ (γ * (1 - τ) - 1) := by rw [hc1, ht1]
    constructor
    · intro hall
      have h1 := hall 1 zero_lt_one
      rw [hsimp 1 zero_lt_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at h1
      have h2 := hall 2 (by norm_num)
      rw [hsimp 2 (by norm_num), h1] at h2
      have hpow : (2 : ℝ) ^ (γ * (1 - τ) - 1) = (2 : ℝ) ^ (-α) :=
        mul_left_cancel₀ (ne_of_gt hCT) h2
      have hexp : γ * (1 - τ) - 1 = -α := by
        have hlog := congrArg Real.log hpow
        rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        exact mul_right_cancel₀ hlog2 hlog
      refine ⟨?_, h1.symm⟩
      unfold cracklingScalingRel
      have hτ1 : τ - 1 ≠ 0 := ne_of_gt (by linarith)
      field_simp [hτ1]
      linarith
    · rintro ⟨hrel, hCTeq⟩ t ht
      rw [hsimp t ht, ← hCTeq]
      congr 2
      unfold cracklingScalingRel at hrel
      have hτ1 : τ - 1 ≠ 0 := ne_of_gt (by linarith)
      have hmul : α - 1 = γ * (τ - 1) := by
        field_simp [hτ1] at hrel; linarith
      linarith
  · intro m b
    constructor
    · intro hall
      have h2 := hall 2 (by norm_num)
      unfold cracklingScalingRel at h2
      linarith
    · intro hb τ hτ
      unfold cracklingScalingRel
      have hτ1 : τ - 1 ≠ 0 := ne_of_gt (by linarith)
      rw [hb]
      field_simp [hτ1]
      ring
  · intro a ha
    refine ⟨?_, ?_⟩
    · intro X hX
      unfold hopfNormalFormRHS
      constructor
      · intro h0
        by_contra hne
        have hpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hne)
        have haX : a * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hpos)
        have hX3 : 0 < X ^ 3 := pow_pos hpos 3
        linarith
      · intro h0; subst h0; ring
    · intro X hX
      unfold hopfNormalFormRHS
      have haX : a * X ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg X)
      have hX4 : 0 < X ^ 4 := pow_pos hX 4
      have heq : X * (a * X - X ^ 3) = a * X ^ 2 - X ^ 4 := by ring
      linarith
  · intro a ha
    have hderiv : ∀ X : ℝ, HasDerivAt (hopfNormalFormRHS a) (a - 3 * X ^ 2) X := by
      intro X
      unfold hopfNormalFormRHS
      have h1 : HasDerivAt (fun x : ℝ => a * x) a X := by
        simpa using (hasDerivAt_id X).const_mul a
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * X ^ 2) X := by
        simpa using hasDerivAt_pow 3 X
      exact h1.sub h2
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    refine ⟨by unfold hopfNormalFormRHS; ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hderiv 0
    · unfold hopfNormalFormRHS
      calc
        a * Real.sqrt a - Real.sqrt a ^ 3 = (a - Real.sqrt a ^ 2) * Real.sqrt a := by ring
        _ = 0 := by rw [hsq]; ring
    · have hd := hderiv (Real.sqrt a)
      rw [hsq] at hd
      refine hd.congr_deriv (by ring)
    · intro X hX
      unfold hopfNormalFormRHS
      have hfac : a * X - X ^ 3 = X * (Real.sqrt a - X) * (Real.sqrt a + X) := by
        nlinarith [hsq]
      rw [hfac]
      constructor
      · intro h0
        have hsum : 0 < Real.sqrt a + X := by linarith
        have hmul : X * (Real.sqrt a - X) = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hsum)
        have hsub : Real.sqrt a - X = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hX)
        linarith
      · intro hXeq; rw [hXeq]; ring
    · intro X hX hlt
      unfold hopfNormalFormRHS
      have hfac : a * X - X ^ 3 = X * (Real.sqrt a - X) * (Real.sqrt a + X) := by nlinarith [hsq]
      rw [hfac]
      exact mul_pos (mul_pos hX (sub_pos.mpr hlt)) (by linarith)
    · intro X hgt
      unfold hopfNormalFormRHS
      have hfac : a * X - X ^ 3 = X * (Real.sqrt a - X) * (Real.sqrt a + X) := by nlinarith [hsq]
      rw [hfac]
      have hX : 0 < X := lt_trans hsq_pos hgt
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hX (sub_neg.mpr hgt)) (by linarith)

/-! ### Theorem 7: Inverse-gamma FPT normalization, Eq. (20) Erratum 5 & Itô/Stratonovich audit -/

/-- Exact universal inverse-gamma normalization: `∫_0^∞ t^{-k-1} exp(-θ/t) dt = θ^{-k} Γ(k)`
    for every `k > 0` and `θ > 0`, proved via substitution `u = θ / t` on `(0, ∞)`. -/
private lemma integral_invGamma_kernel {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    (∫ t in Ioi (0 : ℝ), t ^ (-k - 1) * Real.exp (-θ / t)) = θ ^ (-k) * Real.Gamma k := by
  let φ : ℝ → ℝ := fun t => θ / t
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact div_pos hθ ht
    · intro hu
      refine ⟨θ / u, div_pos hθ hu, ?_⟩
      field_simp [ne_of_gt hθ, ne_of_gt hu]
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro t1 ht1 t2 ht2 heq
    dsimp only [φ] at heq
    have h1 : t1 ≠ 0 := ne_of_gt ht1
    have h2 : t2 ≠ 0 := ne_of_gt ht2
    have hθ0 : θ ≠ 0 := ne_of_gt hθ
    field_simp [h1, h2, hθ0] at heq
    exact heq.symm
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-θ / t ^ 2) (Ioi (0 : ℝ)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hd : HasDerivAt φ (-θ / t ^ 2) t := by
      have hi := (hasDerivAt_inv ht0).const_mul θ
      refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        dsimp only [φ]; rw [div_eq_mul_inv])).congr_deriv ?_
      ring
    exact hd.hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj (fun u : ℝ => Real.exp (-u) * u ^ (k - 1))
  rw [hφ_img, ← Real.Gamma_eq_integral hk] at hsub
  have heq_int : ∫ t in Ioi (0 : ℝ), |-θ / t ^ 2| • (Real.exp (-(φ t)) * (φ t) ^ (k - 1)) =
      ∫ t in Ioi (0 : ℝ), θ ^ k * (t ^ (-k - 1) * Real.exp (-θ / t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := ht
    have habs : |-θ / t ^ 2| = θ / t ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hθ, abs_of_pos (sq_pos_of_pos htpos)]
    simp only [smul_eq_mul, habs, φ]
    have hdiv : (θ / t) ^ (k - 1) = θ ^ (k - 1) * t ^ (1 - k) := by
      rw [Real.div_rpow (le_of_lt hθ) (le_of_lt htpos), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt htpos)]
      congr 2; ring
    have hθk : θ * θ ^ (k - 1) = θ ^ k := by
      conv_lhs => lhs; rw [← Real.rpow_one θ]
      rw [← Real.rpow_add hθ]; congr 1; ring
    have htk : (t ^ 2)⁻¹ * t ^ (1 - k) = t ^ (-k - 1) := by
      have hsq : (t ^ 2)⁻¹ = t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt htpos)]
        norm_cast
      rw [hsq, ← Real.rpow_add htpos]; congr 1; ring
    rw [hdiv, ← neg_div]
    calc
      θ / t ^ 2 * (Real.exp (-θ / t) * (θ ^ (k - 1) * t ^ (1 - k)))
          = (θ * θ ^ (k - 1)) * (((t ^ 2)⁻¹ * t ^ (1 - k)) * Real.exp (-θ / t)) := by
            rw [div_eq_mul_inv]; ring
      _ = θ ^ k * (t ^ (-k - 1) * Real.exp (-θ / t)) := by rw [hθk, htk]
  rw [heq_int, MeasureTheory.integral_const_mul] at hsub
  have hθk_pos : 0 < θ ^ k := Real.rpow_pos_of_pos hθ k
  have hθk_ne : θ ^ k ≠ 0 := ne_of_gt hθk_pos
  have hmul : θ ^ (-k) * Real.Gamma k =
      θ ^ (-k) * (θ ^ k * ∫ t in Ioi (0 : ℝ), t ^ (-k - 1) * Real.exp (-θ / t)) := by
    rw [← hsub]
  rw [← mul_assoc, ← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul.symm

/-- Exact normalization of inverse-gamma FPT densities and complete audit of Erratum 5 (Eq. (20)):
    1. Universal exact normalization: `∫_0^∞ invGammaPDF k θ t dt = 1` for all `k > 0, θ > 0`.
    2. For every `ε > 0` and `h < 1/4`, repaired Eq. (20) with `Γ(1/2 - 2h)` integrates to `1`,
       while published Eq. (20) with `Γ(1/2 - h)` integrates to `Γ(1/2 - 2h) / Γ(1/2 - h)`.
    3. Concrete normalization counterexample at `h = -1/2`: published Eq. (20) integrates to
       `√π / 2 < 1` (`≠ 1`), whereas at `h = 0` it accidentally integrates to `1`.
    4. Catastrophic divergence at `h = 1/4`: published denominator `Γ(1/2 - 1/4) = Γ(1/4) > 0` is
       strictly positive and finite, YET `fptPublished ε (1/4)` is NOT integrable on `(0, ∞)`!
    5. Exact Itô vs. Stratonovich Bessel-process audit: `α_Ito = 2 - 2h` (recovering DP `α = 2` at
       `h = 0`), `α_Strat = 3/2 - 2h`, universal shift `α_Ito - α_Strat = 1/2`, and initial-condition
       mismatch `2 ε ≠ 2 ε^2` for all `ε ∈ (0, 1)`. -/
theorem solution_fpt_density_eq20_erratum_and_ito_stratonovich :
    (∀ k θ : ℝ, 0 < k → 0 < θ → (∫ t in Ioi (0 : ℝ), invGammaPDF k θ t) = 1) ∧
    (∀ ε h : ℝ, 0 < ε → h < (1 : ℝ) / 4 →
      (∫ t in Ioi (0 : ℝ), fptRepaired ε h t) = 1 ∧
      (∫ t in Ioi (0 : ℝ), fptPublished ε h t) =
        Real.Gamma ((1 : ℝ) / 2 - 2 * h) / Real.Gamma ((1 : ℝ) / 2 - h)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∫ t in Ioi (0 : ℝ), fptPublished ε (-(1 / 2)) t) = Real.sqrt Real.pi / 2 ∧
      (∫ t in Ioi (0 : ℝ), fptPublished ε (-(1 / 2)) t) < 1 ∧
      (∫ t in Ioi (0 : ℝ), fptPublished ε 0 t) = 1) ∧
    (∀ ε : ℝ, 0 < ε →
      0 < Real.Gamma ((1 : ℝ) / 2 - (1 : ℝ) / 4) ∧
      ¬ IntegrableOn (fptPublished ε ((1 : ℝ) / 4)) (Ioi (0 : ℝ))) ∧
    (∀ h : ℝ,
      fptShapeFromBessel (besselDimIto h) = 1 - 2 * h ∧
      fptExponentFromBessel (besselDimIto h) = 2 - 2 * h ∧
      fptShapeFromBessel (besselDimStrat h) = (1 : ℝ) / 2 - 2 * h ∧
      fptExponentFromBessel (besselDimStrat h) = (3 : ℝ) / 2 - 2 * h ∧
      fptExponentFromBessel (besselDimIto h) - fptExponentFromBessel (besselDimStrat h) =
        (1 : ℝ) / 2) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → 2 * ε ≠ 2 * ε ^ 2) := by
  have hIG : ∀ k θ : ℝ, 0 < k → 0 < θ → (∫ t in Ioi (0 : ℝ), invGammaPDF k θ t) = 1 := by
    intro k θ hk hθ
    have hpull : (fun t : ℝ => invGammaPDF k θ t) =
        fun t => (θ ^ k / Real.Gamma k) * (t ^ (-k - 1) * Real.exp (-θ / t)) := by
      ext t; unfold invGammaPDF; ring
    rw [hpull, MeasureTheory.integral_const_mul, integral_invGamma_kernel hk hθ]
    have hG : Real.Gamma k ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hk)
    have hpow : θ ^ k * θ ^ (-k) = 1 := by
      rw [← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero]
    calc
      θ ^ k / Real.Gamma k * (θ ^ (-k) * Real.Gamma k)
          = (θ ^ k * θ ^ (-k)) * (Real.Gamma k / Real.Gamma k) := by ring
      _ = 1 := by rw [hpow, div_self hG, mul_one]
  have hfpt_rep_pub : ∀ ε h : ℝ, 0 < ε → h < (1 : ℝ) / 4 →
      (∫ t in Ioi (0 : ℝ), fptRepaired ε h t) = 1 ∧
      (∫ t in Ioi (0 : ℝ), fptPublished ε h t) =
        Real.Gamma ((1 : ℝ) / 2 - 2 * h) / Real.Gamma ((1 : ℝ) / 2 - h) := by
    intro ε h hε hh
    have hk : 0 < (1 : ℝ) / 2 - 2 * h := by linarith
    have hθ : 0 < 2 * ε ^ 2 := by positivity
    have hpow_eq : (2 * ε ^ 2) ^ ((1 : ℝ) / 2 - 2 * h) = (Real.sqrt 2 * ε) ^ (1 - 4 * h) := by
      have hsq : 2 * ε ^ 2 = (Real.sqrt 2 * ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hpos : 0 ≤ Real.sqrt 2 * ε := by positivity
      rw [hsq, ← Real.rpow_natCast (Real.sqrt 2 * ε) 2, ← Real.rpow_mul hpos]
      congr 1; norm_num; ring
    have hexp_eq : -((1 : ℝ) / 2 - 2 * h) - 1 = (4 * h - 3) / 2 := by ring
    have hrep_eq : (fun t : ℝ => fptRepaired ε h t) =
        invGammaPDF ((1 : ℝ) / 2 - 2 * h) (2 * ε ^ 2) := by
      ext t
      unfold fptRepaired invGammaPDF
      rw [hpow_eq, hexp_eq]
      congr 2; ring
    have hrep_int : (∫ t in Ioi (0 : ℝ), fptRepaired ε h t) = 1 := by
      rw [hrep_eq]; exact hIG _ _ hk hθ
    refine ⟨hrep_int, ?_⟩
    have hpub_eq : (fun t : ℝ => fptPublished ε h t) =
        fun t => (Real.Gamma ((1 : ℝ) / 2 - 2 * h) / Real.Gamma ((1 : ℝ) / 2 - h)) *
          fptRepaired ε h t := by
      ext t
      unfold fptPublished fptRepaired
      have hGne : Real.Gamma ((1 : ℝ) / 2 - 2 * h) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hk)
      calc
        (Real.sqrt 2 * ε) ^ (1 - 4 * h) / Real.Gamma ((1 : ℝ) / 2 - h) *
            t ^ ((4 * h - 3) / 2) * Real.exp (-2 * ε ^ 2 / t)
            = ((Real.Gamma ((1 : ℝ) / 2 - 2 * h) / Real.Gamma ((1 : ℝ) / 2 - h)) *
                ((Real.sqrt 2 * ε) ^ (1 - 4 * h) / Real.Gamma ((1 : ℝ) / 2 - 2 * h))) *
              t ^ ((4 * h - 3) / 2) * Real.exp (-2 * ε ^ 2 / t) := by
                congr 2
                rw [div_mul_div_comm, mul_comm (Real.Gamma ((1 : ℝ) / 2 - h)),
                  mul_div_mul_left _ _ hGne]
        _ = Real.Gamma ((1 : ℝ) / 2 - 2 * h) / Real.Gamma ((1 : ℝ) / 2 - h) *
              ((Real.sqrt 2 * ε) ^ (1 - 4 * h) / Real.Gamma ((1 : ℝ) / 2 - 2 * h) *
                t ^ ((4 * h - 3) / 2) * Real.exp (-2 * ε ^ 2 / t)) := by
                ring
    rw [hpub_eq, MeasureTheory.integral_const_mul, hrep_int, mul_one]
  refine ⟨hIG, hfpt_rep_pub, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hneg := (hfpt_rep_pub ε (-(1 / 2)) hε (by norm_num)).2
    have h32 : Real.Gamma ((1 : ℝ) / 2 - 2 * (-(1 / 2))) = Real.sqrt Real.pi / 2 := by
      have harg : (1 : ℝ) / 2 - 2 * (-(1 / 2)) = (1 : ℝ) / 2 + 1 := by norm_num
      rw [harg, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have h1 : Real.Gamma ((1 : ℝ) / 2 - (-(1 / 2))) = 1 := by
      have harg : (1 : ℝ) / 2 - (-(1 / 2)) = 1 := by norm_num
      rw [harg, Real.Gamma_one]
    rw [h32, h1, div_one] at hneg
    have hlt1 : Real.sqrt Real.pi / 2 < 1 := by
      have hsq : Real.sqrt Real.pi < 2 := by
        have h2 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h2]
        exact Real.sqrt_lt_sqrt (le_of_lt Real.pi_pos) Real.pi_lt_four
      linarith
    have hzero := (hfpt_rep_pub ε 0 hε (by norm_num)).2
    have hGhalf : Real.Gamma ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
    simp only [mul_zero, sub_zero, div_self hGhalf] at hzero
    exact ⟨hneg, by linarith, hzero⟩
  · intro ε hε
    have hGpos : 0 < Real.Gamma ((1 : ℝ) / 2 - (1 : ℝ) / 4) :=
      Real.Gamma_pos_of_pos (by norm_num)
    refine ⟨hGpos, ?_⟩
    intro hint
    -- Restrict integrability from (0, ∞) to (2 ε^2, ∞), where fptPublished ≥ c * t^{-1}!
    have hθ : 0 < 2 * ε ^ 2 := by positivity
    have hint_sub : IntegrableOn (fptPublished ε ((1 : ℝ) / 4)) (Ioi (2 * ε ^ 2)) :=
      hint.mono_set (Ioi_subset_Ioi (le_of_lt hθ))
    let c : ℝ := (Real.Gamma ((1 : ℝ) / 2 - (1 : ℝ) / 4))⁻¹ * Real.exp (-1)
    have hc_pos : 0 < c := mul_pos (inv_pos.mpr hGpos) (Real.exp_pos (-1))
    have hdom : IntegrableOn (fun t : ℝ => c * t ^ (-(1 : ℝ))) (Ioi (2 * ε ^ 2)) := by
      refine Integrable.mono' hint_sub ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := lt_trans hθ ht
        have hle1 : -1 ≤ -2 * ε ^ 2 / t := by
          have h1 : 2 * ε ^ 2 / t ≤ 1 := (div_le_one htpos).mpr (le_of_lt ht)
          have h2 : -2 * ε ^ 2 / t = -(2 * ε ^ 2 / t) := by ring
          linarith
        have hexp : Real.exp (-1) ≤ Real.exp (-2 * ε ^ 2 / t) := Real.exp_le_exp.mpr hle1
        have hnonneg : 0 ≤ c * t ^ (-(1 : ℝ)) := by
          exact mul_nonneg (le_of_lt hc_pos) (Real.rpow_nonneg (le_of_lt htpos) _)
        rw [Real.norm_of_nonneg hnonneg]
        unfold fptPublished
        have hpow0 : (Real.sqrt 2 * ε) ^ (1 - 4 * ((1 : ℝ) / 4)) = 1 := by
          have : 1 - 4 * ((1 : ℝ) / 4) = 0 := by norm_num
          rw [this, Real.rpow_zero]
        have hpow_m1 : (4 * ((1 : ℝ) / 4) - 3) / 2 = -(1 : ℝ) := by norm_num
        rw [hpow0, hpow_m1, one_div]
        dsimp only [c]
        have hmul_le : (Real.Gamma ((1 : ℝ) / 2 - (1 : ℝ) / 4))⁻¹ * Real.exp (-1) * t ^ (-(1 : ℝ)) ≤
            (Real.Gamma ((1 : ℝ) / 2 - (1 : ℝ) / 4))⁻¹ * Real.exp (-2 * ε ^ 2 / t) * t ^ (-(1 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hexp (le_of_lt (inv_pos.mpr hGpos))
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt htpos) _)
        linarith
    have hrpow_int : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi (2 * ε ^ 2)) := by
      have h1 := hdom.const_mul c⁻¹
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
    have hbad := (integrableOn_Ioi_rpow_iff hθ).mp hrpow_int
    norm_num at hbad
  · intro h
    unfold fptShapeFromBessel fptExponentFromBessel besselDimIto besselDimStrat
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · intro ε hε hε1 heq
    nlinarith

end

end BioProblems.EIBalancedCriticalHopfMeanField

