import BioProblems.Statements.AdaptiveQIFMeanField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Low-Dimensional Adaptive Networks of Spiking Neurons (QSFA-QIF)

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 7 theorem suites and
verbatim-verified mathematical errata for:

Bastian Pietras, Pau Clusella & Ernest Montbrió (2024/2025),
*Low-dimensional model for adaptive networks of spiking neurons*,
Physical Review E 111, 014422 (`DOI:10.1103/PhysRevE.111.014422`, `arXiv:2410.03657`).
-/

namespace BioProblems.AdaptiveQIFMeanField

noncomputable section

open Filter Topology

/-! ### Private Helpers: Basic Positivity, Algebraic Identities & Cubic Routh–Hurwitz -/

private lemma one_add_beta_pos {beta : ℝ} (hb : 0 ≤ beta) : 0 < 1 + beta := by linarith

private lemma tauEff_pos {P : QSFAFREParams} (hP : ParamsPos P) : 0 < tauEff P := by
  unfold tauEff
  exact div_pos hP.2.1 (one_add_beta_pos hP.2.2.1)

private lemma muRatio_pos {P : QSFAFREParams} (hP : ParamsPos P) : 0 < muRatio P := by
  unfold muRatio
  exact div_pos hP.1 hP.2.1

private lemma dEff_pos {P : QSFAFREParams} (hP : ParamsPos P) : 0 < dEff P := by
  unfold dEff
  exact div_pos hP.2.2.2 (one_add_beta_pos hP.2.2.1)

private lemma pEff_pos {P : QSFAFREParams} (hP : ParamsPos P) : 0 < pEff P := by
  unfold pEff
  exact mul_pos (muRatio_pos hP) (one_add_beta_pos hP.2.2.1)

private lemma adapt_to_pos {P : QSFAFREParams} (hP : ParamsAdaptPos P) : ParamsPos P :=
  ⟨hP.1, hP.2.1, le_of_lt hP.2.2.1, hP.2.2.2⟩

private lemma momentRootA_pos {Ibar Delta : ℝ} (hD : 0 < Delta) : 0 < momentRootA Ibar Delta := by
  unfold momentRootA
  have hsq : |Ibar| < Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
  have hnum : 0 < Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
    have := neg_abs_le Ibar
    linarith
  exact Real.sqrt_pos.mpr (by positivity)

private lemma momentRootB_pos {Ibar Delta : ℝ} (hD : 0 < Delta) : 0 < momentRootB Ibar Delta := by
  unfold momentRootB
  have hsq : |Ibar| < Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
  have hnum : 0 < -Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
    have := le_abs_self Ibar
    linarith
  exact Real.sqrt_pos.mpr (by positivity)

private lemma momentRoot_identities {Ibar Delta : ℝ} (hD : 0 < Delta) :
    let a := momentRootA Ibar Delta
    let b := momentRootB Ibar Delta
    a ^ 2 - b ^ 2 = Ibar ∧ 2 * a * b = Delta ∧ a ^ 2 + b ^ 2 = Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
  dsimp only
  have hsq : |Ibar| < Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
  have h1 : 0 ≤ (Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2 := by
    have := neg_abs_le Ibar; linarith
  have h2 : 0 ≤ (-Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2 := by
    have := le_abs_self Ibar; linarith
  have ha2 : momentRootA Ibar Delta ^ 2 = (Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2 :=
    Real.sq_sqrt h1
  have hb2 : momentRootB Ibar Delta ^ 2 = (-Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2 :=
    Real.sq_sqrt h2
  have hab_sq : (2 * momentRootA Ibar Delta * momentRootB Ibar Delta) ^ 2 = Delta ^ 2 := by
    have hs : Real.sqrt (Ibar ^ 2 + Delta ^ 2) ^ 2 = Ibar ^ 2 + Delta ^ 2 :=
      Real.sq_sqrt (by positivity)
    calc (2 * momentRootA Ibar Delta * momentRootB Ibar Delta) ^ 2
        = 4 * momentRootA Ibar Delta ^ 2 * momentRootB Ibar Delta ^ 2 := by ring
      _ = 4 * ((Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2) *
          ((-Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2) := by rw [ha2, hb2]
      _ = Real.sqrt (Ibar ^ 2 + Delta ^ 2) ^ 2 - Ibar ^ 2 := by ring
      _ = Delta ^ 2 := by rw [hs]; ring
  have hab_pos : 0 < 2 * momentRootA Ibar Delta * momentRootB Ibar Delta :=
    mul_pos (mul_pos two_pos (momentRootA_pos hD)) (momentRootB_pos hD)
  have hab : 2 * momentRootA Ibar Delta * momentRootB Ibar Delta = Delta := by
    nlinarith [hab_sq]
  exact ⟨by linarith, hab, by linarith⟩

/-- Cubic Routh–Hurwitz sufficiency: if `c₁ > 0`, `c₃ > 0`, and `c₁ c₂ - c₃ > 0`, then
    every complex root of `z³ + c₁ z² + c₂ z + c₃ = 0` satisfies `Re(z) < 0`. -/
private lemma cubic_rh_sufficiency {c1 c2 c3 : ℝ}
    (hc1 : 0 < c1) (hc3 : 0 < c3) (hH2 : 0 < c1 * c2 - c3)
    {z : ℂ} (hz : z ^ 3 + (c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c3 : ℂ) = 0) :
    z.re < 0 := by
  rcases z with ⟨x, y⟩
  change x < 0
  by_contra hge
  push Not at hge
  have hc2 : 0 < c2 := by nlinarith
  have hz2 : (⟨x, y⟩ : ℂ) ^ 2 = ⟨x ^ 2 - y ^ 2, 2 * x * y⟩ := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hz3 : (⟨x, y⟩ : ℂ) ^ 3 = ⟨x ^ 3 - 3 * x * y ^ 2, 3 * x ^ 2 * y - y ^ 3⟩ := by
    rw [show (⟨x, y⟩ : ℂ) ^ 3 = (⟨x, y⟩ : ℂ) ^ 2 * ⟨x, y⟩ by ring, hz2]
    apply Complex.ext <;> (simp; ring)
  rw [hz3, hz2] at hz
  have hre : x ^ 3 - 3 * x * y ^ 2 + c1 * (x ^ 2 - y ^ 2) + c2 * x + c3 = 0 := by
    have h0 := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re] at h0
    linarith [h0]
  have him : y * (3 * x ^ 2 - y ^ 2 + 2 * c1 * x + c2) = 0 := by
    have h0 := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im] at h0
    linarith [h0]
  by_cases hy : y = 0
  · subst hy
    have h1 : 0 ≤ x ^ 3 := by positivity
    have h2 : 0 ≤ c1 * x ^ 2 := by positivity
    have h3 : 0 ≤ c2 * x := by positivity
    linarith
  · have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * c1 * x + c2 := by
      have h0 := (mul_eq_zero.mp him).resolve_left hy
      linarith
    have hsub : -(8 * x ^ 3 + 8 * c1 * x ^ 2 + 2 * (c1 ^ 2 + c2) * x + (c1 * c2 - c3)) = 0 := by
      nlinarith [hre, hy2]
    have hpos : 0 < 8 * x ^ 3 + 8 * c1 * x ^ 2 + 2 * (c1 ^ 2 + c2) * x + (c1 * c2 - c3) := by
      have ha : 0 ≤ 8 * x ^ 3 := by positivity
      have hb : 0 ≤ 8 * c1 * x ^ 2 := by positivity
      have hc : 0 ≤ 2 * (c1 ^ 2 + c2) * x := by positivity
      linarith
    linarith

/-- Cubic Routh–Hurwitz Hopf instability: if `c₁ > 0`, `c₃ > 0`, and `c₁ c₂ - c₃ < 0`, then
    there exists a complex root `z` of `z³ + c₁ z² + c₂ z + c₃ = 0` with `Re(z) > 0`. -/
private lemma cubic_rh_instability {c1 c2 c3 : ℝ}
    (hc1 : 0 < c1) (hc3 : 0 < c3) (hH2 : c1 * c2 - c3 < 0) :
    ∃ z : ℂ, z ^ 3 + (c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c3 : ℂ) = 0 ∧ 0 < z.re := by
  let f : ℝ → ℝ := fun x => x ^ 3 + c1 * x ^ 2 + c2 * x + c3
  have hf_cont : Continuous f := by fun_prop
  -- Choose negative `L < 0` with `f L < 0`
  let M : ℝ := max 1 (|c1| + |c2| + |c3| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : |c1| + |c2| + |c3| + 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hf_neg : f (-M) < 0 := by
    have h1 : c1 * (-M) ^ 2 ≤ |c1| * M ^ 2 := by
      have := le_abs_self c1; nlinarith [sq_nonneg M]
    have h2 : c2 * (-M) ≤ |c2| * M ^ 2 := by
      have h2a : c2 * (-M) ≤ |c2| * M := by
        have := neg_le_abs c2; nlinarith
      have hM_le : M ≤ M ^ 2 := by nlinarith
      nlinarith [abs_nonneg c2, hM_le]
    have h3 : c3 ≤ |c3| * M ^ 2 := by
      have h3a : c3 ≤ |c3| := le_abs_self c3
      have h3b : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [abs_nonneg c3]
    have hsum : (|c1| + |c2| + |c3| + 1) * M ^ 2 ≤ M ^ 3 := by nlinarith
    have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
    change (-M) ^ 3 + c1 * (-M) ^ 2 + c2 * (-M) + c3 < 0
    linarith
  have hf0 : 0 < f 0 := by change (0 : ℝ) ^ 3 + c1 * 0 ^ 2 + c2 * 0 + c3 > 0; linarith
  have hzero : (0 : ℝ) ∈ Set.Icc (f (-M)) (f 0) := ⟨le_of_lt hf_neg, le_of_lt hf0⟩
  have hivt := intermediate_value_Icc (by linarith : -M ≤ 0) hf_cont.continuousOn hzero
  rcases hivt with ⟨r, ⟨_, hrle⟩, hfr⟩
  have hr_neg : r < 0 := by
    by_contra h
    have hr0 : r = 0 := le_antisymm hrle (not_lt.mp h)
    rw [hr0] at hfr
    linarith
  set s : ℝ := -r
  have hs_pos : 0 < s := by linarith
  set b : ℝ := c1 - s
  set q : ℝ := c3 / s
  have hq_pos : 0 < q := div_pos hc3 hs_pos
  have hfr' : (-s) ^ 3 + c1 * (-s) ^ 2 + c2 * (-s) + c3 = 0 := by
    have : r = -s := by linarith
    rw [← this]; exact hfr
  have hc2_eq : c2 = q + b * s := by
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have : q * s = c3 := div_mul_cancel₀ c3 hs_ne
    nlinarith [hfr']
  have hc3_eq : c3 = s * q := by
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    dsimp only [q]
    field_simp [hs_ne]
  have hH2_fac : c1 * c2 - c3 = b * (q + s * c1) := by
    have hc1_eq : c1 = b + s := by linarith
    rw [hc2_eq, hc3_eq, hc1_eq]; ring
  have hb_neg : b < 0 := by
    have hden : 0 < q + s * c1 := by positivity
    nlinarith [hH2_fac, hH2]
  have hpoly_fac : ∀ z : ℂ,
      z ^ 3 + (c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c3 : ℂ) =
      (z + (s : ℂ)) * (z ^ 2 + (b : ℂ) * z + (q : ℂ)) := by
    intro z
    have hc1c : (c1 : ℂ) = (b : ℂ) + (s : ℂ) := by exact_mod_cast (show c1 = b + s by linarith)
    have hc2c : (c2 : ℂ) = (q : ℂ) + (b : ℂ) * (s : ℂ) := by exact_mod_cast hc2_eq
    have hc3c : (c3 : ℂ) = (s : ℂ) * (q : ℂ) := by exact_mod_cast hc3_eq
    rw [hc1c, hc2c, hc3c]; ring
  by_cases hdisc : 4 * q ≤ b ^ 2
  · let w : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * q)) / 2
    refine ⟨(w : ℂ), ?_, ?_⟩
    · rw [hpoly_fac]
      have hq0 : w ^ 2 + b * w + q = 0 := by
        have hsq : Real.sqrt (b ^ 2 - 4 * q) ^ 2 = b ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
        dsimp only [w]
        nlinarith [hsq]
      have hq0c : (w : ℂ) ^ 2 + (b : ℂ) * (w : ℂ) + (q : ℂ) = 0 := by exact_mod_cast hq0
      rw [hq0c, mul_zero]
    · simp only [Complex.ofReal_re]
      have hsqnn : 0 ≤ Real.sqrt (b ^ 2 - 4 * q) := Real.sqrt_nonneg _
      dsimp only [w]; linarith
  · push Not at hdisc
    let u0 : ℝ := -b / 2
    let v0 : ℝ := Real.sqrt (4 * q - b ^ 2) / 2
    refine ⟨⟨u0, v0⟩, ?_, ?_⟩
    · rw [hpoly_fac]
      have hq0 : (⟨u0, v0⟩ : ℂ) ^ 2 + (b : ℂ) * ⟨u0, v0⟩ + (q : ℂ) = 0 := by
        have hsq : Real.sqrt (4 * q - b ^ 2) ^ 2 = 4 * q - b ^ 2 := Real.sq_sqrt (by linarith)
        apply Complex.ext
        · simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          dsimp only [u0, v0]
          nlinarith [hsq]
        · simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          dsimp only [u0, v0]
          ring
      rw [hq0, mul_zero]
    · change 0 < -b / 2; linarith

/-- Exact AM–GM polynomial inequality `x⁴ - 4 x y³ + 3 y⁴ = (x - y)² ((x + y)² + 2 y²) ≥ 0`. -/
private lemma amgm_quartic (x y : ℝ) :
    x ^ 4 - 4 * x * y ^ 3 + 3 * y ^ 4 = (x - y) ^ 2 * ((x + y) ^ 2 + 2 * y ^ 2) := by
  ring

/-- Helper: `HasDerivAt` for `x ↦ Real.arctan ((x - a) / b)` when `b ≠ 0`. -/
private lemma hasDerivAt_arctan_linear (a b : ℝ) (hb : b ≠ 0) (u : ℝ) :
    HasDerivAt (fun x => Real.arctan ((x - a) / b)) (b / ((u - a) ^ 2 + b ^ 2)) u := by
  have h1 : HasDerivAt (fun x => (x - a) / b) (1 / b) u := by
    simpa using ((hasDerivAt_id u).sub_const a).div_const b
  exact h1.arctan.congr_deriv (by field_simp [hb]; ring)

/-- Helper: `HasDerivAt` for `x ↦ Real.log (((x - a)^2 + b^2) / ((x + a)^2 + b^2))` when `b ≠ 0`. -/
private lemma hasDerivAt_log_quad_ratio (a b : ℝ) (hb : b ≠ 0) (u : ℝ) :
    HasDerivAt (fun x => Real.log (((x - a) ^ 2 + b ^ 2) / ((x + a) ^ 2 + b ^ 2)))
      (2 * (u - a) / ((u - a) ^ 2 + b ^ 2) - 2 * (u + a) / ((u + a) ^ 2 + b ^ 2)) u := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hd1 : 0 < (u - a) ^ 2 + b ^ 2 := by positivity
  have hd2 : 0 < (u + a) ^ 2 + b ^ 2 := by positivity
  have hnum : HasDerivAt (fun x => (x - a) ^ 2 + b ^ 2) (2 * (u - a)) u := by
    have h := (((hasDerivAt_id u).sub_const a).pow 2).add_const (b ^ 2)
    simpa [pow_one, mul_one] using h
  have hden : HasDerivAt (fun x => (x + a) ^ 2 + b ^ 2) (2 * (u + a)) u := by
    have h := (((hasDerivAt_id u).add_const a).pow 2).add_const (b ^ 2)
    simpa [pow_one, mul_one] using h
  have hq := hnum.div hden (ne_of_gt hd2)
  have hl := hq.log (ne_of_gt (div_pos hd1 hd2))
  have hne1 : (u - a) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hd1
  have hne2 : (u + a) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hd2
  exact hl.congr_deriv (by simp only [Pi.div_apply]; field_simp [hne1, hne2])

/-! ### Theorem 1: Single-Neuron QSFA & Stationary Frequency Distribution (Eqs. 1–5) -/

private lemma firingRatePDF_strict_max
    (tauM beta Ibar Delta : ℝ) (htm : 0 < tauM) (hb : 0 ≤ beta) (hD : 0 < Delta)
    {nu : ℝ} (hnu_pos : 0 < nu) (hnu_ne : nu ≠ firingRateMode tauM beta Ibar Delta) :
    firingRatePDF tauM beta Ibar Delta nu <
      firingRatePDF tauM beta Ibar Delta (firingRateMode tauM beta Ibar Delta) := by
  have hb1 : 0 < 1 + beta := one_add_beta_pos hb
  have hb1_ne : 1 + beta ≠ 0 := ne_of_gt hb1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have htm_ne : tauM ≠ 0 := ne_of_gt htm
  set nu_m := firingRateMode tauM beta Ibar Delta
  set K := (1 + beta) * (Real.pi * tauM) ^ 2
  have hK_pos : 0 < K := by positivity
  have hrad_pos : 0 < Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
    have hsq : |Ibar| < Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
    have := neg_abs_le Ibar; linarith
  have hnum_pos : 0 < nu_m :=
    div_pos (Real.sqrt_pos.mpr (div_pos hrad_pos (by positivity))) (mul_pos hpi htm)
  set x := K * nu ^ 2
  set xm := K * nu_m ^ 2
  have hxm_pos : 0 < xm := by positivity
  have hx_ne : x ≠ xm := by
    intro heq
    have hsq_eq : nu ^ 2 = nu_m ^ 2 := mul_left_cancel₀ (ne_of_gt hK_pos) heq
    exact hnu_ne (by nlinarith)
  have hxm_eq : xm = (Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / 3 := by
    dsimp only [xm, K, nu_m, firingRateMode]
    rw [div_pow, Real.sq_sqrt (div_nonneg (le_of_lt hrad_pos) (by positivity))]
    field_simp [hb1_ne, hpi_ne, htm_ne]
  have hquad : Ibar ^ 2 + Delta ^ 2 = 3 * xm ^ 2 - 2 * Ibar * xm := by
    rw [hxm_eq]
    have hsq : Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) ^ 2 = 4 * Ibar ^ 2 + 3 * Delta ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [hsq]
  have hkey : 0 < xm * ((x - Ibar) ^ 2 + Delta ^ 2) ^ 2 -
      x * ((xm - Ibar) ^ 2 + Delta ^ 2) ^ 2 := by
    have hD2 : Delta ^ 2 = 3 * xm ^ 2 - 2 * Ibar * xm - Ibar ^ 2 := by linarith [hquad]
    have hfac : xm * ((x - Ibar) ^ 2 + Delta ^ 2) ^ 2 -
        x * ((xm - Ibar) ^ 2 + Delta ^ 2) ^ 2 =
        xm * (x - xm) ^ 2 * ((x + xm - 2 * Ibar) ^ 2 + 8 * xm * (xm - Ibar)) := by
      rw [hD2]; ring
    have hxm_gt : Ibar < xm := by
      rw [hxm_eq]
      have hsq : 2 * |Ibar| < Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
        have h1 : (2 * |Ibar|) ^ 2 < 4 * Ibar ^ 2 + 3 * Delta ^ 2 := by
          rw [mul_pow, sq_abs]; nlinarith [sq_pos_of_pos hD]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |Ibar|)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      linarith [le_abs_self Ibar]
    rw [hfac]
    have hsq_pos : 0 < (x - xm) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne)
    have hpos_quad : 0 < (x + xm - 2 * Ibar) ^ 2 + 8 * xm * (xm - Ibar) := by
      have h1 : 0 ≤ (x + xm - 2 * Ibar) ^ 2 := sq_nonneg _
      have h2 : 0 < xm * (xm - Ibar) := mul_pos hxm_pos (sub_pos.mpr hxm_gt)
      linarith
    exact mul_pos (mul_pos hxm_pos hsq_pos) hpos_quad
  have hpdf_eq : ∀ y : ℝ, firingRatePDF tauM beta Ibar Delta y =
      (2 * K * Delta / Real.pi) * (y / ((K * y ^ 2 - Ibar) ^ 2 + Delta ^ 2)) := by
    intro y; unfold firingRatePDF lorentzianPDF; dsimp only [K]; ring
  rw [hpdf_eq nu, hpdf_eq nu_m]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hd1 : 0 < (x - Ibar) ^ 2 + Delta ^ 2 := by positivity
  have hd2 : 0 < (xm - Ibar) ^ 2 + Delta ^ 2 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hsq_lt : (nu * ((xm - Ibar) ^ 2 + Delta ^ 2)) ^ 2 <
      (nu_m * ((x - Ibar) ^ 2 + Delta ^ 2)) ^ 2 := by
    have hscaled : K * (nu * ((xm - Ibar) ^ 2 + Delta ^ 2)) ^ 2 <
        K * (nu_m * ((x - Ibar) ^ 2 + Delta ^ 2)) ^ 2 := by
      have hL : K * (nu * ((xm - Ibar) ^ 2 + Delta ^ 2)) ^ 2 =
          x * ((xm - Ibar) ^ 2 + Delta ^ 2) ^ 2 := by dsimp only [x]; ring
      have hR : K * (nu_m * ((x - Ibar) ^ 2 + Delta ^ 2)) ^ 2 =
          xm * ((x - Ibar) ^ 2 + Delta ^ 2) ^ 2 := by dsimp only [xm]; ring
      rw [hL, hR]
      linarith [hkey]
    exact lt_of_mul_lt_mul_left hscaled (le_of_lt hK_pos)
  exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt (mul_pos hnum_pos hd1)) hsq_lt

/-- **Theorem 1 (Single-Neuron QSFA & Stationary Firing-Rate Distribution, Eqs. 1–5, Figs. 1–2)**:
    1. Exact single-neuron QSFA ODE solution (Eqs. 1b, 2), initial value `a_j(0) = c_0`,
       asymptotic convergence `a_j(t) → a_j^* = β I / (1 + β)` (Eq. 3), net steady current
       `I - a_j^* = I / (1 + β)` preserving `sgn(I)` (including negative adaptation for `I < 0`),
       and sign-preserving transient `I - a_j(t)` for `a_j(0) = 0`.
    2. Strict decrease of single-neuron f–I curve `ν_j` (Eq. 4) in `β`, and exact Fig. 1
       steady state `a_j^* = 50/3` for `β = 5, I = 20`.
    3. Exact antiderivative and improper integral limit proving the `β`-independent active
       fraction `∫_0^∞ P_0(ν) dν = 1/2 + arctan(Ī/Δ)/π` (Eq. 5 & Footnote L373).
    4. Exact elementary partial-fraction antiderivative and improper integral limit proving
       `∫_0^∞ ν P_0(ν) dν = Φ(Ī)`, linking Eq. (5) rigorously to the population f–I curve Eq. (26).
    5. Exact unique positive mode `ν_mode > 0` of `P_0(ν)` (`P_0'(ν_mode) = 0` and strict global
       maximum on `(0, ∞)`), scaling exactly as `(1 + β)^{-1/2}` with `(1 + β)^{+1/2}` peak height. -/
theorem solution_single_neuron_qsfa_and_frequency_distribution
    (tauM tauA beta I Ibar Delta c0 : ℝ)
    (htm : 0 < tauM) (hta : 0 < tauA) (hb : 0 ≤ beta) (hD : 0 < Delta) :
    -- (1) Exact single-neuron QSFA ODE, IC, asymptotic limit & sign-preserving net drive
    (∀ t : ℝ, HasDerivAt (singleNeuronASol tauA beta I c0)
        ((-(1 + beta) * singleNeuronASol tauA beta I c0 t + beta * I) / tauA) t) ∧
    singleNeuronASol tauA beta I c0 0 = c0 ∧
    Tendsto (singleNeuronASol tauA beta I c0) atTop (nhds (singleNeuronAFP beta I)) ∧
    I - singleNeuronAFP beta I = I / (1 + beta) ∧
    (∀ t : ℝ, I - singleNeuronASol tauA beta I 0 t =
      I * (1 + beta * Real.exp (-t * (1 + beta) / tauA)) / (1 + beta)) ∧
    (0 < beta → I < 0 → singleNeuronAFP beta I < 0 ∧ I < I - singleNeuronAFP beta I ∧
      I - singleNeuronAFP beta I < 0) ∧
    -- (2) Single-neuron f-I monotonicity in β & Fig. 1 witness
    (∀ b1 b2 : ℝ, 0 ≤ b1 → b1 < b2 → 0 < I →
      singleNeuronFI tauM b2 I < singleNeuronFI tauM b1 I) ∧
    singleNeuronAFP 5 20 = 50 / 3 ∧
    -- (3) Exact active-fraction antiderivative & improper integral = 1/2 + arctan(Ī/Δ)/π
    (∀ nu : ℝ, HasDerivAt (firingRateCDF tauM beta Ibar Delta)
      (firingRatePDF tauM beta Ibar Delta nu) nu) ∧
    Tendsto (fun M => firingRateCDF tauM beta Ibar Delta M - firingRateCDF tauM beta Ibar Delta 0)
      atTop (nhds (1 / 2 + Real.arctan (Ibar / Delta) / Real.pi)) ∧
    -- (4) Exact first-moment antiderivative & improper integral = Φ(Ī) (Eq. 26)
    (∀ nu : ℝ, HasDerivAt (firingRateFirstMomentAntideriv tauM beta Ibar Delta)
      (nu * firingRatePDF tauM beta Ibar Delta nu) nu) ∧
    firingRateFirstMomentAntideriv tauM beta Ibar Delta 0 = 0 ∧
    Tendsto (fun M => firingRateFirstMomentAntideriv tauM beta Ibar Delta M -
        firingRateFirstMomentAntideriv tauM beta Ibar Delta 0)
      atTop (nhds (popFI tauM beta Delta Ibar)) ∧
    -- (5) Exact unique positive mode of P_0(ν) & exact (1 + β)^{-1/2} contraction law
    0 < firingRateMode tauM beta Ibar Delta ∧
    HasDerivAt (firingRatePDF tauM beta Ibar Delta) 0 (firingRateMode tauM beta Ibar Delta) ∧
    (∀ nu : ℝ, 0 < nu → nu ≠ firingRateMode tauM beta Ibar Delta →
      firingRatePDF tauM beta Ibar Delta nu <
        firingRatePDF tauM beta Ibar Delta (firingRateMode tauM beta Ibar Delta)) ∧
    firingRateMode tauM beta Ibar Delta =
      firingRateMode tauM 0 Ibar Delta / Real.sqrt (1 + beta) ∧
    firingRatePDF tauM beta Ibar Delta (firingRateMode tauM beta Ibar Delta) =
      Real.sqrt (1 + beta) *
        firingRatePDF tauM 0 Ibar Delta (firingRateMode tauM 0 Ibar Delta) := by
  have hb1 : 0 < 1 + beta := one_add_beta_pos hb
  have hb1_ne : 1 + beta ≠ 0 := ne_of_gt hb1
  have hta_ne : tauA ≠ 0 := ne_of_gt hta
  have htm_ne : tauM ≠ 0 := ne_of_gt htm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hD_ne : Delta ≠ 0 := ne_of_gt hD
  have hsqb_pos : 0 < Real.sqrt (1 + beta) := Real.sqrt_pos.mpr hb1
  have hsqb_ne : Real.sqrt (1 + beta) ≠ 0 := ne_of_gt hsqb_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) ODE HasDerivAt
    intro t
    have hlin : HasDerivAt (fun s => -s * (1 + beta) / tauA) (-(1 + beta) / tauA) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have h2 := (h1.mul_const (1 + beta)).div_const tauA
      exact h2.congr_deriv (by ring)
    have hexp := hlin.exp
    have hsol : HasDerivAt (singleNeuronASol tauA beta I c0)
        (c0 * (Real.exp (-t * (1 + beta) / tauA) * (-(1 + beta) / tauA)) +
          singleNeuronAFP beta I * (0 - Real.exp (-t * (1 + beta) / tauA) *
            (-(1 + beta) / tauA))) t := by
      unfold singleNeuronASol
      exact (hexp.const_mul c0).add ((hasDerivAt_const t (1 : ℝ) |>.sub hexp).const_mul _)
    exact hsol.congr_deriv (by unfold singleNeuronASol singleNeuronAFP; field_simp [hb1_ne, hta_ne]; ring)
  · -- (1b) IC a(0) = c0
    unfold singleNeuronASol; simp
  · -- (1c) Limit t → ∞
    unfold singleNeuronASol
    have hrate : 0 < (1 + beta) / tauA := div_pos hb1 hta
    have hexp0 : Tendsto (fun t => Real.exp (-t * (1 + beta) / tauA)) atTop (nhds 0) := by
      have hlin : Tendsto (fun t => -t * (1 + beta) / tauA) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ => t * ((1 + beta) / tauA)) atTop atTop :=
          Tendsto.atTop_mul_const hrate tendsto_id
        have h2 : Tendsto (fun t : ℝ => -(t * ((1 + beta) / tauA))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp h1
        exact h2.congr (fun t => by ring)
      exact Real.tendsto_exp_atBot.comp hlin
    have hlim := ((tendsto_const_nhds (x := c0)).mul hexp0).add
      ((tendsto_const_nhds (x := singleNeuronAFP beta I)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0))
    simpa using hlim
  · -- (1d) I - a* = I/(1+beta)
    unfold singleNeuronAFP
    field_simp [hb1_ne]; ring
  · -- (1e) Transient sign-preserving net drive for c0 = 0
    intro t
    unfold singleNeuronASol singleNeuronAFP
    field_simp [hb1_ne]; ring
  · -- (1f) Negative adaptation for I < 0
    intro hbpos hIneg
    unfold singleNeuronAFP
    refine ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbpos hIneg) hb1, ?_, ?_⟩
    · have : beta * I / (1 + beta) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbpos hIneg) hb1
      linarith
    · have : I - beta * I / (1 + beta) = I / (1 + beta) := by field_simp [hb1_ne]; ring
      rw [this]
      exact div_neg_of_neg_of_pos hIneg hb1
  · -- (2a) Single-neuron f-I monotonicity in β
    intro b1 b2 hb1' hlt hIpos
    unfold singleNeuronFI
    rw [if_pos hIpos, if_pos hIpos]
    apply div_lt_div_of_pos_right _ (mul_pos hpi htm)
    apply Real.sqrt_lt_sqrt (div_nonneg (le_of_lt hIpos) (by linarith))
    exact div_lt_div_of_pos_left hIpos (by linarith) (by linarith)
  · -- (2b) Fig. 1 witness
    unfold singleNeuronAFP; norm_num
  · -- (3a) Active-fraction antiderivative
    intro nu
    unfold firingRateCDF firingRatePDF lorentzianPDF
    have hinner : HasDerivAt (fun x => ((1 + beta) * (Real.pi * tauM * x) ^ 2 - Ibar) / Delta)
        (2 * (1 + beta) * (Real.pi * tauM) ^ 2 * nu / Delta) nu := by
      have h1 : HasDerivAt (fun x : ℝ => Real.pi * tauM * x) (Real.pi * tauM) nu := by
        simpa using (hasDerivAt_id nu).const_mul (Real.pi * tauM)
      have h2 := ((h1.pow 2).const_mul (1 + beta) |>.sub_const Ibar).div_const Delta
      exact h2.congr_deriv (by ring)
    have h3 := hinner.arctan.div_const Real.pi
    exact h3.congr_deriv (by field_simp [hpi_ne, hD_ne]; ring)
  · -- (3b) Active-fraction improper integral limit
    have h0 : firingRateCDF tauM beta Ibar Delta 0 = -Real.arctan (Ibar / Delta) / Real.pi := by
      unfold firingRateCDF
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_sub, neg_div, Real.arctan_neg]
    have htop : Tendsto (fun M => ((1 + beta) * (Real.pi * tauM * M) ^ 2 - Ibar) / Delta)
        atTop atTop := by
      have hcoef : 0 < (1 + beta) * (Real.pi * tauM) ^ 2 / Delta := by positivity
      have hsq : Tendsto (fun M : ℝ => M ^ 2) atTop atTop :=
        Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hmul := Tendsto.const_mul_atTop hcoef hsq
      have hsub := hmul.atTop_add (tendsto_const_nhds (x := -Ibar / Delta))
      exact hsub.congr (fun M => by ring)
    have harc : Tendsto (fun M => firingRateCDF tauM beta Ibar Delta M)
        atTop (nhds ((Real.pi / 2) / Real.pi)) := by
      unfold firingRateCDF
      exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop).div_const Real.pi
    have hsub := harc.sub (tendsto_const_nhds (x := firingRateCDF tauM beta Ibar Delta 0))
    have hlim_eq : Real.pi / 2 / Real.pi - firingRateCDF tauM beta Ibar Delta 0 =
        1 / 2 + Real.arctan (Ibar / Delta) / Real.pi := by
      rw [h0]; field_simp [hpi_ne]; ring
    rwa [hlim_eq] at hsub
  · -- (4a) Exact first-moment antiderivative
    intro nu
    set a := momentRootA Ibar Delta
    set b := momentRootB Ibar Delta
    set c := Real.sqrt (1 + beta) * Real.pi * tauM
    have ha_pos : 0 < a := momentRootA_pos hD
    have hb_pos : 0 < b := momentRootB_pos hD
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    have hc_pos : 0 < c := by positivity
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    obtain ⟨hab_sub, hab_prod, _⟩ := momentRoot_identities hD
    have hF_deriv : ∀ u : ℝ, HasDerivAt
        (fun x => a * (Real.arctan ((x - a) / b) + Real.arctan ((x + a) / b)) / Real.pi +
          b * Real.log (((x - a) ^ 2 + b ^ 2) / ((x + a) ^ 2 + b ^ 2)) / (2 * Real.pi))
        (2 * Delta * u ^ 2 / (Real.pi * ((u ^ 2 - Ibar) ^ 2 + Delta ^ 2))) u := by
      intro u
      have h1 := hasDerivAt_arctan_linear a b hb_ne u
      have h2' : HasDerivAt (fun x => Real.arctan ((x + a) / b))
          (b / ((u + a) ^ 2 + b ^ 2)) u := by
        have hfun : (fun x => Real.arctan ((x + a) / b)) = (fun x => Real.arctan ((x - -a) / b)) := by
          ext x; ring_nf
        rw [hfun]
        exact (hasDerivAt_arctan_linear (-a) b hb_ne u).congr_deriv (by ring)
      have h3 := hasDerivAt_log_quad_ratio a b hb_ne u
      have hall := (((h1.add h2').const_mul a).div_const Real.pi).add
        ((h3.const_mul b).div_const (2 * Real.pi))
      refine hall.congr_deriv ?_
      have hfac : ((u - a) ^ 2 + b ^ 2) * ((u + a) ^ 2 + b ^ 2) =
          (u ^ 2 - Ibar) ^ 2 + Delta ^ 2 := by
        calc ((u - a) ^ 2 + b ^ 2) * ((u + a) ^ 2 + b ^ 2)
            = (u ^ 2 - (a ^ 2 - b ^ 2)) ^ 2 + (2 * a * b) ^ 2 := by ring
          _ = (u ^ 2 - Ibar) ^ 2 + Delta ^ 2 := by rw [hab_sub, hab_prod]
      have hd1 : (u - a) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hd2 : (u + a) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
      rw [← hfac, ← hab_prod]
      field_simp [hd1, hd2, hpi_ne]
      ring
    have hu_deriv : HasDerivAt (fun x => c * x) c nu := by
      simpa using (hasDerivAt_id nu).const_mul c
    have hcomp := ((hF_deriv (c * nu)).comp nu hu_deriv).div_const c
    have hfun_eq : firingRateFirstMomentAntideriv tauM beta Ibar Delta =
        fun x => ((fun y => a * (Real.arctan ((y - a) / b) + Real.arctan ((y + a) / b)) / Real.pi +
          b * Real.log (((y - a) ^ 2 + b ^ 2) / ((y + a) ^ 2 + b ^ 2)) / (2 * Real.pi)) ∘
          fun y => c * y) x / c := rfl
    rw [hfun_eq]
    refine hcomp.congr_deriv ?_
    unfold firingRatePDF lorentzianPDF
    have hc2 : c ^ 2 = (1 + beta) * (Real.pi * tauM) ^ 2 := by
      dsimp only [c]
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hb1)]
      ring
    have hcu2 : (c * nu) ^ 2 = (1 + beta) * (Real.pi * tauM * nu) ^ 2 := by
      calc (c * nu) ^ 2 = c ^ 2 * nu ^ 2 := by ring
        _ = (1 + beta) * (Real.pi * tauM) ^ 2 * nu ^ 2 := by rw [hc2]
        _ = (1 + beta) * (Real.pi * tauM * nu) ^ 2 := by ring
    rw [hcu2]
    have hden : ((1 + beta) * (Real.pi * tauM * nu) ^ 2 - Ibar) ^ 2 + Delta ^ 2 ≠ 0 :=
      ne_of_gt (by positivity)
    field_simp [hc_ne, hpi_ne, hden]
  · -- (4b) First-moment antiderivative vanishes at 0
    unfold firingRateFirstMomentAntideriv
    have hb_ne : momentRootB Ibar Delta ≠ 0 := ne_of_gt (momentRootB_pos hD)
    simp only [mul_zero, zero_sub, zero_add, neg_div, Real.arctan_neg, neg_add_cancel, mul_zero,
      zero_div, neg_sq]
    have hd : momentRootA Ibar Delta ^ 2 + momentRootB Ibar Delta ^ 2 ≠ 0 :=
      ne_of_gt (by positivity)
    rw [div_self hd, Real.log_one]
    ring
  · -- (4c) First-moment improper integral limit = Φ(Ī)
    set a := momentRootA Ibar Delta
    set b := momentRootB Ibar Delta
    set c := Real.sqrt (1 + beta) * Real.pi * tauM
    have ha_pos : 0 < a := momentRootA_pos hD
    have hb_pos : 0 < b := momentRootB_pos hD
    have hc_pos : 0 < c := by positivity
    have h0 : firingRateFirstMomentAntideriv tauM beta Ibar Delta 0 = 0 := by
      unfold firingRateFirstMomentAntideriv
      simp only [mul_zero, zero_sub, zero_add, neg_div, Real.arctan_neg, neg_add_cancel, mul_zero,
        zero_div, neg_sq]
      have hd : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
      rw [div_self hd, Real.log_one]; ring
    have hu_top : Tendsto (fun M : ℝ => c * M) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_id
    have harc1 : Tendsto (fun M : ℝ => Real.arctan ((c * M - a) / b))
        atTop (nhds (Real.pi / 2)) := by
      have h1 : Tendsto (fun M : ℝ => (c * M - a) / b) atTop atTop := by
        have hsub : Tendsto (fun M : ℝ => c * M + (-a)) atTop atTop :=
          hu_top.atTop_add tendsto_const_nhds
        exact (Tendsto.atTop_mul_const (inv_pos.mpr hb_pos) hsub).congr (fun M => by ring)
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    have harc2 : Tendsto (fun M : ℝ => Real.arctan ((c * M + a) / b))
        atTop (nhds (Real.pi / 2)) := by
      have h1 : Tendsto (fun M : ℝ => (c * M + a) / b) atTop atTop := by
        have hadd : Tendsto (fun M : ℝ => c * M + a) atTop atTop :=
          hu_top.atTop_add tendsto_const_nhds
        exact (Tendsto.atTop_mul_const (inv_pos.mpr hb_pos) hadd).congr (fun M => by ring)
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    have hrat1 : Tendsto (fun M : ℝ => ((c * M - a) ^ 2 + b ^ 2) / ((c * M + a) ^ 2 + b ^ 2))
        atTop (nhds 1) := by
      have hinv0 : Tendsto (fun M : ℝ => (c * M)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hu_top
      have hnum : Tendsto (fun M : ℝ => (1 - a * (c * M)⁻¹) ^ 2 + b ^ 2 * ((c * M)⁻¹) ^ 2)
          atTop (nhds 1) := by
        have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := a)).mul hinv0)).pow 2).add
          ((tendsto_const_nhds (x := b ^ 2)).mul (hinv0.pow 2))
        simpa using h
      have hden : Tendsto (fun M : ℝ => (1 + a * (c * M)⁻¹) ^ 2 + b ^ 2 * ((c * M)⁻¹) ^ 2)
          atTop (nhds 1) := by
        have h := (((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := a)).mul hinv0)).pow 2).add
          ((tendsto_const_nhds (x := b ^ 2)).mul (hinv0.pow 2))
        simpa using h
      have hdiv : Tendsto (fun M : ℝ =>
          ((1 - a * (c * M)⁻¹) ^ 2 + b ^ 2 * ((c * M)⁻¹) ^ 2) /
          ((1 + a * (c * M)⁻¹) ^ 2 + b ^ 2 * ((c * M)⁻¹) ^ 2)) atTop (nhds (1 / 1)) :=
        hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hcm : c * M ≠ 0 := ne_of_gt (mul_pos hc_pos hM)
      field_simp [hcm]
    have hlog0 : Tendsto (fun M : ℝ =>
        Real.log (((c * M - a) ^ 2 + b ^ 2) / ((c * M + a) ^ 2 + b ^ 2))) atTop (nhds 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat1
      rw [Real.log_one] at h
      exact h
    have hall : Tendsto (fun M => firingRateFirstMomentAntideriv tauM beta Ibar Delta M)
        atTop (nhds ((a * (Real.pi / 2 + Real.pi / 2) / Real.pi + b * 0 / (2 * Real.pi)) / c)) := by
      unfold firingRateFirstMomentAntideriv
      exact (((((harc1.add harc2).const_mul a).div_const Real.pi).add
        ((hlog0.const_mul b).div_const (2 * Real.pi))).div_const c)
    have hsub := hall.sub (tendsto_const_nhds (x := firingRateFirstMomentAntideriv tauM beta Ibar Delta 0))
    have hlim_eq : (a * (Real.pi / 2 + Real.pi / 2) / Real.pi + b * 0 / (2 * Real.pi)) / c -
        firingRateFirstMomentAntideriv tauM beta Ibar Delta 0 = popFI tauM beta Delta Ibar := by
      rw [h0, sub_zero]
      unfold popFI
      dsimp only [a, momentRootA, c]
      rw [Real.sqrt_div (by
        have hsq : |Ibar| < Real.sqrt (Ibar ^ 2 + Delta ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
        have := neg_abs_le Ibar; linarith)]
      have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr two_pos)
      field_simp [hpi_ne, hsqb_ne, htm_ne, hsq2_ne]
      ring
    rwa [hlim_eq] at hsub
  · -- (5a) Mode > 0
    unfold firingRateMode
    have hrad : 0 < Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
      have hsq : |Ibar| < Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
      have := neg_abs_le Ibar; linarith
    exact div_pos (Real.sqrt_pos.mpr (div_pos hrad (by positivity))) (mul_pos hpi htm)
  · -- (5b) P_0'(nu_mode) = 0
    set nu_m := firingRateMode tauM beta Ibar Delta
    set K := (1 + beta) * (Real.pi * tauM) ^ 2
    have hK_pos : 0 < K := by positivity
    have hrad_pos : 0 < Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
      have hsq : |Ibar| < Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
      have := neg_abs_le Ibar; linarith
    have hx_eq : K * nu_m ^ 2 = (Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / 3 := by
      dsimp only [K, nu_m, firingRateMode]
      rw [div_pow, Real.sq_sqrt (div_nonneg (le_of_lt hrad_pos) (by positivity))]
      field_simp [hb1_ne, hpi_ne, htm_ne]
    have hquad : -3 * (K * nu_m ^ 2) ^ 2 + 2 * Ibar * (K * nu_m ^ 2) + Ibar ^ 2 + Delta ^ 2 = 0 := by
      rw [hx_eq]
      have hsq : Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) ^ 2 = 4 * Ibar ^ 2 + 3 * Delta ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [hsq]
    have hfun_eq : firingRatePDF tauM beta Ibar Delta =
        fun x => (2 * K * Delta / Real.pi) * (x / ((K * x ^ 2 - Ibar) ^ 2 + Delta ^ 2)) := by
      ext x; unfold firingRatePDF lorentzianPDF; dsimp only [K]; ring
    rw [hfun_eq]
    have hden_pos : 0 < (K * nu_m ^ 2 - Ibar) ^ 2 + Delta ^ 2 := by positivity
    have hden_deriv : HasDerivAt (fun x => (K * x ^ 2 - Ibar) ^ 2 + Delta ^ 2)
        (4 * K * nu_m * (K * nu_m ^ 2 - Ibar)) nu_m := by
      have h1 : HasDerivAt (fun x : ℝ => K * x ^ 2 - Ibar) (2 * K * nu_m) nu_m := by
        have h := (((hasDerivAt_id nu_m).pow 2).const_mul K).sub_const Ibar
        exact h.congr_deriv (by simp only [id_eq]; ring)
      have h2 := (h1.pow 2).add_const (Delta ^ 2)
      exact h2.congr_deriv (by ring)
    have hq := ((hasDerivAt_id nu_m).div hden_deriv (ne_of_gt hden_pos)).const_mul
      (2 * K * Delta / Real.pi)
    refine hq.congr_deriv ?_
    have hnum0 : 1 * ((K * nu_m ^ 2 - Ibar) ^ 2 + Delta ^ 2) -
        nu_m * (4 * K * nu_m * (K * nu_m ^ 2 - Ibar)) = 0 := by
      nlinarith [hquad]
    simp only [id_eq]
    rw [hnum0, zero_div, mul_zero]
  · -- (5c) Strict global maximum on (0, ∞)
    intro nu hnu_pos hnu_ne
    exact firingRatePDF_strict_max tauM beta Ibar Delta htm hb hD hnu_pos hnu_ne
  · -- (5d) Mode scaling (1 + β)^{-1/2}
    unfold firingRateMode
    have hrad_nn : 0 ≤ Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
      have hsq : |Ibar| < Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
      have := neg_abs_le Ibar; linarith
    have hrew : (Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / (3 * (1 + beta)) =
        ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / (3 * (1 + 0))) / (1 + beta) := by
      field_simp [hb1_ne]; ring
    rw [hrew, Real.sqrt_div (div_nonneg hrad_nn (by norm_num))]
    field_simp [hpi_ne, htm_ne, hsqb_ne]
  · -- (5e) Peak height scaling (1 + β)^{+1/2}
    unfold firingRatePDF lorentzianPDF firingRateMode
    have hrad_nn : 0 ≤ Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
      have hsq : |Ibar| < Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg Ibar) (by nlinarith)
      have := neg_abs_le Ibar; linarith
    have hrew : (Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / (3 * (1 + beta)) =
        ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / (3 * (1 + 0))) / (1 + beta) := by
      field_simp [hb1_ne]; ring
    rw [hrew, Real.sqrt_div (div_nonneg hrad_nn (by norm_num))]
    have hsq1 : (Real.pi * tauM * (Real.sqrt ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) /
        (3 * (1 + 0))) / Real.sqrt (1 + beta) / (Real.pi * tauM))) ^ 2 =
        (Real.pi * tauM * (Real.sqrt ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) /
        (3 * (1 + 0))) / (Real.pi * tauM))) ^ 2 / (1 + beta) := by
      have hs : Real.sqrt (1 + beta) ^ 2 = 1 + beta := Real.sq_sqrt (le_of_lt hb1)
      field_simp [hpi_ne, htm_ne, hsqb_ne]
      rw [hs]
    rw [hsq1]
    have hcancel : (1 + beta) * ((Real.pi * tauM * (Real.sqrt ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) /
        (3 * (1 + 0))) / (Real.pi * tauM))) ^ 2 / (1 + beta)) =
        (1 + 0) * (Real.pi * tauM * (Real.sqrt ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) /
        (3 * (1 + 0))) / (Real.pi * tauM))) ^ 2 := by
      field_simp [hb1_ne]; ring
    rw [hcancel]
    have hs : Real.sqrt (1 + beta) ^ 2 = 1 + beta := Real.sq_sqrt (le_of_lt hb1)
    field_simp [hpi_ne, htm_ne, hsqb_ne]
    rw [hs]; ring

/-! ### Theorem 2: Lorentzian Ansatz, Conformal Map, 4D Lift & Verbatim Erratum 1 -/

/-- **Theorem 2 (Lorentzian Ansatz, Conformal Map, 4D Autonomous Lift & Verbatim Erratum 1,
    Eqs. 6–24, Appendix A, Footnotes L545 & L630)**:
    1. Exact algebraic reduction of the continuity PDE Eq. (14) under the Lorentzian ansatz
       Eq. (15) to `τ_m X' = 2 X Y`, `τ_m Y' = Y² - X² + I`, equivalent to complex Riccati Eq. (16).
    2. Sharpened pole-selection criterion (Footnote L545): `h(t) ∈ [0, β/(1+β)) ⊂ [0, 1)` strictly,
       `J τ_m R` cancels identically without requiring `R = 0`, and simultaneous positivity for
       both independent cases holds iff `η_i < 0 ∧ c_i > 0`.
    3. Exact transient FRE Eqs. (21a–b), exact `B(t)` ODE (Eq. 22), strict forward invariance
       `rhsR_trans P gamma t 0 V > 0` on `{R = 0}`, and exact 4D autonomous lifting via
       `A_tot = A + c̄ e^{-t/τ}` and `D_tot = Δ + γ e^{-t/τ} + B(t)`.
    4. Exact Appendix A `θ`-neuron transformation (`V = tan(θ/2)`) and conformal Möbius bijection
       `W = (1 - Z^*)/(1 + Z^*)` between `{‖Z‖ < 1}` and `{Re(W) > 0}`.
    5. **Verbatim Erratum 1a & 1b (Section III Footnote L636 & L640)**:
       proves repaired `A_repaired` solves Eq. (23) identically, proves L640's printed
       `A = η̄/(1+β) + Ã` leaves exact residual `(1 - β) η̄ ≠ 0` (collapsing at `β = 0`), and
       proves L636's printed `A = η̄(1 - e^{-t τ})/(1+β) + Ã` leaves exact residual
       `η̄((1 - β) + (τ² - 1) e^{-t τ}) ≠ 0` (with concrete Fig. 4/6 & Fig. S1 counterexamples). -/
theorem solution_lorentzian_ansatz_conformal_map_and_erratum1
    (P : QSFAFREParams) (hP : ParamsPos P) :
    -- (1) Continuity PDE + Lorentzian ansatz = complex Riccati Eq. (16)
    (∀ X Y Xp Yp I V : ℝ, (V - Y) ^ 2 + X ^ 2 ≠ 0 →
      P.tauM * Xp = 2 * X * Y → P.tauM * Yp = Y ^ 2 - X ^ 2 + I →
      let D := (V - Y) ^ 2 + X ^ 2
      (P.tauM * (Xp * D - X * (-2 * (V - Y) * Yp + 2 * X * Xp)) / (Real.pi * D ^ 2)) +
      (X * (2 * V * D - (V ^ 2 + I) * (2 * (V - Y))) / (Real.pi * D ^ 2)) = 0 ∧
      (P.tauM : ℂ) * ((Xp : ℂ) + Complex.I * (Yp : ℂ)) =
        Complex.I * ((I : ℂ) - ((X : ℂ) + Complex.I * (Y : ℂ)) ^ 2)) ∧
    -- (2) Sharpened pole-selection criterion (Footnote L545)
    (∀ t : ℝ, 0 ≤ t →
      0 ≤ adaptKernelH P.tauA P.beta t ∧
      adaptKernelH P.tauA P.beta t < P.beta / (1 + P.beta) + (if P.beta = 0 then 1 else 0) ∧
      adaptKernelH P.tauA P.beta t < 1) ∧
    (∀ t R Y l etaR etaI cR cI : ℝ,
      (Complex.I * ((P.J * P.tauM * R : ℂ) +
        ((etaR : ℂ) + Complex.I * (etaI : ℂ)) * (1 - (adaptKernelH P.tauA P.beta t : ℂ)) -
        (l : ℂ) - ((cR : ℂ) + Complex.I * (cI : ℂ)) * (Real.exp (-t / tauEff P) : ℂ) +
        (Y : ℂ) ^ 2)).re =
      -etaI * (1 - adaptKernelH P.tauA P.beta t) + cI * Real.exp (-t / tauEff P)) ∧
    (∀ t etaI cI : ℝ, 0 ≤ t →
      ((0 < -etaI * (1 - adaptKernelH P.tauA P.beta t) ∧ 0 < cI * Real.exp (-t / tauEff P)) ↔
        (etaI < 0 ∧ 0 < cI))) ∧
    -- (3) Exact B(t) ODE, pole evaluation of Eq. (16) -> Eqs. (21a-b), {R>0} invariance & 4D lift
    (∀ t : ℝ, HasDerivAt (imagAdaptB P)
      ((-(1 + P.beta) * imagAdaptB P t - P.beta * P.Delta) / P.tauA) t) ∧
    imagAdaptB P 0 = 0 ∧
    (∀ gamma cBar t R V A : ℝ,
      let W : ℂ := (Real.pi * P.tauM * R : ℂ) + Complex.I * (V : ℂ)
      let rhsW : ℂ := Complex.I * ((P.J * P.tauM * R : ℂ) +
        ((P.etaBar : ℂ) - Complex.I * (P.Delta : ℂ)) -
        ((cBar : ℂ) + Complex.I * (gamma : ℂ)) * (Real.exp (-t / tauEff P) : ℂ) -
        ((A : ℂ) + Complex.I * (imagAdaptB P t : ℂ)) - W ^ 2)
      rhsW.re / (Real.pi * P.tauM ^ 2) = rhsR_trans P gamma t R V ∧
      rhsW.im / P.tauM = rhsV_trans P cBar t R V A) ∧
    (∀ gamma t V : ℝ, 0 ≤ gamma → 0 ≤ t →
      dEff P ≤ totalHetD P gamma t ∧ 0 < rhsR_trans P gamma t 0 V) ∧
    (∀ gamma t : ℝ, HasDerivAt (totalHetD P gamma)
      ((-(1 + P.beta) * totalHetD P gamma t + P.Delta) / P.tauA) t) ∧
    -- (4) Appendix A θ-neuron transformation & conformal Möbius bijection
    (∀ theta I a : ℝ, Real.cos (theta / 2) ≠ 0 →
      (Real.tan (theta / 2)) ^ 2 + I - a =
        (1 - Real.cos theta + (1 + Real.cos theta) * (I - a)) / (1 + Real.cos theta) ∧
      HasDerivAt (fun th => Real.tan (th / 2)) (1 / (1 + Real.cos theta)) theta) ∧
    (∀ Z : ℂ, ‖Z‖ < 1 → 0 < (mobiusZtoW Z).re ∧ mobiusWtoZ (mobiusZtoW Z) = Z) ∧
    (∀ W : ℂ, 0 < W.re → ‖mobiusWtoZ W‖ < 1 ∧ mobiusZtoW (mobiusWtoZ W) = W) ∧
    -- (5) Verbatim Erratum 1a & 1b (Section III Footnote L636 & L640)
    (∀ (Atilde R : ℝ → ℝ) (t : ℝ),
      HasDerivAt Atilde ((-(1 + P.beta) * Atilde t + P.beta * P.J * P.tauM * R t) / P.tauA) t →
      HasDerivAt (A_repaired P Atilde) (rhsA P (R t) (A_repaired P Atilde t)) t ∧
      A_repaired P Atilde 0 = Atilde 0 ∧
      HasDerivAt (A_printed_L640 P Atilde)
        (rhsA P (R t) (A_printed_L640 P Atilde t) + (1 - P.beta) * P.etaBar / P.tauA) t ∧
      HasDerivAt (A_printed_L636 P Atilde)
        (rhsA P (R t) (A_printed_L636 P Atilde t) +
          P.etaBar * ((1 - P.beta) + (tauEff P ^ 2 - 1) * Real.exp (-t * tauEff P)) / P.tauA) t) ∧
    -- Concrete numerical counterexamples for Erratum 1a (β = 0 and Fig. S1 β = 1/3) & 1b (Fig. 4/6)
    (1 - witnessFigS1_J20.beta) * witnessFigS1_J20.etaBar = -(10 / 3 : ℝ) ∧
    tauEff witnessFig4_YellowStar ^ 2 - 1 = 2499 := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have htm_ne : P.tauM ≠ 0 := ne_of_gt hP.1
  have hta_ne : P.tauA ≠ 0 := ne_of_gt hP.2.1
  have htau_pos : 0 < tauEff P := tauEff_pos hP
  have htau_ne : tauEff P ≠ 0 := ne_of_gt htau_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Continuity PDE + Lorentzian ansatz = complex Riccati
    intro X Y Xp Yp I V hDne hXp hYp
    refine ⟨?_, ?_⟩
    · have hD2 : ((V - Y) ^ 2 + X ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hDne
      have hnum : P.tauM * (Xp * ((V - Y) ^ 2 + X ^ 2) - X * (-2 * (V - Y) * Yp + 2 * X * Xp)) +
          X * (2 * V * ((V - Y) ^ 2 + X ^ 2) - (V ^ 2 + I) * (2 * (V - Y))) = 0 := by
        have hrew : P.tauM * (Xp * ((V - Y) ^ 2 + X ^ 2) - X * (-2 * (V - Y) * Yp + 2 * X * Xp)) =
            (P.tauM * Xp) * ((V - Y) ^ 2 - X ^ 2) + 2 * X * (V - Y) * (P.tauM * Yp) := by ring
        rw [hrew, hXp, hYp]
        ring
      rw [← add_div, hnum, zero_div]
    · apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
          Complex.sub_im]
        linarith
      · simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
          Complex.sub_im]
        linarith
  · -- (2a) Strict bounds on h(t)
    intro t ht
    unfold adaptKernelH
    have hexp_pos : 0 < Real.exp (-t * (1 + P.beta) / P.tauA) := Real.exp_pos _
    have hexp_le1 : Real.exp (-t * (1 + P.beta) / P.tauA) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hP.2.1)
    have hnn : 0 ≤ P.beta / (1 + P.beta) * (1 - Real.exp (-t * (1 + P.beta) / P.tauA)) :=
      mul_nonneg (div_nonneg hP.2.2.1 (le_of_lt hb1)) (by linarith)
    have hlt1 : P.beta / (1 + P.beta) * (1 - Real.exp (-t * (1 + P.beta) / P.tauA)) < 1 := by
      have hb_lt1 : P.beta / (1 + P.beta) < 1 := by rw [div_lt_one hb1]; linarith
      have h1 : 1 - Real.exp (-t * (1 + P.beta) / P.tauA) < 1 := by linarith
      nlinarith [div_nonneg hP.2.2.1 (le_of_lt hb1)]
    refine ⟨hnn, ?_, hlt1⟩
    by_cases hbz : P.beta = 0
    · rw [if_pos hbz, hbz]; norm_num
    · rw [if_neg hbz, add_zero]
      have hbpos : 0 < P.beta := lt_of_le_of_ne hP.2.2.1 (Ne.symm hbz)
      have hcoef : 0 < P.beta / (1 + P.beta) := div_pos hbpos hb1
      nlinarith
  · -- (2b) Exact real part of pole-selection derivative (independent of R)
    intro t R Y l etaR etaI cR cI
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  · -- (2c) Exact conjunction equivalence η_i < 0 ∧ c_i > 0
    intro t etaI cI ht
    have h1mh : 0 < 1 - adaptKernelH P.tauA P.beta t := by
      unfold adaptKernelH
      have hexp_pos : 0 < Real.exp (-t * (1 + P.beta) / P.tauA) := Real.exp_pos _
      have hexp_le1 : Real.exp (-t * (1 + P.beta) / P.tauA) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hP.2.1)
      have hb_lt1 : P.beta / (1 + P.beta) < 1 := by rw [div_lt_one hb1]; linarith
      nlinarith [div_nonneg hP.2.2.1 (le_of_lt hb1)]
    have hexp_pos : 0 < Real.exp (-t / tauEff P) := Real.exp_pos _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, mul_pos h2 hexp_pos⟩
  · -- (3a) Exact B(t) ODE
    intro t
    unfold imagAdaptB
    have hlin : HasDerivAt (fun s => -s / tauEff P) (-1 / tauEff P) t := by
      simpa using (hasDerivAt_id t).neg.div_const (tauEff P)
    have hB := ((hlin.exp.sub_const 1).const_mul (P.Delta * P.beta)).div_const (1 + P.beta)
    exact hB.congr_deriv (by unfold tauEff; field_simp [hb1_ne, hta_ne]; ring)
  · -- (3b) B(0) = 0
    unfold imagAdaptB; simp
  · -- (3c) Pole evaluation of Eq. (16) -> Eqs. (21a-b)
    intro gamma cBar t R V A
    dsimp only
    constructor
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im]
      unfold rhsR_trans totalHetD
      field_simp [hpi_ne, htm_ne]
      ring
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im]
      unfold rhsV_trans
      field_simp [htm_ne]
      ring
  · -- (3d) Total heterogeneity lower bound & {R > 0} forward invariance
    intro gamma t V hgam ht
    have hD_eq : totalHetD P gamma t =
        dEff P + (P.Delta * P.beta / (1 + P.beta) + gamma) * Real.exp (-t / tauEff P) := by
      unfold totalHetD dEff imagAdaptB
      field_simp [hb1_ne]; ring
    have hexp_pos : 0 < Real.exp (-t / tauEff P) := Real.exp_pos _
    have hcoef_nn : 0 ≤ P.Delta * P.beta / (1 + P.beta) + gamma := by
      have h1 : 0 ≤ P.Delta * P.beta / (1 + P.beta) :=
        div_nonneg (mul_nonneg (le_of_lt hP.2.2.2) hP.2.2.1) (le_of_lt hb1)
      linarith
    have hge : dEff P ≤ totalHetD P gamma t := by
      rw [hD_eq]; nlinarith
    refine ⟨hge, ?_⟩
    unfold rhsR_trans
    have hd_pos : 0 < totalHetD P gamma t := lt_of_lt_of_le (dEff_pos hP) hge
    have h1 : 0 < totalHetD P gamma t / (Real.pi * P.tauM) :=
      div_pos hd_pos (mul_pos Real.pi_pos hP.1)
    have h2 : 0 < (totalHetD P gamma t / (Real.pi * P.tauM) + 2 * 0 * V) / P.tauM := by
      simpa using div_pos h1 hP.1
    exact h2
  · -- (3e) Exact 4D autonomous lift ODE for D(t)
    intro gamma t
    have hD_eq : totalHetD P gamma =
        fun s => dEff P + (P.Delta * P.beta / (1 + P.beta) + gamma) * Real.exp (-s / tauEff P) := by
      ext s; unfold totalHetD dEff imagAdaptB; field_simp [hb1_ne]; ring
    rw [hD_eq]
    have hlin : HasDerivAt (fun s => -s / tauEff P) (-1 / tauEff P) t := by
      simpa using (hasDerivAt_id t).neg.div_const (tauEff P)
    have hd := (hlin.exp.const_mul (P.Delta * P.beta / (1 + P.beta) + gamma)).const_add (dEff P)
    exact hd.congr_deriv (by unfold dEff tauEff; field_simp [hb1_ne, hta_ne]; ring)
  · -- (4a) Appendix A θ-neuron transformation
    intro theta I a hcos
    have hcos_id : 1 + Real.cos theta = 2 * Real.cos (theta / 2) ^ 2 := by
      have := Real.cos_two_mul (theta / 2)
      rw [show 2 * (theta / 2) = theta by ring] at this
      linarith
    have hsin_id : 1 - Real.cos theta = 2 * Real.sin (theta / 2) ^ 2 := by
      have := Real.cos_two_mul' (theta / 2)
      rw [show 2 * (theta / 2) = theta by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (theta / 2)
      linarith
    have h1pc_ne : 1 + Real.cos theta ≠ 0 := by
      rw [hcos_id]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hcos)
    constructor
    · rw [Real.tan_eq_sin_div_cos, hcos_id, hsin_id]
      field_simp [hcos]
      ring
    · have h1 : HasDerivAt (fun th : ℝ => th / 2) (1 / 2) theta := by
        simpa using (hasDerivAt_id theta).div_const 2
      have h2 := (Real.hasDerivAt_tan hcos).comp theta h1
      exact h2.congr_deriv (by rw [hcos_id]; field_simp [hcos])
  · -- (4b) Conformal Möbius map: unit disk -> open right half-plane & left inverse
    intro Z hZ
    have hnorm : Z.re ^ 2 + Z.im ^ 2 < 1 := by
      have h1 : Complex.normSq Z < 1 := by
        rw [← Complex.sq_norm]
        nlinarith [norm_nonneg Z]
      simpa [Complex.normSq_apply, sq] using h1
    have hden_ne : (1 : ℂ) + starRingEnd ℂ Z ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.one_re, Complex.conj_re, Complex.zero_re,
        Complex.add_im, Complex.one_im, Complex.conj_im, Complex.zero_im] at hre him
      nlinarith
    have hden_ns : 0 < Complex.normSq (1 + starRingEnd ℂ Z) := Complex.normSq_pos.mpr hden_ne
    have hre_pos : 0 < (mobiusZtoW Z).re := by
      unfold mobiusZtoW
      rw [Complex.div_re]
      have hnum : ((1 - starRingEnd ℂ Z).re * (1 + starRingEnd ℂ Z).re +
          (1 - starRingEnd ℂ Z).im * (1 + starRingEnd ℂ Z).im) = 1 - (Z.re ^ 2 + Z.im ^ 2) := by
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.conj_re,
          Complex.sub_im, Complex.add_im, Complex.one_im, Complex.conj_im]
        ring
      have hpos : 0 < (1 - starRingEnd ℂ Z).re * (1 + starRingEnd ℂ Z).re +
          (1 - starRingEnd ℂ Z).im * (1 + starRingEnd ℂ Z).im := by linarith
      have hd_eq : (1 - starRingEnd ℂ Z).re * (1 + starRingEnd ℂ Z).re /
          Complex.normSq (1 + starRingEnd ℂ Z) +
          (1 - starRingEnd ℂ Z).im * (1 + starRingEnd ℂ Z).im /
          Complex.normSq (1 + starRingEnd ℂ Z) =
          ((1 - starRingEnd ℂ Z).re * (1 + starRingEnd ℂ Z).re +
          (1 - starRingEnd ℂ Z).im * (1 + starRingEnd ℂ Z).im) /
          Complex.normSq (1 + starRingEnd ℂ Z) := by ring
      rw [hd_eq]
      exact div_pos hpos hden_ns
    refine ⟨hre_pos, ?_⟩
    unfold mobiusWtoZ mobiusZtoW
    rw [map_div₀, map_sub, map_add, map_one, Complex.conj_conj]
    have h1pZ : (1 : ℂ) + Z ≠ 0 := by
      intro h0
      have := congrArg (starRingEnd ℂ) h0
      rw [map_add, map_one, map_zero] at this
      exact hden_ne this
    field_simp [h1pZ]
    ring
  · -- (4c) Inverse Möbius map: open right half-plane -> unit disk & right inverse
    intro W hW
    have hden_ne : (1 : ℂ) + starRingEnd ℂ W ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.conj_re, Complex.zero_re] at hre
      linarith
    have hns_lt : Complex.normSq (mobiusWtoZ W) < 1 := by
      unfold mobiusWtoZ
      rw [map_div₀, div_lt_one (Complex.normSq_pos.mpr hden_ne)]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.conj_re, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.conj_im]
      nlinarith
    have hnorm_lt : ‖mobiusWtoZ W‖ < 1 := by
      have hsq : ‖mobiusWtoZ W‖ ^ 2 < 1 := by
        rw [Complex.sq_norm]; exact hns_lt
      nlinarith [norm_nonneg (mobiusWtoZ W)]
    refine ⟨hnorm_lt, ?_⟩
    unfold mobiusZtoW mobiusWtoZ
    rw [map_div₀, map_sub, map_add, map_one, Complex.conj_conj]
    have h1pW : (1 : ℂ) + W ≠ 0 := by
      intro h0
      have := congrArg (starRingEnd ℂ) h0
      rw [map_add, map_one, map_zero] at this
      exact hden_ne this
    field_simp [h1pW]
    ring
  · -- (5a) Verbatim Erratum 1a & 1b (repaired ODE vs L640 & L636 exact residuals)
    intro Atilde R t hAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Repaired A(t) solves Eq. (23) identically
      unfold A_repaired
      have hlin : HasDerivAt (fun s => -s / tauEff P) (-1 / tauEff P) t := by
        simpa using (hasDerivAt_id t).neg.div_const (tauEff P)
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul
        (P.beta * P.etaBar / (1 + P.beta))
      exact (h1.add hAt).congr_deriv (by unfold rhsA tauEff; field_simp [hb1_ne, hta_ne]; ring)
    · -- Repaired A(0) = Atilde 0
      unfold A_repaired; simp
    · -- Erratum 1a (L640) exact ODE residual = (1 - β) η̄ / τ_a
      unfold A_printed_L640
      exact (hAt.const_add (P.etaBar / (1 + P.beta))).congr_deriv
        (by unfold rhsA; field_simp [hb1_ne, hta_ne]; ring)
    · -- Erratum 1b (L636) exact ODE residual
      unfold A_printed_L636
      have hlin : HasDerivAt (fun s => -s * tauEff P) (-tauEff P) t :=
        ((hasDerivAt_id t).neg.mul_const (tauEff P)).congr_deriv (by ring)
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul P.etaBar).div_const
        (1 + P.beta)
      exact (h1.add hAt).congr_deriv
        (by unfold rhsA tauEff; field_simp [hb1_ne, hta_ne]; ring)
  · -- (5b) Fig. S1 concrete Erratum 1a residual
    unfold witnessFigS1_J20; norm_num
  · -- (5c) Fig. 4/6 concrete Erratum 1b decay-rate discrepancy
    unfold witnessFig4_YellowStar tauEff; norm_num

/-! ### Theorem 3: Steady States, Parametric Saddle-Node Curves & Cusp Invariance -/

private lemma cusp_kSN_props {beta Delta : ℝ} (hb : 0 ≤ beta) (hD : 0 < Delta) :
    0 < uCusp beta Delta ∧
    uCusp beta Delta ^ 2 = Real.sqrt 3 * Delta / (2 * (1 + beta)) ∧
    JCusp beta Delta = Real.pi * kSN_u beta Delta (uCusp beta Delta) ∧
    (∀ u : ℝ, 0 < u →
      kSN_u beta Delta (uCusp beta Delta) ≤ kSN_u beta Delta u ∧
      (kSN_u beta Delta u = kSN_u beta Delta (uCusp beta Delta) ↔ u = uCusp beta Delta)) := by
  have hb1 : 0 < 1 + beta := one_add_beta_pos hb
  have hb1_ne : 1 + beta ≠ 0 := ne_of_gt hb1
  have hpi : 0 < Real.pi := Real.pi_pos
  have huC_pos : 0 < uCusp beta Delta := by
    unfold uCusp
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hD) (by positivity))
  have huC_sq : uCusp beta Delta ^ 2 = Real.sqrt 3 * Delta / (2 * (1 + beta)) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hD)) (by positivity))
  have huC_pow4 : uCusp beta Delta ^ 4 = 3 * Delta ^ 2 / (4 * (1 + beta) ^ 2) := by
    calc uCusp beta Delta ^ 4 = (uCusp beta Delta ^ 2) ^ 2 := by ring
      _ = (Real.sqrt 3 * Delta / (2 * (1 + beta))) ^ 2 := by rw [huC_sq]
      _ = Real.sqrt 3 ^ 2 * Delta ^ 2 / (4 * (1 + beta) ^ 2) := by rw [div_pow]; ring
      _ = 3 * Delta ^ 2 / (4 * (1 + beta) ^ 2) := by rw [Real.sq_sqrt (by norm_num)]
  have hJC_pos : 0 < JCusp beta Delta := by
    unfold JCusp
    have h1 : 0 < Real.sqrt (Real.sqrt 27) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have h2 : 0 < Real.sqrt ((1 + beta) * Delta) := Real.sqrt_pos.mpr (mul_pos hb1 hD)
    have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    exact div_pos (by positivity) h1
  have hJC_eq_kSN : JCusp beta Delta = Real.pi * kSN_u beta Delta (uCusp beta Delta) := by
    have hR_pos : 0 < Real.pi * kSN_u beta Delta (uCusp beta Delta) := by
      unfold kSN_u; positivity
    have hpow4 : (JCusp beta Delta) ^ 4 =
        (Real.pi * kSN_u beta Delta (uCusp beta Delta)) ^ 4 := by
      have hLHS : (JCusp beta Delta) ^ 4 =
          1024 * Real.pi ^ 4 * (1 + beta) ^ 2 * Delta ^ 2 / 27 := by
        unfold JCusp
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqbD : Real.sqrt ((1 + beta) * Delta) ^ 2 = (1 + beta) * Delta :=
          Real.sq_sqrt (mul_nonneg (le_of_lt hb1) (le_of_lt hD))
        have hsq27 : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
        have hsq27_2 : Real.sqrt (Real.sqrt 27) ^ 2 = Real.sqrt 27 :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        have hsq27_4 : Real.sqrt (Real.sqrt 27) ^ 4 = 27 := by
          calc Real.sqrt (Real.sqrt 27) ^ 4 = (Real.sqrt (Real.sqrt 27) ^ 2) ^ 2 := by ring
            _ = Real.sqrt 27 ^ 2 := by rw [hsq27_2]
            _ = 27 := hsq27
        rw [div_pow, hsq27_4]
        have hnum : (4 * Real.sqrt 2 * Real.pi * Real.sqrt ((1 + beta) * Delta)) ^ 4 =
            256 * (Real.sqrt 2 ^ 2) ^ 2 * Real.pi ^ 4 *
              (Real.sqrt ((1 + beta) * Delta) ^ 2) ^ 2 := by ring
        rw [hnum, hsq2, hsqbD]
        ring
      have hRHS : (Real.pi * kSN_u beta Delta (uCusp beta Delta)) ^ 4 =
          1024 * Real.pi ^ 4 * (1 + beta) ^ 2 * Delta ^ 2 / 27 := by
        unfold kSN_u
        have hu_ne : uCusp beta Delta ≠ 0 := ne_of_gt huC_pos
        have hk : 2 * (1 + beta) * uCusp beta Delta +
            Delta ^ 2 / (2 * (1 + beta) * uCusp beta Delta ^ 3) =
            8 / 3 * (1 + beta) * uCusp beta Delta := by
          have h1 : Delta ^ 2 = 4 / 3 * (1 + beta) ^ 2 * uCusp beta Delta ^ 4 := by
            have := huC_pow4
            field_simp [hb1_ne] at this ⊢
            linarith
          rw [h1]
          field_simp [hb1_ne, hu_ne]
          ring
        rw [hk]
        calc (Real.pi * (8 / 3 * (1 + beta) * uCusp beta Delta)) ^ 4
            = (8 / 3) ^ 4 * Real.pi ^ 4 * (1 + beta) ^ 4 * uCusp beta Delta ^ 4 := by ring
          _ = (8 / 3) ^ 4 * Real.pi ^ 4 * (1 + beta) ^ 4 *
              (3 * Delta ^ 2 / (4 * (1 + beta) ^ 2)) := by rw [huC_pow4]
          _ = 1024 * Real.pi ^ 4 * (1 + beta) ^ 2 * Delta ^ 2 / 27 := by
              field_simp [hb1_ne]; ring
      rw [hLHS, hRHS]
    exact (pow_left_inj₀ (le_of_lt hJC_pos) (le_of_lt hR_pos) (by norm_num : 4 ≠ 0)).mp hpow4
  refine ⟨huC_pos, huC_sq, hJC_eq_kSN, ?_⟩
  intro u hu
  set uc := uCusp beta Delta
  have hD2 : Delta ^ 2 = 4 / 3 * (1 + beta) ^ 2 * uc ^ 4 := by
    have := huC_pow4; field_simp [hb1_ne] at this ⊢; linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have huc_ne : uc ≠ 0 := ne_of_gt huC_pos
  have hdiff : kSN_u beta Delta u - kSN_u beta Delta uc =
      2 * (1 + beta) / (3 * u ^ 3) * (3 * u ^ 4 - 4 * uc * u ^ 3 + uc ^ 4) := by
    unfold kSN_u
    rw [hD2]
    field_simp [hb1_ne, hu_ne, huc_ne]
    ring
  have hfac : 3 * u ^ 4 - 4 * uc * u ^ 3 + uc ^ 4 =
      (u - uc) ^ 2 * ((uc + u) ^ 2 + 2 * u ^ 2) := by ring
  rw [hfac] at hdiff
  have hpref : 0 < 2 * (1 + beta) / (3 * u ^ 3) := by positivity
  have hquad_pos : 0 < (uc + u) ^ 2 + 2 * u ^ 2 := by positivity
  constructor
  · have : 0 ≤ kSN_u beta Delta u - kSN_u beta Delta uc := by rw [hdiff]; positivity
    linarith
  · constructor
    · intro heq
      have h0 : 2 * (1 + beta) / (3 * u ^ 3) *
          ((u - uc) ^ 2 * ((uc + u) ^ 2 + 2 * u ^ 2)) = 0 := by linarith
      have hsq0 : (u - uc) ^ 2 = 0 := by
        have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpref)
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hquad_pos)
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro heq; rw [heq]

/-- Helper: global existence of a positive root `u > 0` of `eqResidualU P u = 0`. -/
private lemma eqResidualU_exists_root (P : QSFAFREParams) (hP : ParamsPos P) :
    ∃ u : ℝ, 0 < u ∧ eqResidualU P u = 0 := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hd_pos : 0 < dEff P := dEff_pos hP
  set k := kCoupling P
  set d := dEff P
  let uHi : ℝ := max 1 (|k| + |P.etaBar| + d ^ 2 + 2)
  have huHi1 : 1 ≤ uHi := le_max_left _ _
  have huHi2 : |k| + |P.etaBar| + d ^ 2 + 2 ≤ uHi := le_max_right _ _
  have huHi_pos : 0 < uHi := lt_of_lt_of_le zero_lt_one huHi1
  have hG_hi : 0 < eqResidualU P uHi := by
    unfold eqResidualU
    have h1 : d ^ 2 / (4 * uHi ^ 2) ≤ d ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ uHi ^ 2 := by nlinarith
      nlinarith [sq_nonneg d]
    have h2 : k * uHi ≤ |k| * uHi := by
      have := le_abs_self k; nlinarith
    have h3 : P.etaBar ≤ |P.etaBar| * uHi := by
      have := le_abs_self P.etaBar; nlinarith [abs_nonneg P.etaBar]
    have hu2_ge : d ^ 2 / (4 * uHi ^ 2) ≤ uHi ^ 2 := by
      have hle : d ^ 2 ≤ uHi := by linarith [abs_nonneg k, abs_nonneg P.etaBar]
      have hu1 : 1 ≤ uHi ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hbr_ge : uHi ^ 2 - d ^ 2 / (4 * uHi ^ 2) ≤
        (1 + P.beta) * (uHi ^ 2 - d ^ 2 / (4 * uHi ^ 2)) := by nlinarith [hP.2.2.1]
    have hbr2 : uHi ^ 2 - d ^ 2 ≤ uHi ^ 2 - d ^ 2 / (4 * uHi ^ 2) := by linarith
    have hd_le : d ^ 2 ≤ d ^ 2 * uHi := by nlinarith [sq_nonneg d]
    nlinarith
  let C : ℝ := |k| + |P.etaBar| + (1 + P.beta) + 1
  have hC_pos : 0 < C := by positivity
  let uLo : ℝ := min (1 / 2) (d / (2 * Real.sqrt ((1 + P.beta) * C) + 2))
  have huLo_pos : 0 < uLo := by
    apply lt_min (by norm_num)
    exact div_pos hd_pos (by positivity)
  have huLo_le : uLo ≤ uHi := le_trans (min_le_left _ _) (by linarith)
  have hG_lo : eqResidualU P uLo < 0 := by
    unfold eqResidualU
    have h1 : uLo ≤ 1 / 2 := min_le_left _ _
    have h2 : uLo ≤ d / (2 * Real.sqrt ((1 + P.beta) * C) + 2) := min_le_right _ _
    have h2' : 2 * uLo * (Real.sqrt ((1 + P.beta) * C) + 1) ≤ d := by
      have hden : 0 < 2 * Real.sqrt ((1 + P.beta) * C) + 2 := by positivity
      have := (le_div_iff₀ hden).mp h2
      linarith
    have hsq_le : 4 * uLo ^ 2 * ((1 + P.beta) * C) < d ^ 2 := by
      have hlt : 2 * uLo * Real.sqrt ((1 + P.beta) * C) < d := by linarith
      have hnn : 0 ≤ 2 * uLo * Real.sqrt ((1 + P.beta) * C) := by positivity
      have hsq : (2 * uLo * Real.sqrt ((1 + P.beta) * C)) ^ 2 < d ^ 2 :=
        sq_lt_sq' (by linarith) hlt
      have hr : (2 * uLo * Real.sqrt ((1 + P.beta) * C)) ^ 2 =
          4 * uLo ^ 2 * ((1 + P.beta) * C) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hterm : C < (1 + P.beta) * (d ^ 2 / (4 * uLo ^ 2)) := by
      have hden : 0 < 4 * uLo ^ 2 := by positivity
      rw [show (1 + P.beta) * (d ^ 2 / (4 * uLo ^ 2)) = (1 + P.beta) * d ^ 2 / (4 * uLo ^ 2) by ring]
      rw [lt_div_iff₀ hden]
      have h1b : 1 ≤ (1 + P.beta) ^ 2 := by nlinarith [hP.2.2.1]
      nlinarith [hsq_le, sq_nonneg d]
    have hup1 : (1 + P.beta) * uLo ^ 2 ≤ 1 + P.beta := by
      have : uLo ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hup2 : -k * uLo ≤ |k| := by
      have := neg_le_abs k; nlinarith [abs_nonneg k]
    have hup3 : -P.etaBar ≤ |P.etaBar| := neg_le_abs P.etaBar
    have hC_def : (1 + P.beta) + |k| + |P.etaBar| < C := by dsimp only [C]; linarith
    nlinarith
  have hcont : ContinuousOn (eqResidualU P) (Set.Icc uLo uHi) := by
    unfold eqResidualU
    intro x hx
    have hx_ne : 4 * x ^ 2 ≠ 0 := ne_of_gt (by have : 0 < x := lt_of_lt_of_le huLo_pos hx.1; positivity)
    fun_prop (disch := assumption)
  rcases intermediate_value_Icc huLo_le hcont ⟨le_of_lt hG_lo, le_of_lt hG_hi⟩ with ⟨u, ⟨hu_lo, _⟩, hu_eq⟩
  exact ⟨u, lt_of_lt_of_le huLo_pos hu_lo, hu_eq⟩

/-- Helper: strict monotonicity of `eqResidualU P` on `(0, ∞)` whenever `J ≤ JCusp`. -/
private lemma eqResidualU_strictMonoOn_le_cusp (P : QSFAFREParams) (hP : ParamsPos P)
    (hJle : P.J ≤ JCusp P.beta P.Delta) :
    StrictMonoOn (eqResidualU P) (Set.Ioi 0) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨_, _, hJC_eq_kSN, hkSN_min⟩ := cusp_kSN_props hP.2.2.1 hP.2.2.2
  have hk_le_uc : kCoupling P ≤ kSN_u P.beta P.Delta (uCusp P.beta P.Delta) := by
    unfold kCoupling
    rw [div_le_iff₀ hpi, mul_comm, ← hJC_eq_kSN]
    exact hJle
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (eqResidualU P)
      (kSN_u P.beta P.Delta x - kCoupling P) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    unfold eqResidualU
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => (dEff P) ^ 2 / (4 * y ^ 2))
        (-(dEff P) ^ 2 / (2 * x ^ 3)) x := by
      have hden : HasDerivAt (fun y : ℝ => 4 * y ^ 2) (8 * x) x :=
        (h1.const_mul 4).congr_deriv (by ring)
      have hq := (hasDerivAt_const x ((dEff P) ^ 2)).div hden (by positivity)
      exact hq.congr_deriv (by field_simp [hx_ne]; ring)
    have h3 : HasDerivAt (fun y : ℝ => kCoupling P * y) (kCoupling P) x :=
      ((hasDerivAt_id x).const_mul (kCoupling P)).congr_deriv (by ring)
    have hall := (((h1.sub h2).const_mul (1 + P.beta)).sub h3).sub_const P.etaBar
    exact hall.congr_deriv (by unfold kSN_u dEff; field_simp [hb1_ne, hx_ne]; ring)
  have hnn : ∀ z ∈ Set.Ioi (0 : ℝ), 0 ≤ kSN_u P.beta P.Delta z - kCoupling P := fun z hz => by
    linarith [(hkSN_min z hz).1, hk_le_uc]
  have hpos_ne : ∀ z ∈ Set.Ioi (0 : ℝ), z ≠ uCusp P.beta P.Delta →
      0 < kSN_u P.beta P.Delta z - kCoupling P := by
    intro z hz hzne
    have hge := (hkSN_min z hz).1
    have hne : kSN_u P.beta P.Delta z ≠ kSN_u P.beta P.Delta (uCusp P.beta P.Delta) :=
      fun heq => hzne ((hkSN_min z hz).2.mp heq)
    linarith [lt_of_le_of_ne hge (Ne.symm hne)]
  have hmono : MonotoneOn (eqResidualU P) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hderiv z (interior_subset hz)).deriv]; exact hnn z (interior_subset hz))
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hx hy (le_of_lt hxy)) ?_
  intro heq
  have hconst : ∀ z ∈ Set.Ioo x y, eqResidualU P z = eqResidualU P x := fun z hz =>
    le_antisymm (heq ▸ hmono (lt_trans hx hz.1) hy (le_of_lt hz.2))
      (hmono hx (lt_trans hx hz.1) (le_of_lt hz.1))
  let m1 := (x + y) / 2
  let m2 := (x + m1) / 2
  have hm1 : m1 ∈ Set.Ioo x y := ⟨by dsimp only [m1]; linarith, by dsimp only [m1]; linarith⟩
  have hm2 : m2 ∈ Set.Ioo x y := ⟨by dsimp only [m2, m1]; linarith, by dsimp only [m2, m1]; linarith⟩
  have hm12 : m1 ≠ m2 := by dsimp only [m1, m2]; linarith
  have hex : ∃ z ∈ Set.Ioo x y, z ≠ uCusp P.beta P.Delta := by
    by_cases h1 : m1 = uCusp P.beta P.Delta
    · exact ⟨m2, hm2, fun h2 => hm12 (h1.trans h2.symm)⟩
    · exact ⟨m1, hm1, h1⟩
  rcases hex with ⟨z, hz, hzne⟩
  have hz_pos : 0 < z := lt_trans hx hz.1
  have hder0 : HasDerivAt (eqResidualU P) 0 z := by
    have hloc : eqResidualU P =ᶠ[𝓝 z] fun _ => eqResidualU P x := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact hconst w hw
    exact (hasDerivAt_const z (eqResidualU P x)).congr_of_eventuallyEq hloc
  have hzero_d : kSN_u P.beta P.Delta z - kCoupling P = 0 := (hderiv z hz_pos).unique hder0
  linarith [hpos_ne z hz_pos hzne]

/-- Positivity, scaling, and strict monotonicity of the population f-I curve Eq. (26). -/
private lemma popFI_props (P : QSFAFREParams) (hP : ParamsPos P) :
    (∀ I : ℝ, 0 < popFI P.tauM P.beta P.Delta I ∧
      popFI P.tauM P.beta P.Delta I = popFI P.tauM 0 P.Delta I / Real.sqrt (1 + P.beta)) ∧
    (∀ I1 I2 : ℝ, I1 < I2 → popFI P.tauM P.beta P.Delta I1 < popFI P.tauM P.beta P.Delta I2) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have htm_ne : P.tauM ≠ 0 := ne_of_gt hP.1
  have hD_pos : 0 < P.Delta := hP.2.2.2
  have hsqb_pos : 0 < Real.sqrt (1 + P.beta) := Real.sqrt_pos.mpr hb1
  have hsqb_ne : Real.sqrt (1 + P.beta) ≠ 0 := ne_of_gt hsqb_pos
  have hdenom_pos : 0 < Real.sqrt (1 + P.beta) * Real.sqrt 2 * Real.pi * P.tauM :=
    mul_pos (mul_pos (mul_pos hsqb_pos (Real.sqrt_pos.mpr two_pos)) hpi) hP.1
  have habs_lt : ∀ I : ℝ, |I| < Real.sqrt (I ^ 2 + P.Delta ^ 2) := fun I => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg I) (lt_add_of_pos_right _ (sq_pos_of_pos hD_pos))
  constructor
  · intro I
    have hI_rad : 0 < I + Real.sqrt (I ^ 2 + P.Delta ^ 2) := by
      linarith [neg_abs_le I, habs_lt I]
    refine ⟨?_, ?_⟩
    · unfold popFI; exact div_pos (Real.sqrt_pos.mpr hI_rad) hdenom_pos
    · unfold popFI; simp only [add_zero, Real.sqrt_one, one_mul]
      field_simp [hsqb_ne, hpi_ne, htm_ne]
  · intro I1 I2 hlt
    unfold popFI
    apply div_lt_div_of_pos_right _ hdenom_pos
    have hrad1 : 0 ≤ I1 + Real.sqrt (I1 ^ 2 + P.Delta ^ 2) := by
      linarith [neg_abs_le I1, habs_lt I1]
    apply Real.sqrt_lt_sqrt hrad1
    have hs1 : 0 < Real.sqrt (I1 ^ 2 + P.Delta ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (I2 ^ 2 + P.Delta ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2) := by linarith
    have hdiff : Real.sqrt (I1 ^ 2 + P.Delta ^ 2) - Real.sqrt (I2 ^ 2 + P.Delta ^ 2) =
        (I1 - I2) * (I1 + I2) / (Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2)) := by
      have hne : Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2) ≠ 0 := ne_of_gt hden_pos
      have hsq1 : Real.sqrt (I1 ^ 2 + P.Delta ^ 2) ^ 2 = I1 ^ 2 + P.Delta ^ 2 := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (I2 ^ 2 + P.Delta ^ 2) ^ 2 = I2 ^ 2 + P.Delta ^ 2 := Real.sq_sqrt (by positivity)
      rw [eq_div_iff hne]
      calc (Real.sqrt (I1 ^ 2 + P.Delta ^ 2) - Real.sqrt (I2 ^ 2 + P.Delta ^ 2)) *
              (Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2))
          = Real.sqrt (I1 ^ 2 + P.Delta ^ 2) ^ 2 - Real.sqrt (I2 ^ 2 + P.Delta ^ 2) ^ 2 := by ring
        _ = (I1 ^ 2 + P.Delta ^ 2) - (I2 ^ 2 + P.Delta ^ 2) := by rw [hsq1, hsq2]
        _ = (I1 - I2) * (I1 + I2) := by ring
    have hbound : -(Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2)) < I1 + I2 := by
      linarith [neg_abs_le I1, neg_abs_le I2, habs_lt I1, habs_lt I2]
    have hquot : (I1 - I2) * (I1 + I2) /
        (Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2)) < I2 - I1 := by
      rw [div_lt_iff₀ hden_pos]
      have hmul : (I2 - I1) * (-(Real.sqrt (I1 ^ 2 + P.Delta ^ 2) + Real.sqrt (I2 ^ 2 + P.Delta ^ 2))) <
          (I2 - I1) * (I1 + I2) := mul_lt_mul_of_pos_left hbound (sub_pos.mpr hlt)
      linarith
    linarith [hdiff, hquot]

/-- Equivalence between Eq. (25) `R = popFI ...` and `eqResidualU P (π τ_m R) = 0`. -/
private lemma popFI_iff_eqResidualU (P : QSFAFREParams) (hP : ParamsPos P) :
    ∀ R : ℝ, 0 < R →
      (R = popFI P.tauM P.beta P.Delta (P.etaBar + P.J * P.tauM * R) ↔
        eqResidualU P (Real.pi * P.tauM * R) = 0) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have htm_ne : P.tauM ≠ 0 := ne_of_gt hP.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  intro R hR
  set u := Real.pi * P.tauM * R
  set I := P.etaBar + P.J * P.tauM * R
  have hu : 0 < u := mul_pos (mul_pos hpi hP.1) hR
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hI_rad : 0 < I + Real.sqrt (I ^ 2 + P.Delta ^ 2) := by
    have hsq : |I| < Real.sqrt (I ^ 2 + P.Delta ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg I) (lt_add_of_pos_right _ (sq_pos_of_pos hP.2.2.2))
    linarith [neg_abs_le I]
  have hpop_pos : 0 < popFI P.tauM P.beta P.Delta I := ((popFI_props P hP).1 I).1
  have hsq_eq : popFI P.tauM P.beta P.Delta I ^ 2 =
      (I + Real.sqrt (I ^ 2 + P.Delta ^ 2)) / (2 * (1 + P.beta) * (Real.pi * P.tauM) ^ 2) := by
    unfold popFI
    rw [div_pow, Real.sq_sqrt (le_of_lt hI_rad)]
    have hs1 : Real.sqrt (1 + P.beta) ^ 2 = 1 + P.beta := Real.sq_sqrt (le_of_lt hb1)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hb1_ne, hpi_ne, htm_ne]
    nlinarith [hs1, hs2]
  have hres_eq : eqResidualU P u = (1 + P.beta) * u ^ 2 - P.Delta ^ 2 / (4 * (1 + P.beta) * u ^ 2) - I := by
    unfold eqResidualU dEff kCoupling
    dsimp only [u, I]
    field_simp [hb1_ne, hpi_ne, htm_ne, ne_of_gt hR]
    ring
  constructor
  · intro hR_eq
    have hR2 : R ^ 2 = (I + Real.sqrt (I ^ 2 + P.Delta ^ 2)) /
        (2 * (1 + P.beta) * (Real.pi * P.tauM) ^ 2) := by
      rw [hR_eq]; exact hsq_eq
    have hx : (1 + P.beta) * u ^ 2 = (I + Real.sqrt (I ^ 2 + P.Delta ^ 2)) / 2 := by
      dsimp only [u]
      have h1 : (Real.pi * P.tauM * R) ^ 2 = (Real.pi * P.tauM) ^ 2 * R ^ 2 := by ring
      rw [h1, hR2]
      field_simp [hb1_ne, hpi_ne, htm_ne]
    have hquad : ((1 + P.beta) * u ^ 2) ^ 2 - I * ((1 + P.beta) * u ^ 2) - P.Delta ^ 2 / 4 = 0 := by
      rw [hx]
      have hs : Real.sqrt (I ^ 2 + P.Delta ^ 2) ^ 2 = I ^ 2 + P.Delta ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [hs]
    rw [hres_eq]
    field_simp [hb1_ne, hu_ne]
    nlinarith [hquad]
  · intro hres
    rw [hres_eq] at hres
    have hquad : ((1 + P.beta) * u ^ 2) ^ 2 - I * ((1 + P.beta) * u ^ 2) - P.Delta ^ 2 / 4 = 0 := by
      have hden : 4 * (1 + P.beta) * u ^ 2 ≠ 0 := by positivity
      have := (div_eq_iff hden).mp (show P.Delta ^ 2 / (4 * (1 + P.beta) * u ^ 2) =
          (1 + P.beta) * u ^ 2 - I by linarith)
      nlinarith
    have hdisc : (2 * ((1 + P.beta) * u ^ 2) - I) ^ 2 = I ^ 2 + P.Delta ^ 2 := by linarith
    have h2x_ge : 0 < 2 * ((1 + P.beta) * u ^ 2) - I := by
      have h1 : 0 < (1 + P.beta) * u ^ 2 := by positivity
      nlinarith [hquad, sq_pos_of_pos hP.2.2.2]
    have hrt : 2 * ((1 + P.beta) * u ^ 2) - I = Real.sqrt (I ^ 2 + P.Delta ^ 2) := by
      rw [← Real.sqrt_sq (le_of_lt h2x_ge), hdisc]
    have hR2 : R ^ 2 = popFI P.tauM P.beta P.Delta I ^ 2 := by
      rw [hsq_eq]
      have hu2 : (1 + P.beta) * u ^ 2 = (I + Real.sqrt (I ^ 2 + P.Delta ^ 2)) / 2 := by
        linarith [hrt]
      have h1 : (Real.pi * P.tauM) ^ 2 * R ^ 2 = u ^ 2 := by dsimp only [u]; ring
      have h2 : (1 + P.beta) * ((Real.pi * P.tauM) ^ 2 * R ^ 2) =
          (I + Real.sqrt (I ^ 2 + P.Delta ^ 2)) / 2 := by rw [h1]; exact hu2
      field_simp [hb1_ne, hpi_ne, htm_ne]
      linarith [h2]
    have hsub : (R - popFI P.tauM P.beta P.Delta I) * (R + popFI P.tauM P.beta P.Delta I) = 0 := by
      linarith [hR2]
    have hsum_ne : R + popFI P.tauM P.beta P.Delta I ≠ 0 := by linarith [hR, hpop_pos]
    linarith [(mul_eq_zero.mp hsub).resolve_right hsum_ne]

/-- **Theorem 3 (Steady States, Saddle-Node Boundaries & Adaptation-Invariant Cusp, Eqs. 25–26, L745)**:
    1. Exact equivalence between positive 3D equilibria `(R^*, V^*, A^*)` of Eqs. (23, 24a–b),
       the scalar fixed-point equation Eq. (25) `R^* = Φ(η̄ + J τ_m R^*)`, and `eqResidualU P (π τ_m R^*) = 0`.
    2. Strict positivity, strict monotonicity, and exact `(1 + β)^{-1/2}` scaling of Eq. (26) `Φ(I)`.
    3. Global existence of at least one positive equilibrium for ALL `(η̄, J) ∈ ℝ²`.
    4. Exact verification of Footnote L745–749 parametric Saddle-Node boundaries `(η̄_SN, J_SN)`
       where simultaneously `G(u) = 0`, `G'(u) = 0`, and `charC3 = 0` (`det J₃ = 0`).
    5. Exact **Cusp Theorem & β-Invariance**: `η̄_SN(R) ≤ η̄_cusp = -√3 Δ` (strictly independent of `β`)
       and `J_cusp = (4√2 π / 3^{3/4}) √((1 + β) Δ) ≤ J_SN(R)` with unique attainment at `u_cusp`,
       plus **global uniqueness** of the positive equilibrium whenever `J ≤ J_cusp`. -/
theorem solution_steady_states_saddle_node_and_cusp_invariance
    (P : QSFAFREParams) (hP : ParamsPos P) :
    -- (1) Exact 3D equilibrium <-> Eq. (25) <-> eqResidualU = 0
    (∀ R V A : ℝ, IsPositiveEq P R V A ↔
      0 < R ∧
      V = -P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R) ∧
      A = P.beta * (P.etaBar + P.J * P.tauM * R) / (1 + P.beta) ∧
      R = popFI P.tauM P.beta P.Delta (P.etaBar + P.J * P.tauM * R)) ∧
    (∀ R : ℝ, 0 < R →
      (R = popFI P.tauM P.beta P.Delta (P.etaBar + P.J * P.tauM * R) ↔
        eqResidualU P (Real.pi * P.tauM * R) = 0)) ∧
    -- (2) Population f-I curve Eq. (26) positivity, strict monotonicity & scaling
    (∀ I : ℝ, 0 < popFI P.tauM P.beta P.Delta I ∧
      popFI P.tauM P.beta P.Delta I = popFI P.tauM 0 P.Delta I / Real.sqrt (1 + P.beta)) ∧
    (∀ I1 I2 : ℝ, I1 < I2 → popFI P.tauM P.beta P.Delta I1 < popFI P.tauM P.beta P.Delta I2) ∧
    -- (3) Global existence of at least one positive equilibrium
    (∃ R V A : ℝ, IsPositiveEq P R V A) ∧
    -- (4) Exact Footnote L745-749 parametric Saddle-Node conditions
    (∀ R : ℝ, 0 < R →
      let Psn : QSFAFREParams := { P with etaBar := etaSN P.tauM P.beta P.Delta R,
                                          J := JSN P.tauM P.beta P.Delta R }
      let u := Real.pi * P.tauM * R
      eqResidualU Psn u = 0 ∧
      HasDerivAt (eqResidualU Psn) 0 u ∧
      charC3 Psn u = 0 ∧
      kCoupling Psn = kSN_u P.beta P.Delta u) ∧
    -- (5) Exact Cusp bounds, unique attainment, β-invariance & global uniqueness for J ≤ J_cusp
    (∀ R : ℝ, 0 < R →
      etaSN P.tauM P.beta P.Delta R ≤ etaCusp P.Delta ∧
      JCusp P.beta P.Delta ≤ JSN P.tauM P.beta P.Delta R ∧
      (etaSN P.tauM P.beta P.Delta R = etaCusp P.Delta ↔
        Real.pi * P.tauM * R = uCusp P.beta P.Delta) ∧
      (JSN P.tauM P.beta P.Delta R = JCusp P.beta P.Delta ↔
        Real.pi * P.tauM * R = uCusp P.beta P.Delta)) ∧
    JCusp P.beta P.Delta = Real.sqrt (1 + P.beta) * JCusp 0 P.Delta ∧
    (P.J ≤ JCusp P.beta P.Delta →
      ∀ R1 V1 A1 R2 V2 A2 : ℝ, IsPositiveEq P R1 V1 A1 → IsPositiveEq P R2 V2 A2 →
        R1 = R2 ∧ V1 = V2 ∧ A1 = A2) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have htm_ne : P.tauM ≠ 0 := ne_of_gt hP.1
  have hta_ne : P.tauA ≠ 0 := ne_of_gt hP.2.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  -- Core equivalence helper: `R = popFI ... I ↔ eqResidualU ... = 0`
  have hpop_iff := popFI_iff_eqResidualU P hP
  -- Core equivalence: `IsPositiveEq P R V A` <-> closed-form `(V, A)` + Eq. (25)
  have hEq_iff : ∀ R V A : ℝ, IsPositiveEq P R V A ↔
      0 < R ∧
      V = -P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R) ∧
      A = P.beta * (P.etaBar + P.J * P.tauM * R) / (1 + P.beta) ∧
      R = popFI P.tauM P.beta P.Delta (P.etaBar + P.J * P.tauM * R) := by
    intro R V A
    constructor
    · rintro ⟨hR, h1, h2, h3⟩
      have hR_ne : R ≠ 0 := ne_of_gt hR
      have hV : V = -P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R) := by
        unfold rhsR at h1
        have h1' : P.Delta / (Real.pi * P.tauM * (1 + P.beta)) + 2 * R * V = 0 :=
          (div_eq_zero_iff.mp h1).resolve_right htm_ne
        field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne] at h1' ⊢
        linarith
      have hA : A = P.beta * (P.etaBar + P.J * P.tauM * R) / (1 + P.beta) := by
        unfold rhsA at h3
        have h3' : -(1 + P.beta) * A + P.beta * (P.etaBar + P.J * P.tauM * R) = 0 :=
          (div_eq_zero_iff.mp h3).resolve_right hta_ne
        field_simp [hb1_ne]
        linarith
      have hV_eq : rhsV P R (-P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R))
          (P.beta * (P.etaBar + P.J * P.tauM * R) / (1 + P.beta)) =
          -eqResidualU P (Real.pi * P.tauM * R) / ((1 + P.beta) * P.tauM) := by
        unfold rhsV eqResidualU dEff kCoupling
        field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne]
        ring
      have hres : eqResidualU P (Real.pi * P.tauM * R) = 0 := by
        rw [hV, hA, hV_eq] at h2
        have h1 : -eqResidualU P (Real.pi * P.tauM * R) = 0 :=
          (div_eq_zero_iff.mp h2).resolve_right (mul_ne_zero hb1_ne htm_ne)
        linarith
      exact ⟨hR, hV, hA, (hpop_iff R hR).mpr hres⟩
    · rintro ⟨hR, hV, hA, hR_pop⟩
      have hR_ne : R ≠ 0 := ne_of_gt hR
      have hres : eqResidualU P (Real.pi * P.tauM * R) = 0 := (hpop_iff R hR).mp hR_pop
      refine ⟨hR, ?_, ?_, ?_⟩
      · unfold rhsR; rw [hV]; field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne]; ring
      · have hV_eq : rhsV P R (-P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R))
            (P.beta * (P.etaBar + P.J * P.tauM * R) / (1 + P.beta)) =
            -eqResidualU P (Real.pi * P.tauM * R) / ((1 + P.beta) * P.tauM) := by
          unfold rhsV eqResidualU dEff kCoupling
          field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne]
          ring
        rw [hV, hA, hV_eq, hres]; simp
      · unfold rhsA; rw [hA]; field_simp [hb1_ne, hta_ne]; ring
  -- Cusp algebra helper via `cusp_kSN_props`
  obtain ⟨huC_pos, huC_sq, hJC_eq_kSN, hkSN_min⟩ := cusp_kSN_props hP.2.2.1 hP.2.2.2
  refine ⟨hEq_iff, hpop_iff, (popFI_props P hP).1, (popFI_props P hP).2, ?_, ?_, ?_, ?_, ?_⟩
  · -- (3) Global existence of at least one positive equilibrium via IVT on `eqResidualU`
    obtain ⟨u, hu_pos, hu_eq⟩ := eqResidualU_exists_root P hP
    let R := u / (Real.pi * P.tauM)
    have hR_pos : 0 < R := div_pos hu_pos (mul_pos hpi hP.1)
    have hpiR : Real.pi * P.tauM * R = u := by dsimp only [R]; field_simp [hpi_ne, htm_ne]
    rw [← hpiR] at hu_eq
    refine ⟨R, -P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R),
      P.beta * (P.etaBar + P.J * P.tauM * R) / (1 + P.beta), ?_⟩
    exact (hEq_iff _ _ _).mpr ⟨hR_pos, rfl, rfl, (hpop_iff R hR_pos).mpr hu_eq⟩
  · -- (4) Exact Footnote L745-749 parametric Saddle-Node conditions
    intro R hR
    let Psn : QSFAFREParams := { P with etaBar := etaSN P.tauM P.beta P.Delta R, J := JSN P.tauM P.beta P.Delta R }
    set u := Real.pi * P.tauM * R
    have hu_pos : 0 < u := mul_pos (mul_pos hpi hP.1) hR
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hk_eq : kCoupling Psn = kSN_u P.beta P.Delta u := by
      dsimp only [Psn]
      unfold kCoupling JSN kSN_u
      dsimp only [u]
      field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne]
    refine ⟨?_, ?_, ?_, hk_eq⟩
    · unfold eqResidualU
      rw [hk_eq]
      dsimp only [Psn]
      unfold etaSN dEff kSN_u
      dsimp only [u]
      field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne]
      ring
    · unfold eqResidualU
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u :=
        (hasDerivAt_pow 2 u).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => (dEff Psn) ^ 2 / (4 * x ^ 2))
          (-(dEff Psn) ^ 2 / (2 * u ^ 3)) u := by
        have hden : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * u) u :=
          (h1.const_mul 4).congr_deriv (by ring)
        have hq := (hasDerivAt_const u ((dEff Psn) ^ 2)).div hden (by positivity)
        exact hq.congr_deriv (by field_simp [hu_ne]; ring)
      have h3 : HasDerivAt (fun x : ℝ => kCoupling Psn * x) (kSN_u P.beta P.Delta u) u := by
        rw [hk_eq]
        exact ((hasDerivAt_id u).const_mul (kSN_u P.beta P.Delta u)).congr_deriv (by ring)
      have hall := (((h1.sub h2).const_mul (1 + Psn.beta)).sub h3).sub_const Psn.etaBar
      exact hall.congr_deriv (by dsimp only [Psn]; unfold kSN_u dEff; field_simp [hb1_ne, hu_ne]; ring)
    · unfold charC3
      rw [hk_eq]
      dsimp only [Psn]
      unfold kSN_u dEff
      field_simp [hb1_ne, hu_ne]
      ring
  · -- (5a) Exact Cusp bounds & unique attainment
    intro R hR
    set u := Real.pi * P.tauM * R
    have hu_pos : 0 < u := mul_pos (mul_pos hpi hP.1) hR
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hJ_eq : JSN P.tauM P.beta P.Delta R = Real.pi * kSN_u P.beta P.Delta u := by
      unfold JSN kSN_u; dsimp only [u]; field_simp [hpi_ne, htm_ne, hb1_ne, hR_ne]
    obtain ⟨hk_le, hk_iff⟩ := hkSN_min u hu_pos
    have heta_diff : etaCusp P.Delta - etaSN P.tauM P.beta P.Delta R =
        (1 + P.beta) / u ^ 2 * (u ^ 2 - uCusp P.beta P.Delta ^ 2) ^ 2 := by
      unfold etaCusp etaSN
      rw [huC_sq]
      dsimp only [u]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hb1_ne, hpi_ne, htm_ne, hR_ne]
      nlinarith [hsq3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 0 ≤ etaCusp P.Delta - etaSN P.tauM P.beta P.Delta R := by
        rw [heta_diff]; positivity
      linarith
    · rw [hJ_eq, hJC_eq_kSN]
      exact mul_le_mul_of_nonneg_left hk_le (le_of_lt hpi)
    · constructor
      · intro heq
        have h0 : (1 + P.beta) / u ^ 2 * (u ^ 2 - uCusp P.beta P.Delta ^ 2) ^ 2 = 0 := by linarith
        have hsq0 : u ^ 2 - uCusp P.beta P.Delta ^ 2 = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt (by positivity)))
        nlinarith [hu_pos, huC_pos]
      · intro heq
        have : etaCusp P.Delta - etaSN P.tauM P.beta P.Delta R = 0 := by
          rw [heta_diff, heq, sub_self, zero_pow two_ne_zero, mul_zero]
        linarith
    · rw [hJ_eq, hJC_eq_kSN]
      constructor
      · intro heq
        exact hk_iff.mp (mul_left_cancel₀ hpi_ne heq)
      · intro heq; rw [heq]
  · -- (5b) Cusp J scaling law
    unfold JCusp
    rw [Real.sqrt_mul (le_of_lt hb1)]
    simp only [add_zero, one_mul]
    ring
  · -- (5c) Global uniqueness of positive equilibrium whenever J ≤ J_cusp
    intro hJle R1 V1 A1 R2 V2 A2 hE1 hE2
    obtain ⟨hR1, hV1, hA1, hpop1⟩ := (hEq_iff R1 V1 A1).mp hE1
    obtain ⟨hR2, hV2, hA2, hpop2⟩ := (hEq_iff R2 V2 A2).mp hE2
    have hres1 : eqResidualU P (Real.pi * P.tauM * R1) = 0 := (hpop_iff R1 hR1).mp hpop1
    have hres2 : eqResidualU P (Real.pi * P.tauM * R2) = 0 := (hpop_iff R2 hR2).mp hpop2
    have hG_strict := eqResidualU_strictMonoOn_le_cusp P hP hJle
    have hu1_pos : 0 < Real.pi * P.tauM * R1 := mul_pos (mul_pos hpi hP.1) hR1
    have hu2_pos : 0 < Real.pi * P.tauM * R2 := mul_pos (mul_pos hpi hP.1) hR2
    have hu_eq : Real.pi * P.tauM * R1 = Real.pi * P.tauM * R2 :=
      hG_strict.injOn hu1_pos hu2_pos (hres1.trans hres2.symm)
    have hR_eq : R1 = R2 := mul_left_cancel₀ (mul_ne_zero hpi_ne htm_ne) hu_eq
    refine ⟨hR_eq, ?_, ?_⟩
    · rw [hV1, hV2, hR_eq]
    · rw [hA1, hA2, hR_eq]

/-! ### Theorem 4: Weighted-Dulac Global Volume Contraction & β = 0 Global Oscillation Exclusion -/

/-- **Theorem 4 (Weighted-Dulac Global Volume Contraction & Global Non-Existence of Oscillations at `β = 0`)**:
    1. Exact phase-space divergence identity `∇ · F = 2 (rhsR / R) - 2 Δ / (π τ_m² (1 + β) R) - (1 + β) / τ_a`.
    2. Global **3D weighted-Dulac negativity** `∇ · (R⁻² F) < 0` EVERYWHERE on `{R > 0}`,
       ruling out any volume-preserving region or positive-measure invariant 3-torus.
    3. Exact trajectory logarithmic-derivative identity `div3 = 2 d/dt(ln R) - 2 Δ / (π τ_m² (1 + β) R) - (1 + β) / τ_a`
       (proving the period-averaged Lyapunov-exponent sum is strictly `< -(1 + β) / τ_a` along
       any periodic orbit, and `< -(1 + β) / τ_a` at every positive equilibrium).
    4. Exact **2D Bendixson–Dulac exclusion at `β = 0`**: `∇ · (R⁻² F_{2D}) = -2 Δ / (π τ_m² R³) < 0`
       everywhere on `{R > 0}`, plus universal linear asymptotic stability of every `β = 0`
       equilibrium with `charC3 > 0` (proving adaptation `β > 0` is strictly necessary for oscillations). -/
theorem solution_dulac_volume_contraction_and_no_adaptation_global_exclusion
    (P : QSFAFREParams) (hP : ParamsPos P) :
    -- (1) Exact 3D divergence identity
    (∀ R V : ℝ, R ≠ 0 →
      div3 P V = 2 * rhsR P R V / R -
        2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) - (1 + P.beta) / P.tauA) ∧
    -- (2) Global 3D weighted-Dulac negativity on {R > 0}
    (∀ R V : ℝ, 0 < R →
      weightedDulacDiv3 P R V =
        -R ^ (-2 : ℤ) * (2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) +
          (1 + P.beta) / P.tauA) ∧
      weightedDulacDiv3 P R V < 0) ∧
    -- (3) Equilibrium trace bound & trajectory d/dt(ln R) identity
    (∀ R V A : ℝ, IsPositiveEq P R V A →
      div3 P V = -(1 + P.beta) / P.tauA -
        2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) ∧
      div3 P V < -(1 + P.beta) / P.tauA) ∧
    (∀ (R V : ℝ → ℝ) (t : ℝ), 0 < R t → HasDerivAt R (rhsR P (R t) (V t)) t →
      HasDerivAt (fun s => Real.log (R s)) (rhsR P (R t) (V t) / R t) t ∧
      div3 P (V t) = 2 * (rhsR P (R t) (V t) / R t) -
        2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R t) - (1 + P.beta) / P.tauA) ∧
    -- (4) Exact 2D Bendixson-Dulac negativity at β = 0 & universal stability for charC3 > 0
    (∀ R V : ℝ, 0 < R →
      weightedDulacDiv2_noAdapt P R V = -2 * P.Delta / (Real.pi * P.tauM ^ 2 * R ^ 3) ∧
      weightedDulacDiv2_noAdapt P R V < 0) ∧
    (∀ u : ℝ, 0 < u →
      let P0 : QSFAFREParams := { P with beta := 0 }
      0 < charC3 P0 u →
      0 < charC1 P0 u ∧ 0 < routhH2 P0 u ∧
      (∀ z : ℂ, z ^ 3 + (charC1 P0 u : ℂ) * z ^ 2 + (charC2 P0 u : ℂ) * z + (charC3 P0 u : ℂ) = 0 →
        z.re < 0)) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have htm_ne : P.tauM ≠ 0 := ne_of_gt hP.1
  have hta_ne : P.tauA ≠ 0 := ne_of_gt hP.2.1
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hdiv_id : ∀ R V : ℝ, R ≠ 0 →
      div3 P V = 2 * rhsR P R V / R -
        2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) - (1 + P.beta) / P.tauA := by
    intro R V hR
    unfold div3 rhsR
    field_simp [hpi_ne, htm_ne, hb1_ne, hta_ne, hR]
    ring
  refine ⟨hdiv_id, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Weighted Dulac negativity
    intro R V hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hEq : weightedDulacDiv3 P R V =
        -R ^ (-2 : ℤ) * (2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) +
          (1 + P.beta) / P.tauA) := by
      unfold weightedDulacDiv3
      rw [hdiv_id R V hR_ne]
      ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have htm_pos : 0 < P.tauM := hP.1
    have hta_pos : 0 < P.tauA := hP.2.1
    have hD_pos : 0 < P.Delta := hP.2.2.2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 : 0 < R ^ (-2 : ℤ) := zpow_pos hR (-2)
    have h2 : 0 < 2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) +
        (1 + P.beta) / P.tauA := by positivity
    nlinarith
  · -- (3a) Equilibrium trace bound
    intro R V A ⟨hR, h1, _, _⟩
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have htm_pos : 0 < P.tauM := hP.1
    have hD_pos : 0 < P.Delta := hP.2.2.2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have htr : div3 P V = -(1 + P.beta) / P.tauA -
        2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) := by
      rw [hdiv_id R V hR_ne, h1]; ring
    refine ⟨htr, ?_⟩
    have hpos : 0 < 2 * P.Delta / (Real.pi * P.tauM ^ 2 * (1 + P.beta) * R) := by positivity
    linarith
  · -- (3b) Trajectory d/dt(ln R) identity
    intro R V t hR hderiv
    exact ⟨hderiv.log (ne_of_gt hR), by rw [hdiv_id (R t) (V t) (ne_of_gt hR)]; ring⟩
  · -- (4a) 2D Bendixson-Dulac negativity at β = 0
    intro R V hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hEq : weightedDulacDiv2_noAdapt P R V =
        -2 * P.Delta / (Real.pi * P.tauM ^ 2 * R ^ 3) := by
      unfold weightedDulacDiv2_noAdapt rhsR
      rw [zpow_neg, zpow_ofNat]
      field_simp [hpi_ne, htm_ne, hR_ne]
      ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    exact div_neg_of_neg_of_pos (by linarith [hP.2.2.2]) (by positivity)
  · -- (4b) Universal stability at β = 0 whenever charC3 > 0
    intro u hu
    dsimp only
    set P0 : QSFAFREParams := { P with beta := 0 }
    have hP0 : ParamsPos P0 := ⟨hP.1, hP.2.1, le_refl 0, hP.2.2.2⟩
    intro hc3
    have hc1 : 0 < charC1 P0 u := by
      unfold charC1
      exact add_pos (div_pos (mul_pos two_pos (dEff_pos hP0)) hu) (pEff_pos hP0)
    have hd0 : 0 < dEff P0 := dEff_pos hP0
    have hp0 : 0 < pEff P0 := pEff_pos hP0
    have hH2_id : routhH2 P0 u =
        (2 * dEff P0 / u) * ((dEff P0 / u) ^ 2 + 4 * u ^ 2 - 2 * kCoupling P0 * u) +
        (2 * dEff P0 / u) * (2 * dEff P0 * pEff P0 / u + pEff P0 ^ 2) := by
      unfold routhH2 charC1 charC2 charC3
      change (2 * dEff P0 / u + pEff P0) *
          ((dEff P0 / u) ^ 2 + 4 * u ^ 2 + 2 * dEff P0 * pEff P0 / u - 2 * kCoupling P0 * u) -
          pEff P0 * ((dEff P0 / u) ^ 2 + 4 * u ^ 2 - 2 * kCoupling P0 * u / (1 + 0)) = _
      ring
    have hbr_pos : 0 < (dEff P0 / u) ^ 2 + 4 * u ^ 2 - 2 * kCoupling P0 * u := by
      unfold charC3 at hc3
      have hc3' : 0 < pEff P0 * ((dEff P0 / u) ^ 2 + 4 * u ^ 2 - 2 * kCoupling P0 * u) := by
        simpa [P0] using hc3
      exact pos_of_mul_pos_right hc3' (le_of_lt hp0)
    have hH2 : 0 < routhH2 P0 u := by
      rw [hH2_id]
      have h1 : 0 < 2 * dEff P0 / u := by positivity
      have h2 : 0 < 2 * dEff P0 * pEff P0 / u + pEff P0 ^ 2 := by positivity
      nlinarith
    refine ⟨hc1, hH2, ?_⟩
    intro z hz
    exact cubic_rh_sufficiency hc1 hc3 hH2 hz

/-! ### Theorem 5: 3×3 Jacobian, Cubic Routh–Hurwitz, Closed-Form Hopf Curve & Asymptote -/

/-- **Theorem 5 (Exact 3×3 Jacobian, Cubic Routh–Hurwitz, Closed-Form Hopf Curve & Asymptote)**:
    1. Exact cubic characteristic polynomial `det(z I - M) = z³ + c₁ z² + c₂ z + c₃` of the
       dimensionless 3×3 Jacobian `jac3Dimless P u`, with `c₁ > 0` always and
       `c₃ > 0 ↔ k < k_SN(u)`, `c₃ = 0 ↔ k = k_SN(u)`.
    2. Complete Cubic Routh–Hurwitz theorem: sufficiency (`H₂ > 0 ∧ c₃ > 0 → ∀ z, Re(z) < 0`),
       exact Hopf purely-imaginary factorization (`H₂ = 0 ∧ c₂ = ω² > 0 → (z+c₁)(z²+ω²) = 0`),
       and Hopf instability (`c₃ > 0 ∧ H₂ < 0 → ∃ z, Re(z) > 0`).
    3. Exact Routh–Hurwitz Hopf discriminant factorization proving `H₂ = 0 ↔ k = k_H(u)` and
       `c₂|_{k=k_H} = hopfOmegaSq P u`.
    4. **Exact Horizontal Asymptote Theorem** (`β > 0`): `J_H(u) → J_H^∞ = 4 π Δ τ_a / (β (1 + β) τ_m)`
       as `u → ∞` (approached strictly from below for large `u`), strictly decreasing in `β`! -/
theorem solution_jacobian_routh_hurwitz_and_exact_hopf_curve
    (P : QSFAFREParams) (hP : ParamsPos P) :
    -- (1) Exact 3×3 characteristic polynomial & sign of c1, c3
    (∀ u : ℝ, 0 < u → ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jac3Dimless P u).map Complex.ofReal) =
        z ^ 3 + (charC1 P u : ℂ) * z ^ 2 + (charC2 P u : ℂ) * z + (charC3 P u : ℂ)) ∧
    (∀ u : ℝ, 0 < u →
      0 < charC1 P u ∧
      (0 < charC3 P u ↔ kCoupling P < kSN_u P.beta P.Delta u) ∧
      (charC3 P u = 0 ↔ kCoupling P = kSN_u P.beta P.Delta u)) ∧
    -- (2) Complete Cubic Routh-Hurwitz stability, Hopf factorization & instability
    (∀ u : ℝ, 0 < u → 0 < charC3 P u → 0 < routhH2 P u →
      ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jac3Dimless P u).map Complex.ofReal) = 0 →
        z.re < 0) ∧
    (∀ u : ℝ, 0 < u → 0 < charC3 P u → routhH2 P u < 0 →
      ∃ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jac3Dimless P u).map Complex.ofReal) = 0 ∧
        0 < z.re) ∧
    (∀ u : ℝ, 0 < u → routhH2 P u = 0 → 0 < charC2 P u →
      let ω := Real.sqrt (charC2 P u)
      Matrix.det ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (jac3Dimless P u).map Complex.ofReal) = 0 ∧
      Matrix.det ((-Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (jac3Dimless P u).map Complex.ofReal) = 0 ∧
      Matrix.det ((-(charC1 P u : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (jac3Dimless P u).map Complex.ofReal) = 0) ∧
    -- (3) Exact H2 factorization, closed-form Hopf curve & Hopf frequency squared
    (∀ u : ℝ, 0 < u →
      routhH2 P u =
        (2 * dEff P / u) * ((dEff P / u + pEff P) ^ 2 + 4 * u ^ 2) -
        2 * kCoupling P * u * (2 * dEff P / u + P.beta * pEff P / (1 + P.beta)) ∧
      (0 < routhH2 P u ↔ kCoupling P < kHopf_u P u) ∧
      (routhH2 P u = 0 ↔ kCoupling P = kHopf_u P u) ∧
      charC2 { P with J := JHopf_u P u } u = hopfOmegaSq P u) ∧
    -- (4) Exact horizontal asymptote J_H(u) -> J_H^∞ from below & strict monotonicity in β
    (0 < P.beta →
      Tendsto (JHopf_u P) atTop (nhds (JHopfAsymp P)) ∧
      (∀ u : ℝ, 0 < u →
        JHopfAsymp P - JHopf_u P u =
          Real.pi * dEff P * (1 + P.beta) *
            (8 * dEff P * (1 + P.beta) * u ^ 3 - P.beta * pEff P * (dEff P + pEff P * u) ^ 2) /
            (P.beta * pEff P * u ^ 3 * (2 * dEff P * (1 + P.beta) + P.beta * pEff P * u))) ∧
      (∃ U : ℝ, ∀ u : ℝ, U < u → JHopf_u P u < JHopfAsymp P)) ∧
    (∀ b1 b2 : ℝ, 0 < b1 → b1 < b2 →
      JHopfAsymp { P with beta := b2 } < JHopfAsymp { P with beta := b1 }) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have hd_pos : 0 < dEff P := dEff_pos hP
  have hp_pos : 0 < pEff P := pEff_pos hP
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hchar : ∀ u : ℝ, 0 < u → ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jac3Dimless P u).map Complex.ofReal) =
        z ^ 3 + (charC1 P u : ℂ) * z ^ 2 + (charC2 P u : ℂ) * z + (charC3 P u : ℂ) := by
    intro u hu z
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one, mul_zero,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    simp only [jac3Dimless, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    have hmu_eq : P.beta * kCoupling P * muRatio P =
        P.beta * kCoupling P * pEff P / (1 + P.beta) := by
      unfold pEff; field_simp [hb1_ne]
    have hc1_c : (charC1 P u : ℂ) = 2 * (dEff P : ℂ) / (u : ℂ) + (pEff P : ℂ) := by
      unfold charC1; push_cast; ring
    have hc2_c : (charC2 P u : ℂ) = ((dEff P : ℂ) / (u : ℂ)) ^ 2 + 4 * (u : ℂ) ^ 2 +
        2 * (dEff P : ℂ) * (pEff P : ℂ) / (u : ℂ) - 2 * (kCoupling P : ℂ) * (u : ℂ) := by
      unfold charC2; push_cast; ring
    have hc3_c : (charC3 P u : ℂ) = (pEff P : ℂ) * (((dEff P : ℂ) / (u : ℂ)) ^ 2 +
        4 * (u : ℂ) ^ 2 - 2 * (kCoupling P : ℂ) * (u : ℂ) / (1 + (P.beta : ℂ))) := by
      unfold charC3; push_cast; ring
    have hmu_c : (P.beta : ℂ) * (kCoupling P : ℂ) * (muRatio P : ℂ) =
        (P.beta : ℂ) * (kCoupling P : ℂ) * (pEff P : ℂ) / (1 + (P.beta : ℂ)) := by
      exact_mod_cast hmu_eq
    push_cast
    rw [hc1_c, hc2_c, hc3_c, hmu_c]
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    have hb1_c : (1 : ℂ) + (P.beta : ℂ) ≠ 0 := by exact_mod_cast hb1_ne
    field_simp [hu_c, hb1_c]
    ring
  have hc1_pos : ∀ u : ℝ, 0 < u → 0 < charC1 P u := by
    intro u hu; unfold charC1; exact add_pos (div_pos (mul_pos two_pos hd_pos) hu) hp_pos
  have hH2_fac : ∀ u : ℝ, 0 < u →
      routhH2 P u =
        (2 * dEff P / u) * ((dEff P / u + pEff P) ^ 2 + 4 * u ^ 2) -
        2 * kCoupling P * u * (2 * dEff P / u + P.beta * pEff P / (1 + P.beta)) := by
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu
    unfold routhH2 charC1 charC2 charC3
    field_simp [hu_ne, hb1_ne]
    ring
  refine ⟨hchar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1b) c1 > 0 & c3 sign <-> k vs k_SN
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hc3_diff : charC3 P u = 2 * pEff P * u / (1 + P.beta) *
        (kSN_u P.beta P.Delta u - kCoupling P) := by
      unfold charC3 kSN_u dEff
      field_simp [hu_ne, hb1_ne]
      ring
    have hpref : 0 < 2 * pEff P * u / (1 + P.beta) := by positivity
    refine ⟨hc1_pos u hu, ?_, ?_⟩
    · rw [hc3_diff, mul_pos_iff_of_pos_left hpref, sub_pos]
    · rw [hc3_diff, mul_eq_zero, or_iff_right (ne_of_gt hpref), sub_eq_zero, eq_comm]
  · -- (2a) Routh-Hurwitz stability
    intro u hu hc3 hH2 z hz
    rw [hchar u hu z] at hz
    exact cubic_rh_sufficiency (hc1_pos u hu) hc3 hH2 hz
  · -- (2b) Routh-Hurwitz instability
    intro u hu hc3 hH2
    obtain ⟨z, hz, hre⟩ := cubic_rh_instability (hc1_pos u hu) hc3 hH2
    exact ⟨z, by rw [hchar u hu z]; exact hz, hre⟩
  · -- (2c) Exact Hopf purely-imaginary factorization
    intro u hu hH2 hc2
    dsimp only
    have hc3_eq : charC3 P u = charC1 P u * charC2 P u := by
      unfold routhH2 at hH2; linarith
    have hfac : ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jac3Dimless P u).map Complex.ofReal) =
        (z + (charC1 P u : ℂ)) * (z ^ 2 + (charC2 P u : ℂ)) := by
      intro z
      rw [hchar u hu z, hc3_eq]
      push_cast; ring
    have hsq : ((Real.sqrt (charC2 P u) : ℂ)) ^ 2 = (charC2 P u : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hc2)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfac]
      have : (Complex.I * (Real.sqrt (charC2 P u) : ℂ)) ^ 2 + (charC2 P u : ℂ) = 0 := by
        rw [mul_pow, Complex.I_sq, hsq]; ring
      rw [this, mul_zero]
    · rw [hfac]
      have : (-Complex.I * (Real.sqrt (charC2 P u) : ℂ)) ^ 2 + (charC2 P u : ℂ) = 0 := by
        rw [mul_pow, neg_sq, Complex.I_sq, hsq]; ring
      rw [this, mul_zero]
    · rw [hfac]; simp
  · -- (3) Exact H2 factorization, closed-form Hopf curve & Hopf frequency squared
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu
    set D := 2 * dEff P * (1 + P.beta) + P.beta * pEff P * u
    have hden_pos : 0 < D := by
      dsimp only [D]
      have h1 : 0 < 2 * dEff P * (1 + P.beta) := by positivity
      have h2 : 0 ≤ P.beta * pEff P * u := mul_nonneg (mul_nonneg hP.2.2.1 (le_of_lt hp_pos)) (le_of_lt hu)
      linarith
    have hden_ne : D ≠ 0 := ne_of_gt hden_pos
    have hH2_k : routhH2 P u =
        2 * u * D / ((1 + P.beta) * u) *
        (kHopf_u P u - kCoupling P) := by
      rw [hH2_fac u hu]
      unfold kHopf_u
      change (2 * dEff P / u) * ((dEff P / u + pEff P) ^ 2 + 4 * u ^ 2) -
          2 * kCoupling P * u * (2 * dEff P / u + P.beta * pEff P / (1 + P.beta)) =
          2 * u * D / ((1 + P.beta) * u) *
            (dEff P * (1 + P.beta) * (4 * u ^ 4 + (dEff P + pEff P * u) ^ 2) / (u ^ 3 * D) -
              kCoupling P)
      field_simp [hu_ne, hb1_ne, hden_ne]
      dsimp only [D]
      ring
    have hpref : 0 < 2 * u * D / ((1 + P.beta) * u) := by
      positivity
    refine ⟨hH2_fac u hu, ?_, ?_, ?_⟩
    · rw [hH2_k, mul_pos_iff_of_pos_left hpref, sub_pos]
    · rw [hH2_k, mul_eq_zero, or_iff_right (ne_of_gt hpref), sub_eq_zero, eq_comm]
    · unfold charC2 hopfOmegaSq tbPolyQ kCoupling JHopf_u
      change (dEff P / u) ^ 2 + 4 * u ^ 2 + 2 * dEff P * pEff P / u -
          2 * (Real.pi * kHopf_u P u / Real.pi) * u =
          pEff P * (P.beta * (4 * u ^ 4 + dEff P ^ 2) - 2 * dEff P * pEff P * u) / (u * D)
      rw [mul_div_cancel_left₀ _ hpi_ne]
      unfold kHopf_u
      change (dEff P / u) ^ 2 + 4 * u ^ 2 + 2 * dEff P * pEff P / u -
          2 * (dEff P * (1 + P.beta) * (4 * u ^ 4 + (dEff P + pEff P * u) ^ 2) / (u ^ 3 * D)) * u =
          pEff P * (P.beta * (4 * u ^ 4 + dEff P ^ 2) - 2 * dEff P * pEff P * u) / (u * D)
      field_simp [hu_ne, hden_ne]
      dsimp only [D]
      ring
  · -- (4a) Horizontal asymptote J_H(u) -> J_H^∞ from below
    intro hbpos
    have hb_ne : P.beta ≠ 0 := ne_of_gt hbpos
    have hp_ne : pEff P ≠ 0 := ne_of_gt hp_pos
    have hAsymp_eq : JHopfAsymp P = Real.pi * (4 * dEff P * (1 + P.beta) / (P.beta * pEff P)) := by
      unfold JHopfAsymp dEff pEff muRatio
      field_simp [hb_ne, hb1_ne, ne_of_gt hP.1, ne_of_gt hP.2.1]
    have hdiff : ∀ u : ℝ, 0 < u →
        JHopfAsymp P - JHopf_u P u =
          Real.pi * dEff P * (1 + P.beta) *
            (8 * dEff P * (1 + P.beta) * u ^ 3 - P.beta * pEff P * (dEff P + pEff P * u) ^ 2) /
            (P.beta * pEff P * u ^ 3 * (2 * dEff P * (1 + P.beta) + P.beta * pEff P * u)) := by
      intro u hu
      have hu_ne : u ≠ 0 := ne_of_gt hu
      set D := 2 * dEff P * (1 + P.beta) + P.beta * pEff P * u
      have hden_ne : D ≠ 0 := ne_of_gt (by dsimp only [D]; positivity)
      rw [hAsymp_eq]
      unfold JHopf_u kHopf_u
      change Real.pi * (4 * dEff P * (1 + P.beta) / (P.beta * pEff P)) -
          Real.pi * (dEff P * (1 + P.beta) * (4 * u ^ 4 + (dEff P + pEff P * u) ^ 2) / (u ^ 3 * D)) =
          Real.pi * dEff P * (1 + P.beta) *
            (8 * dEff P * (1 + P.beta) * u ^ 3 - P.beta * pEff P * (dEff P + pEff P * u) ^ 2) /
            (P.beta * pEff P * u ^ 3 * D)
      field_simp [hb_ne, hp_ne, hu_ne, hden_ne]
      dsimp only [D]
      ring
    have hlim : Tendsto (JHopf_u P) atTop (nhds (JHopfAsymp P)) := by
      rw [hAsymp_eq]
      have hinv0 : Tendsto (fun u : ℝ => u⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      have hnum : Tendsto (fun u : ℝ =>
          Real.pi * dEff P * (1 + P.beta) * (4 + (dEff P * (u⁻¹) ^ 2 + pEff P * u⁻¹) ^ 2))
          atTop (nhds (Real.pi * dEff P * (1 + P.beta) * 4)) := by
        have h := ((((tendsto_const_nhds (x := dEff P)).mul (hinv0.pow 2)).add
          ((tendsto_const_nhds (x := pEff P)).mul hinv0)).pow 2).const_add 4
        have h2 := h.const_mul (Real.pi * dEff P * (1 + P.beta))
        simpa using h2
      have hden : Tendsto (fun u : ℝ => 2 * dEff P * (1 + P.beta) * u⁻¹ + P.beta * pEff P)
          atTop (nhds (P.beta * pEff P)) := by
        have h := ((tendsto_const_nhds (x := 2 * dEff P * (1 + P.beta))).mul hinv0).add
          (tendsto_const_nhds (x := P.beta * pEff P))
        simpa using h
      have hdiv := hnum.div hden (mul_ne_zero hb_ne hp_ne)
      have htarget : Real.pi * dEff P * (1 + P.beta) * 4 / (P.beta * pEff P) =
          Real.pi * (4 * dEff P * (1 + P.beta) / (P.beta * pEff P)) := by ring
      rw [htarget] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hu_ne : u ≠ 0 := ne_of_gt hu
      set D := 2 * dEff P * (1 + P.beta) + P.beta * pEff P * u
      have hden_ne : D ≠ 0 := ne_of_gt (by dsimp only [D]; positivity)
      have hden2_ne : 2 * dEff P * (1 + P.beta) * u⁻¹ + P.beta * pEff P ≠ 0 :=
        ne_of_gt (by positivity)
      unfold JHopf_u kHopf_u
      change Real.pi * dEff P * (1 + P.beta) * (4 + (dEff P * (u⁻¹) ^ 2 + pEff P * u⁻¹) ^ 2) /
          (2 * dEff P * (1 + P.beta) * u⁻¹ + P.beta * pEff P) =
          Real.pi * (dEff P * (1 + P.beta) * (4 * u ^ 4 + (dEff P + pEff P * u) ^ 2) / (u ^ 3 * D))
      field_simp [hu_ne, hden_ne, hden2_ne]
      dsimp only [D]
      ring
    refine ⟨hlim, hdiff, ?_⟩
    -- Explicit threshold U for approaching strictly from below
    let U : ℝ := max 1 (P.beta * pEff P * (dEff P + pEff P) ^ 2 / (8 * dEff P * (1 + P.beta)) + 1)
    refine ⟨U, fun u hu => ?_⟩
    have hu1 : 1 < u := lt_of_le_of_lt (le_max_left _ _) hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu1
    have hu2 : P.beta * pEff P * (dEff P + pEff P) ^ 2 / (8 * dEff P * (1 + P.beta)) < u := by
      have := le_max_right (1 : ℝ)
        (P.beta * pEff P * (dEff P + pEff P) ^ 2 / (8 * dEff P * (1 + P.beta)) + 1)
      linarith
    have hgap : 0 < 8 * dEff P * (1 + P.beta) * u ^ 3 -
        P.beta * pEff P * (dEff P + pEff P * u) ^ 2 := by
      have hle : (dEff P + pEff P * u) ^ 2 ≤ (dEff P + pEff P) ^ 2 * u ^ 2 := by
        have h1 : dEff P + pEff P * u ≤ (dEff P + pEff P) * u := by nlinarith
        have hnn : 0 ≤ dEff P + pEff P * u := by positivity
        nlinarith
      have hlt1 : P.beta * pEff P * (dEff P + pEff P) ^ 2 < 8 * dEff P * (1 + P.beta) * u := by
        have hden : 0 < 8 * dEff P * (1 + P.beta) := by positivity
        have := (div_lt_iff₀ hden).mp hu2
        linarith
      have hlt2 : P.beta * pEff P * (dEff P + pEff P) ^ 2 * u ^ 2 <
          8 * dEff P * (1 + P.beta) * u ^ 3 := by
        have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
        nlinarith
      nlinarith [mul_pos hbpos hp_pos]
    have hpos_diff : 0 < JHopfAsymp P - JHopf_u P u := by
      rw [hdiff u hu_pos]
      exact div_pos (by positivity) (by positivity)
    linarith
  · -- (4b) Strict decrease of J_H^∞ in β
    intro b1 b2 hb1' hlt
    have hD_pos : 0 < P.Delta := hP.2.2.2
    have htm_pos : 0 < P.tauM := hP.1
    have hta_pos : 0 < P.tauA := hP.2.1
    unfold JHopfAsymp
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    have h1 : b1 * (1 + b1) < b2 * (1 + b2) := by nlinarith
    exact mul_lt_mul_of_pos_right h1 hP.1

/-! ### Theorem 6: Codimension-3 Takens–Bogdanov Boundary & Non-Monotonic β = 2 Re-Entrance -/

/-- **Theorem 6 (Codimension-3 Takens–Bogdanov Criterion & Non-Monotonic `β = 2` Re-Entrance)**:
    1. Exact **Hopf–SN Separation Identity** proving `sgn(ω_H²) = sgn(Q(u)) = -sgn(k_H - k_SN)`,
       and proving `Q(u) = 0 ↔ (k_H = k_SN ∧ ω_H² = 0)` (exact double-zero TB point).
    2. At `β = 0`, `Q(u) < 0` and `ω_H²(u) < 0` for all `u > 0` (no Hopf bifurcation anywhere).
    3. Exact algebraic **Codimension-3 TB-Free Criterion** (`β > 0`):
       `(∀ u > 0, 0 < Q(u)) ↔ 27 μ⁴ (1 + β)⁶ < 64 β⁴ Δ²`,
       and whenever `64 β⁴ Δ² < 27 μ⁴ (1 + β)⁶`, there exist **two distinct TB points**
       `0 < u₁ < u₂` with `Q(u₁) = Q(u₂) = 0` separated by a neutral-saddle arc `Q < 0`.
    4. Exact **Non-Monotonic `β = 2` Peak**: `β⁴ / (1 + β)⁶ ≤ 16 / 729` for all `β > 0` with
       unique equality at `β = 2`, proving that if `1024 Δ² < 19683 μ⁴` NO `β > 0` eliminates
       TB points, while on the paper's parameters (`Δ = 1, τ_m = 10, τ_a = 100`) all published
       values `β ∈ {1/3, 1/2, 1}` are strictly TB-free whereas BOTH weak (`β = 1/20`) and
       ultra-strong (`β = 200`) adaptation possess two distinct TB points! -/
theorem solution_takens_bogdanov_codimension3_and_reentrant_adaptation_window
    (P : QSFAFREParams) (hP : ParamsPos P) :
    -- (1) Exact Hopf-SN separation identity & sign equivalence
    (∀ u : ℝ, 0 < u →
      kHopf_u P u - kSN_u P.beta P.Delta u =
        -((1 + P.beta) * (2 * dEff P + pEff P * u) * tbPolyQ P u) /
          (2 * u ^ 3 * (2 * dEff P * (1 + P.beta) + P.beta * pEff P * u)) ∧
      (0 < hopfOmegaSq P u ↔ 0 < tbPolyQ P u) ∧
      (0 < tbPolyQ P u ↔ kHopf_u P u < kSN_u P.beta P.Delta u) ∧
      (tbPolyQ P u = 0 ↔ kHopf_u P u = kSN_u P.beta P.Delta u ∧ hopfOmegaSq P u = 0)) ∧
    -- (2) β = 0: Q < 0 and ω_H² < 0 everywhere (no Hopf bifurcation)
    (P.beta = 0 → ∀ u : ℝ, 0 < u → tbPolyQ P u < 0 ∧ hopfOmegaSq P u < 0) ∧
    -- (3) Exact Codimension-3 TB-free iff criterion & existence of two TB points below threshold
    (0 < P.beta →
      ((∀ u : ℝ, 0 < u → 0 < tbPolyQ P u) ↔
        27 * (muRatio P) ^ 4 * (1 + P.beta) ^ 6 < 64 * P.beta ^ 4 * P.Delta ^ 2) ∧
      (64 * P.beta ^ 4 * P.Delta ^ 2 < 27 * (muRatio P) ^ 4 * (1 + P.beta) ^ 6 →
        ∃ u1 u2 : ℝ, 0 < u1 ∧ u1 < u2 ∧
          tbPolyQ P u1 = 0 ∧ tbPolyQ P u2 = 0 ∧
          ∃ um : ℝ, u1 < um ∧ um < u2 ∧ tbPolyQ P um < 0)) ∧
    -- (4) Non-monotonic peak at β = 2, universal TB persistence & re-entrance on paper parameters
    (∀ b : ℝ, 0 < b →
      b ^ 4 / (1 + b) ^ 6 ≤ 16 / 729 ∧
      (b ^ 4 / (1 + b) ^ 6 = 16 / 729 ↔ b = 2)) ∧
    (1024 * P.Delta ^ 2 < 19683 * (muRatio P) ^ 4 →
      ∀ b : ℝ, 0 < b →
        64 * b ^ 4 * P.Delta ^ 2 < 27 * (muRatio P) ^ 4 * (1 + b) ^ 6) ∧
    -- Paper's Δ = 1, μ = 1/10: β ∈ {1/3, 1/2, 1} TB-free vs β ∈ {1/20, 200} two-TB re-entrance
    (∀ b ∈ ({(1 / 3 : ℝ), (1 / 2 : ℝ), (1 : ℝ)} : Finset ℝ),
      27 * (1 / 10 : ℝ) ^ 4 * (1 + b) ^ 6 < 64 * b ^ 4 * 1 ^ 2) ∧
    (64 * (1 / 20 : ℝ) ^ 4 * 1 ^ 2 < 27 * (1 / 10 : ℝ) ^ 4 * (1 + (1 / 20 : ℝ)) ^ 6 ∧
     64 * (200 : ℝ) ^ 4 * 1 ^ 2 < 27 * (1 / 10 : ℝ) ^ 4 * (1 + (200 : ℝ)) ^ 6) := by
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have hd_pos : 0 < dEff P := dEff_pos hP
  have hp_pos : 0 < pEff P := pEff_pos hP
  have hmu_pos : 0 < muRatio P := muRatio_pos hP
  -- Algebraic factorization of `16(1+b)^6 - 729 b^4`
  have hpeak_fac : ∀ b : ℝ,
      16 * (1 + b) ^ 6 - 729 * b ^ 4 =
        (b - 2) ^ 2 * (4 * b + 1) * (4 * b ^ 3 + 39 * b ^ 2 + 12 * b + 4) := by
    intro b; ring
  have hpeak : ∀ b : ℝ, 0 < b →
      b ^ 4 / (1 + b) ^ 6 ≤ 16 / 729 ∧ (b ^ 4 / (1 + b) ^ 6 = 16 / 729 ↔ b = 2) := by
    intro b hb
    have h1b6 : 0 < (1 + b) ^ 6 := by positivity
    have hcof : 0 < (4 * b + 1) * (4 * b ^ 3 + 39 * b ^ 2 + 12 * b + 4) := by positivity
    have hdiff : 16 * (1 + b) ^ 6 - 729 * b ^ 4 ≥ 0 := by
      rw [hpeak_fac]; positivity
    constructor
    · rw [div_le_div_iff₀ h1b6 (by norm_num)]; linarith
    · rw [div_eq_div_iff (ne_of_gt h1b6) (by norm_num)]
      constructor
      · intro heq
        have h0 : (b - 2) ^ 2 * ((4 * b + 1) * (4 * b ^ 3 + 39 * b ^ 2 + 12 * b + 4)) = 0 := by
          linarith [hpeak_fac b]
        have hsq0 : (b - 2) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hcof)
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro hb2; rw [hb2]; norm_num
  refine ⟨?_, ?_, ?_, hpeak, ?_, ?_, ?_⟩
  · -- (1) Exact Hopf-SN separation identity & sign equivalences
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu
    set D := 2 * dEff P * (1 + P.beta) + P.beta * pEff P * u
    have hden_pos : 0 < D := by
      dsimp only [D]
      have h1 : 0 < 2 * dEff P * (1 + P.beta) := by positivity
      have h2 : 0 ≤ P.beta * pEff P * u := mul_nonneg (mul_nonneg hP.2.2.1 (le_of_lt hp_pos)) (le_of_lt hu)
      linarith
    have hden_ne : D ≠ 0 := ne_of_gt hden_pos
    have hDelta_eq : P.Delta = (1 + P.beta) * dEff P := by
      unfold dEff; field_simp [hb1_ne]
    have hsep : kHopf_u P u - kSN_u P.beta P.Delta u =
        -((1 + P.beta) * (2 * dEff P + pEff P * u) * tbPolyQ P u) /
          (2 * u ^ 3 * D) := by
      unfold kHopf_u kSN_u tbPolyQ
      rw [hDelta_eq]
      change dEff P * (1 + P.beta) * (4 * u ^ 4 + (dEff P + pEff P * u) ^ 2) / (u ^ 3 * D) -
          (2 * (1 + P.beta) * u + ((1 + P.beta) * dEff P) ^ 2 / (2 * (1 + P.beta) * u ^ 3)) =
          -((1 + P.beta) * (2 * dEff P + pEff P * u) *
            (P.beta * (4 * u ^ 4 + dEff P ^ 2) - 2 * dEff P * pEff P * u)) / (2 * u ^ 3 * D)
      field_simp [hu_ne, hb1_ne, hden_ne]
      dsimp only [D]
      ring
    have hnum_pos : 0 < (1 + P.beta) * (2 * dEff P + pEff P * u) := by positivity
    have hden2_pos : 0 < 2 * u ^ 3 * D := by positivity
    have hden3_pos : 0 < u * D := by positivity
    refine ⟨hsep, ?_, ?_, ?_⟩
    · unfold hopfOmegaSq
      rw [div_pos_iff_of_pos_right hden3_pos, mul_pos_iff_of_pos_left hp_pos]
    · constructor
      · intro hQ
        have : kHopf_u P u - kSN_u P.beta P.Delta u < 0 := by
          rw [hsep]; exact div_neg_of_neg_of_pos (by nlinarith) hden2_pos
        linarith
      · intro hlt
        have hneg : -((1 + P.beta) * (2 * dEff P + pEff P * u) * tbPolyQ P u) /
            (2 * u ^ 3 * D) < 0 := by
          rw [← hsep]; linarith
        have hnum_neg : -((1 + P.beta) * (2 * dEff P + pEff P * u) * tbPolyQ P u) < 0 :=
          (div_neg_iff.mp hneg).elim (fun h => absurd h.2 (not_lt.mpr (le_of_lt hden2_pos))) (fun h => h.1)
        nlinarith [hnum_neg, hnum_pos]
    · constructor
      · intro hQ0
        refine ⟨?_, ?_⟩
        · have : kHopf_u P u - kSN_u P.beta P.Delta u = 0 := by rw [hsep, hQ0]; simp
          linarith
        · unfold hopfOmegaSq; rw [hQ0]; simp
      · rintro ⟨hk_eq, _⟩
        have h0 : -((1 + P.beta) * (2 * dEff P + pEff P * u) * tbPolyQ P u) /
            (2 * u ^ 3 * D) = 0 := by
          rw [← hsep, hk_eq, sub_self]
        have hnum0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden2_pos)
        nlinarith [hnum0, hnum_pos]
  · -- (2) β = 0: Q < 0 and ω_H² < 0 everywhere
    intro hb0 u hu
    have hQ : tbPolyQ P u = -2 * dEff P * pEff P * u := by
      unfold tbPolyQ; rw [hb0]; ring
    have hQ_neg : tbPolyQ P u < 0 := by rw [hQ]; nlinarith [mul_pos (mul_pos hd_pos hp_pos) hu]
    refine ⟨hQ_neg, ?_⟩
    unfold hopfOmegaSq
    have hden_pos : 0 < u * (2 * dEff P * (1 + P.beta) + P.beta * pEff P * u) := by
      rw [hb0]; positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp_pos hQ_neg) hden_pos
  · -- (3) Exact Codimension-3 TB criterion & existence of two TB points below threshold
    intro hbpos
    have h_equiv_ineq :
        27 * (muRatio P) ^ 4 * (1 + P.beta) ^ 6 < 64 * P.beta ^ 4 * P.Delta ^ 2 ↔
        27 * (pEff P) ^ 4 < 64 * P.beta ^ 4 * (dEff P) ^ 2 := by
      unfold pEff dEff
      have h1 : 64 * P.beta ^ 4 * (P.Delta / (1 + P.beta)) ^ 2 =
          64 * P.beta ^ 4 * P.Delta ^ 2 / (1 + P.beta) ^ 2 := by rw [div_pow]; ring
      have h2 : 27 * (muRatio P * (1 + P.beta)) ^ 4 =
          27 * (muRatio P) ^ 4 * (1 + P.beta) ^ 4 := by ring
      rw [h1, h2, lt_div_iff₀ (sq_pos_of_pos hb1)]
      constructor <;> intro h <;> nlinarith
    have h_equiv_rev :
        64 * P.beta ^ 4 * P.Delta ^ 2 < 27 * (muRatio P) ^ 4 * (1 + P.beta) ^ 6 ↔
        64 * P.beta ^ 4 * (dEff P) ^ 2 < 27 * (pEff P) ^ 4 := by
      unfold pEff dEff
      have h1 : 64 * P.beta ^ 4 * (P.Delta / (1 + P.beta)) ^ 2 =
          64 * P.beta ^ 4 * P.Delta ^ 2 / (1 + P.beta) ^ 2 := by rw [div_pow]; ring
      have h2 : 27 * (muRatio P * (1 + P.beta)) ^ 4 =
          27 * (muRatio P) ^ 4 * (1 + P.beta) ^ 4 := by ring
      rw [h1, h2, div_lt_iff₀ (sq_pos_of_pos hb1)]
      constructor <;> intro h <;> nlinarith
    -- Find the unique positive root `um` of `8 β u³ = d p` via IVT (avoiding `rpow`)
    have hex_umin : ∃ um : ℝ, 0 < um ∧ 8 * P.beta * um ^ 3 = dEff P * pEff P := by
      let g : ℝ → ℝ := fun x => 8 * P.beta * x ^ 3 - dEff P * pEff P
      have hcont : Continuous g := by fun_prop
      have hg0 : g 0 < 0 := by dsimp only [g]; nlinarith [mul_pos hd_pos hp_pos]
      let M := max 1 (dEff P * pEff P / (8 * P.beta) + 1)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM2 : dEff P * pEff P / (8 * P.beta) + 1 ≤ M := le_max_right _ _
      have hgM : 0 < g M := by
        dsimp only [g]
        have h1 : dEff P * pEff P < 8 * P.beta * M := by
          have := (div_lt_iff₀ (by positivity : 0 < 8 * P.beta)).mp (by linarith : dEff P * pEff P / (8 * P.beta) < M)
          linarith
        have hM2_ge : 1 ≤ M ^ 2 := by nlinarith
        have h2 : M ≤ M ^ 3 := by nlinarith
        nlinarith
      rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M) hcont.continuousOn
          ⟨le_of_lt hg0, le_of_lt hgM⟩ with ⟨um, ⟨hum0, _⟩, hgum⟩
      have hum_pos : 0 < um := by
        by_contra h
        have h0 : um = 0 := le_antisymm (not_lt.mp h) hum0
        rw [h0] at hgum; linarith
      exact ⟨um, hum_pos, by dsimp only [g] at hgum; linarith⟩
    rcases hex_umin with ⟨um, hum_pos, hum_eq⟩
    have hQ_min_id : ∀ u : ℝ,
        tbPolyQ P u = tbPolyQ P um +
          4 * P.beta * (u - um) ^ 2 * ((u + um) ^ 2 + 2 * um ^ 2) := by
      intro u
      unfold tbPolyQ
      have hdp : 2 * dEff P * pEff P = 16 * P.beta * um ^ 3 := by linarith [hum_eq]
      calc P.beta * (4 * u ^ 4 + dEff P ^ 2) - 2 * dEff P * pEff P * u
          = P.beta * (4 * u ^ 4 + dEff P ^ 2) - (16 * P.beta * um ^ 3) * u := by rw [hdp]
        _ = (P.beta * (4 * um ^ 4 + dEff P ^ 2) - (16 * P.beta * um ^ 3) * um) +
            4 * P.beta * (u ^ 4 - 4 * u * um ^ 3 + 3 * um ^ 4) := by ring
        _ = (P.beta * (4 * um ^ 4 + dEff P ^ 2) - 2 * dEff P * pEff P * um) +
            4 * P.beta * ((u - um) ^ 2 * ((u + um) ^ 2 + 2 * um ^ 2)) := by
              rw [← hdp, amgm_quartic]
        _ = _ := by ring
    have hQ_um_val : tbPolyQ P um = P.beta * dEff P ^ 2 - 3 / 2 * dEff P * pEff P * um := by
      unfold tbPolyQ
      have h1 : 4 * P.beta * um ^ 4 = (1 / 2) * dEff P * pEff P * um := by
        nlinarith [hum_eq]
      linarith
    have hQ_um_sign_pos : 0 < tbPolyQ P um ↔ 27 * (pEff P) ^ 4 < 64 * P.beta ^ 4 * (dEff P) ^ 2 := by
      rw [hQ_um_val]
      have h1 : (3 / 2 * dEff P * pEff P * um) ^ 3 =
          27 / 64 * dEff P ^ 4 * pEff P ^ 4 / P.beta := by
        have hum3 : um ^ 3 = dEff P * pEff P / (8 * P.beta) := by
          field_simp [ne_of_gt hbpos]; linarith [hum_eq]
        calc (3 / 2 * dEff P * pEff P * um) ^ 3
            = 27 / 8 * dEff P ^ 3 * pEff P ^ 3 * um ^ 3 := by ring
          _ = 27 / 8 * dEff P ^ 3 * pEff P ^ 3 * (dEff P * pEff P / (8 * P.beta)) := by rw [hum3]
          _ = 27 / 64 * dEff P ^ 4 * pEff P ^ 4 / P.beta := by ring
      have hA_pos : 0 < P.beta * dEff P ^ 2 := by positivity
      have hB_pos : 0 < 3 / 2 * dEff P * pEff P * um := by positivity
      have hcube_iff : 3 / 2 * dEff P * pEff P * um < P.beta * dEff P ^ 2 ↔
          (3 / 2 * dEff P * pEff P * um) ^ 3 < (P.beta * dEff P ^ 2) ^ 3 := by
        constructor
        · intro h; exact pow_lt_pow_left₀ h (le_of_lt hB_pos) (by norm_num)
        · intro h
          by_contra hge; push Not at hge
          have := pow_le_pow_left₀ (le_of_lt hA_pos) hge 3
          linarith
      rw [sub_pos, hcube_iff, h1]
      rw [div_lt_iff₀ hbpos]
      have hd4 : 0 < dEff P ^ 4 := by positivity
      constructor <;> intro h
      · have : 27 * pEff P ^ 4 * dEff P ^ 4 < 64 * P.beta ^ 4 * dEff P ^ 2 * dEff P ^ 4 := by
          nlinarith
        nlinarith
      · nlinarith
    have hQ_um_sign_neg : tbPolyQ P um < 0 ↔ 64 * P.beta ^ 4 * (dEff P) ^ 2 < 27 * (pEff P) ^ 4 := by
      rw [hQ_um_val]
      have h1 : (3 / 2 * dEff P * pEff P * um) ^ 3 =
          27 / 64 * dEff P ^ 4 * pEff P ^ 4 / P.beta := by
        have hum3 : um ^ 3 = dEff P * pEff P / (8 * P.beta) := by
          field_simp [ne_of_gt hbpos]; linarith [hum_eq]
        calc (3 / 2 * dEff P * pEff P * um) ^ 3
            = 27 / 8 * dEff P ^ 3 * pEff P ^ 3 * um ^ 3 := by ring
          _ = 27 / 8 * dEff P ^ 3 * pEff P ^ 3 * (dEff P * pEff P / (8 * P.beta)) := by rw [hum3]
          _ = 27 / 64 * dEff P ^ 4 * pEff P ^ 4 / P.beta := by ring
      have hA_pos : 0 < P.beta * dEff P ^ 2 := by positivity
      have hB_pos : 0 < 3 / 2 * dEff P * pEff P * um := by positivity
      have hcube_iff : P.beta * dEff P ^ 2 < 3 / 2 * dEff P * pEff P * um ↔
          (P.beta * dEff P ^ 2) ^ 3 < (3 / 2 * dEff P * pEff P * um) ^ 3 := by
        constructor
        · intro h; exact pow_lt_pow_left₀ h (le_of_lt hA_pos) (by norm_num)
        · intro h
          by_contra hge; push Not at hge
          have := pow_le_pow_left₀ (le_of_lt hB_pos) hge 3
          linarith
      rw [sub_neg, hcube_iff, h1]
      rw [lt_div_iff₀ hbpos]
      have hd4 : 0 < dEff P ^ 4 := by positivity
      constructor <;> intro h
      · have : 64 * P.beta ^ 4 * dEff P ^ 2 * dEff P ^ 4 < 27 * pEff P ^ 4 * dEff P ^ 4 := by
          nlinarith
        nlinarith
      · nlinarith
    constructor
    · -- TB-free iff criterion
      rw [h_equiv_ineq, ← hQ_um_sign_pos]
      constructor
      · intro hall; exact hall um hum_pos
      · intro hpos u hu
        rw [hQ_min_id u]
        have hnn : 0 ≤ 4 * P.beta * (u - um) ^ 2 * ((u + um) ^ 2 + 2 * um ^ 2) := by positivity
        linarith
    · -- Below threshold: two distinct TB roots via IVT on `[0, um]` and `[um, uHi]`
      intro hlt
      have hQum_neg : tbPolyQ P um < 0 := hQ_um_sign_neg.mpr (h_equiv_rev.mp hlt)
      have hQ_cont : Continuous (tbPolyQ P) := by unfold tbPolyQ; fun_prop
      have hQ0 : 0 < tbPolyQ P 0 := by unfold tbPolyQ; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, sub_zero]; positivity
      rcases intermediate_value_Icc' (le_of_lt hum_pos) hQ_cont.continuousOn
          ⟨le_of_lt hQum_neg, le_of_lt hQ0⟩ with ⟨u1, ⟨hu1_0, hu1_m⟩, hQu1⟩
      have hu1_pos : 0 < u1 := by
        by_contra h
        have h0 : u1 = 0 := le_antisymm (not_lt.mp h) hu1_0
        rw [h0] at hQu1; linarith
      have hu1_lt : u1 < um := lt_of_le_of_ne hu1_m (fun heq => by rw [heq] at hQu1; linarith)
      let uHi := max (um + 1) (dEff P * pEff P / (2 * P.beta) + 1)
      have huHi_gt : um < uHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have huHi_gt1 : 1 < uHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hQHi : 0 < tbPolyQ P uHi := by
        unfold tbPolyQ
        have h1 : dEff P * pEff P / (2 * P.beta) < uHi := by
          have := le_max_right (um + 1) (dEff P * pEff P / (2 * P.beta) + 1); linarith
        have h2 : 2 * dEff P * pEff P < 4 * P.beta * uHi := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * P.beta)).mp h1; linarith
        have huHi_sq_gt1 : 1 < uHi ^ 2 := by nlinarith
        have h3 : uHi ^ 2 ≤ uHi ^ 4 := by nlinarith [sq_nonneg uHi]
        have h4 : 2 * dEff P * pEff P * uHi < 4 * P.beta * uHi ^ 4 := by
          have huHi_pos : 0 < uHi := lt_trans zero_lt_one huHi_gt1
          nlinarith
        nlinarith [mul_pos hbpos (sq_pos_of_pos hd_pos)]
      rcases intermediate_value_Icc (le_of_lt huHi_gt) hQ_cont.continuousOn
          ⟨le_of_lt hQum_neg, le_of_lt hQHi⟩ with ⟨u2, ⟨hu2_m, _⟩, hQu2⟩
      have hu2_gt : um < u2 := lt_of_le_of_ne hu2_m (fun heq => by rw [← heq] at hQu2; linarith)
      exact ⟨u1, u2, hu1_pos, lt_trans hu1_lt hu2_gt, hQu1, hQu2, um, hu1_lt, hu2_gt, hQum_neg⟩
  · -- (4b) Universal TB persistence when 1024 Δ² < 19683 μ⁴
    intro hsmall b hb
    have hle := (hpeak b hb).1
    have h1b6 : 0 < (1 + b) ^ 6 := by positivity
    have hbound : 729 * b ^ 4 ≤ 16 * (1 + b) ^ 6 := by
      have := (div_le_div_iff₀ h1b6 (by norm_num)).mp hle; linarith
    have hDelta2 : 0 < P.Delta ^ 2 := sq_pos_of_pos hP.2.2.2
    nlinarith
  · -- (4c) Paper's published β ∈ {1/3, 1/2, 1} are strictly TB-free
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> norm_num
  · -- (4d) Weak (β = 1/20) and ultra-strong (β = 200) re-entrance
    constructor <;> norm_num

/-! ### Theorem 7: Published Figure Witnesses & Verbatim Erratum 2 (Main Text L843) -/

/-- Monotonic interval helper for equilibrium existence, uniqueness, and strict Routh–Hurwitz
    sign classification on concrete published parameter witnesses (using `3.1415 < π < 3.1416`). -/
private lemma bracket_equilibrium_in
    (P : QSFAFREParams) (hP : ParamsPos P)
    (hJle : P.J ≤ JCusp P.beta P.Delta)
    {uLo uHi : ℝ} (huLo : 0 < uLo) (hlu : uLo < uHi)
    (hGlo : eqResidualU P uLo < 0) (hGhi : 0 < eqResidualU P uHi) :
    ∃! u : ℝ, 0 < u ∧ eqResidualU P u = 0 ∧ uLo < u ∧ u < uHi := by
  have hcont : ContinuousOn (eqResidualU P) (Set.Icc uLo uHi) := by
    unfold eqResidualU
    intro x hx
    have hx_ne : 4 * x ^ 2 ≠ 0 := ne_of_gt (by have : 0 < x := lt_of_lt_of_le huLo hx.1; positivity)
    fun_prop (disch := assumption)
  rcases intermediate_value_Icc (le_of_lt hlu) hcont ⟨le_of_lt hGlo, le_of_lt hGhi⟩ with
    ⟨u, ⟨h1, h2⟩, hu0⟩
  have hu_lt_lo : uLo < u := lt_of_le_of_ne h1 (fun h => by rw [← h] at hu0; linarith)
  have hu_lt_hi : u < uHi := lt_of_le_of_ne h2 (fun h => by rw [h] at hu0; linarith)
  have hu_pos : 0 < u := lt_trans huLo hu_lt_lo
  -- Uniqueness follows from Theorem 3's global uniqueness for `J ≤ JCusp`!
  have huniq := (solution_steady_states_saddle_node_and_cusp_invariance P hP).2.2.2.2.2.2.2.2 hJle
  have hEq_iff := (solution_steady_states_saddle_node_and_cusp_invariance P hP).1
  have hpop_iff := (solution_steady_states_saddle_node_and_cusp_invariance P hP).2.1
  refine ⟨u, ⟨hu_pos, hu0, hu_lt_lo, hu_lt_hi⟩, ?_⟩
  rintro u' ⟨hu'_pos, hu'0, _, _⟩
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have htm_ne : P.tauM ≠ 0 := ne_of_gt hP.1
  let R1 := u / (Real.pi * P.tauM)
  let R2 := u' / (Real.pi * P.tauM)
  have hR1 : 0 < R1 := div_pos hu_pos (mul_pos Real.pi_pos hP.1)
  have hR2 : 0 < R2 := div_pos hu'_pos (mul_pos Real.pi_pos hP.1)
  have h1' : Real.pi * P.tauM * R1 = u := by dsimp only [R1]; field_simp [hpi_ne, htm_ne]
  have h2' : Real.pi * P.tauM * R2 = u' := by dsimp only [R2]; field_simp [hpi_ne, htm_ne]
  have hE1 : IsPositiveEq P R1 (-P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R1))
      (P.beta * (P.etaBar + P.J * P.tauM * R1) / (1 + P.beta)) :=
    (hEq_iff _ _ _).mpr ⟨hR1, rfl, rfl, (hpop_iff R1 hR1).mpr (by rw [h1']; exact hu0)⟩
  have hE2 : IsPositiveEq P R2 (-P.Delta / (2 * Real.pi * P.tauM * (1 + P.beta) * R2))
      (P.beta * (P.etaBar + P.J * P.tauM * R2) / (1 + P.beta)) :=
    (hEq_iff _ _ _).mpr ⟨hR2, rfl, rfl, (hpop_iff R2 hR2).mpr (by rw [h2']; exact hu'0)⟩
  have hReq := (huniq _ _ _ _ _ _ hE2 hE1).1
  rw [← h1', ← h2', hReq]

private lemma pi_bounds_d4 : (3.1415 : ℝ) < Real.pi ∧ Real.pi < (3.1416 : ℝ) :=
  ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩

/-- Helper: `JCusp` numerical bounds via 4th power comparison. -/
private lemma JCusp_pow4_eq (beta Delta : ℝ) (hb : 0 ≤ beta) (hD : 0 < Delta) :
    JCusp beta Delta ^ 4 = 1024 * Real.pi ^ 4 * (1 + beta) ^ 2 * Delta ^ 2 / 27 := by
  unfold JCusp
  have hb1 : 0 < 1 + beta := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqbD : Real.sqrt ((1 + beta) * Delta) ^ 2 = (1 + beta) * Delta :=
    Real.sq_sqrt (by positivity)
  have hsq27 : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  have hsq27_2 : Real.sqrt (Real.sqrt 27) ^ 2 = Real.sqrt 27 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsq27_4 : Real.sqrt (Real.sqrt 27) ^ 4 = 27 := by
    calc Real.sqrt (Real.sqrt 27) ^ 4 = (Real.sqrt (Real.sqrt 27) ^ 2) ^ 2 := by ring
      _ = Real.sqrt 27 ^ 2 := by rw [hsq27_2]
      _ = 27 := hsq27
  rw [div_pow, hsq27_4]
  have hnum : (4 * Real.sqrt 2 * Real.pi * Real.sqrt ((1 + beta) * Delta)) ^ 4 =
      256 * (Real.sqrt 2 ^ 2) ^ 2 * Real.pi ^ 4 *
        (Real.sqrt ((1 + beta) * Delta) ^ 2) ^ 2 := by ring
  rw [hnum, hsq2, hsqbD]; ring

/-- Helper: monotonic interval lower bound on `charC3` and upper/lower bounds on `routhH2`
    for positive coupling bounds `0 < kLo < kCoupling P < kHi`. -/
private lemma interval_c3_H2_bounds (P : QSFAFREParams) (hP : ParamsPos P)
    {u uLo uHi kLo kHi : ℝ} (huLo : 0 < uLo) (h1 : uLo < u) (h2 : u < uHi)
    (hk1 : kLo < kCoupling P) (hk2 : kCoupling P < kHi) (hkLo : 0 < kLo) :
    let d := dEff P
    let p := pEff P
    (0 < d ^ 2 + 4 * uLo ^ 4 - 2 * kHi * uHi ^ 3 / (1 + P.beta) → 0 < charC3 P u) ∧
    (0 < 2 * d * (d ^ 2 + 2 * d * p * uLo + p ^ 2 * uLo ^ 2 + 4 * uLo ^ 4) -
         2 * kHi * uHi ^ 3 * (2 * d + P.beta * p * uHi / (1 + P.beta)) →
      0 < routhH2 P u) ∧
    (2 * d * (d ^ 2 + 2 * d * p * uHi + p ^ 2 * uHi ^ 2 + 4 * uHi ^ 4) -
       2 * kLo * uLo ^ 3 * (2 * d + P.beta * p * uLo / (1 + P.beta)) < 0 →
      routhH2 P u < 0) := by
  dsimp only
  have hu : 0 < u := lt_trans huLo h1
  have huHi : 0 < uHi := lt_trans hu h2
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hb1 : 0 < 1 + P.beta := one_add_beta_pos hP.2.2.1
  have hb1_ne : 1 + P.beta ≠ 0 := ne_of_gt hb1
  have hd : 0 < dEff P := dEff_pos hP
  have hp : 0 < pEff P := pEff_pos hP
  have hk_pos : 0 < kCoupling P := lt_trans hkLo hk1
  have hkHi_pos : 0 < kHi := lt_trans hk_pos hk2
  have hu2_lo : uLo ^ 2 < u ^ 2 := pow_lt_pow_left₀ h1 (le_of_lt huLo) (by norm_num)
  have hu2_hi : u ^ 2 < uHi ^ 2 := pow_lt_pow_left₀ h2 (le_of_lt hu) (by norm_num)
  have hu3_lo : uLo ^ 3 < u ^ 3 := pow_lt_pow_left₀ h1 (le_of_lt huLo) (by norm_num)
  have hu3_hi : u ^ 3 < uHi ^ 3 := pow_lt_pow_left₀ h2 (le_of_lt hu) (by norm_num)
  have hu4_lo : uLo ^ 4 < u ^ 4 := pow_lt_pow_left₀ h1 (le_of_lt huLo) (by norm_num)
  have hu4_hi : u ^ 4 < uHi ^ 4 := pow_lt_pow_left₀ h2 (le_of_lt hu) (by norm_num)
  have hku_hi : kCoupling P * u ^ 3 < kHi * uHi ^ 3 :=
    mul_lt_mul hk2 (le_of_lt hu3_hi) (pow_pos hu 3) (le_of_lt hkHi_pos)
  have hku_lo : kLo * uLo ^ 3 < kCoupling P * u ^ 3 :=
    mul_lt_mul hk1 (le_of_lt hu3_lo) (pow_pos huLo 3) (le_of_lt hk_pos)
  have hH2_num : u ^ 3 * routhH2 P u =
      2 * dEff P * (dEff P ^ 2 + 2 * dEff P * pEff P * u + pEff P ^ 2 * u ^ 2 + 4 * u ^ 4) -
      2 * kCoupling P * u ^ 3 * (2 * dEff P + P.beta * pEff P * u / (1 + P.beta)) := by
    have hfac := (solution_jacobian_routh_hurwitz_and_exact_hopf_curve P hP).2.2.2.2.2.1 u hu
    rw [hfac.1]
    field_simp [hu_ne, hb1_ne]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro hlb
    have hc3_num : u ^ 2 * charC3 P u =
        pEff P * (dEff P ^ 2 + 4 * u ^ 4 - 2 * kCoupling P * u ^ 3 / (1 + P.beta)) := by
      unfold charC3; field_simp [hu_ne, hb1_ne]
    have hdiv : 2 * kCoupling P * u ^ 3 / (1 + P.beta) < 2 * kHi * uHi ^ 3 / (1 + P.beta) :=
      div_lt_div_of_pos_right (by linarith [hku_hi]) hb1
    have hbr : 0 < dEff P ^ 2 + 4 * u ^ 4 - 2 * kCoupling P * u ^ 3 / (1 + P.beta) := by linarith
    exact pos_of_mul_pos_right (by rw [hc3_num]; exact mul_pos hp hbr) (sq_nonneg u)
  · intro hlb
    have h1' : 2 * dEff P * pEff P * uLo < 2 * dEff P * pEff P * u :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h2' : pEff P ^ 2 * uLo ^ 2 < pEff P ^ 2 * u ^ 2 :=
      mul_lt_mul_of_pos_left hu2_lo (sq_pos_of_pos hp)
    have hP_inc : 2 * dEff P * (dEff P ^ 2 + 2 * dEff P * pEff P * uLo + pEff P ^ 2 * uLo ^ 2 + 4 * uLo ^ 4) <
        2 * dEff P * (dEff P ^ 2 + 2 * dEff P * pEff P * u + pEff P ^ 2 * u ^ 2 + 4 * u ^ 4) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hA_inc : 2 * dEff P + P.beta * pEff P * u / (1 + P.beta) ≤
        2 * dEff P + P.beta * pEff P * uHi / (1 + P.beta) := by
      have hcoef : 0 ≤ P.beta * pEff P / (1 + P.beta) :=
        div_nonneg (mul_nonneg hP.2.2.1 (le_of_lt hp)) (le_of_lt hb1)
      have hmul : (P.beta * pEff P / (1 + P.beta)) * u ≤ (P.beta * pEff P / (1 + P.beta)) * uHi :=
        mul_le_mul_of_nonneg_left (le_of_lt h2) hcoef
      linarith [show P.beta * pEff P * u / (1 + P.beta) = (P.beta * pEff P / (1 + P.beta)) * u by ring,
                show P.beta * pEff P * uHi / (1 + P.beta) = (P.beta * pEff P / (1 + P.beta)) * uHi by ring]
    have hA_pos : 0 < 2 * dEff P + P.beta * pEff P * u / (1 + P.beta) := by
      have : 0 ≤ P.beta * pEff P * u / (1 + P.beta) :=
        div_nonneg (mul_nonneg (mul_nonneg hP.2.2.1 (le_of_lt hp)) (le_of_lt hu)) (le_of_lt hb1)
      linarith
    have hN_lt : 2 * kCoupling P * u ^ 3 * (2 * dEff P + P.beta * pEff P * u / (1 + P.beta)) <
        2 * kHi * uHi ^ 3 * (2 * dEff P + P.beta * pEff P * uHi / (1 + P.beta)) := by
      have h1m : (2 * kCoupling P * u ^ 3) < (2 * kHi * uHi ^ 3) := by linarith [hku_hi]
      have h2m : 0 < 2 * kHi * uHi ^ 3 := by positivity
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1m hA_pos)
        (mul_le_mul_of_nonneg_left hA_inc (le_of_lt h2m))
    exact pos_of_mul_pos_right (by rw [hH2_num]; linarith) (le_of_lt (pow_pos hu 3))
  · intro hub
    have h1' : 2 * dEff P * pEff P * u < 2 * dEff P * pEff P * uHi :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    have h2' : pEff P ^ 2 * u ^ 2 < pEff P ^ 2 * uHi ^ 2 :=
      mul_lt_mul_of_pos_left hu2_hi (sq_pos_of_pos hp)
    have hP_inc : 2 * dEff P * (dEff P ^ 2 + 2 * dEff P * pEff P * u + pEff P ^ 2 * u ^ 2 + 4 * u ^ 4) <
        2 * dEff P * (dEff P ^ 2 + 2 * dEff P * pEff P * uHi + pEff P ^ 2 * uHi ^ 2 + 4 * uHi ^ 4) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hA_inc : 2 * dEff P + P.beta * pEff P * uLo / (1 + P.beta) ≤
        2 * dEff P + P.beta * pEff P * u / (1 + P.beta) := by
      have hcoef : 0 ≤ P.beta * pEff P / (1 + P.beta) :=
        div_nonneg (mul_nonneg hP.2.2.1 (le_of_lt hp)) (le_of_lt hb1)
      have hmul : (P.beta * pEff P / (1 + P.beta)) * uLo ≤ (P.beta * pEff P / (1 + P.beta)) * u :=
        mul_le_mul_of_nonneg_left (le_of_lt h1) hcoef
      linarith [show P.beta * pEff P * uLo / (1 + P.beta) = (P.beta * pEff P / (1 + P.beta)) * uLo by ring,
                show P.beta * pEff P * u / (1 + P.beta) = (P.beta * pEff P / (1 + P.beta)) * u by ring]
    have hA_lo_pos : 0 < 2 * dEff P + P.beta * pEff P * uLo / (1 + P.beta) := by
      have : 0 ≤ P.beta * pEff P * uLo / (1 + P.beta) :=
        div_nonneg (mul_nonneg (mul_nonneg hP.2.2.1 (le_of_lt hp)) (le_of_lt huLo)) (le_of_lt hb1)
      linarith
    have hN_gt : 2 * kLo * uLo ^ 3 * (2 * dEff P + P.beta * pEff P * uLo / (1 + P.beta)) <
        2 * kCoupling P * u ^ 3 * (2 * dEff P + P.beta * pEff P * u / (1 + P.beta)) := by
      have h1m : 2 * kLo * uLo ^ 3 < 2 * kCoupling P * u ^ 3 := by linarith [hku_lo]
      have h2m : 0 < 2 * kCoupling P * u ^ 3 := by positivity
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1m hA_lo_pos)
        (mul_le_mul_of_nonneg_left hA_inc (le_of_lt h2m))
    exact neg_of_mul_neg_right (by rw [hH2_num]; linarith) (le_of_lt (pow_pos hu 3))

/-- **Theorem 7 (Published Figure Witnesses & Verbatim Erratum 2 on Main Text L843)**:
    Machine-verified stability and instability proofs at exact published parameters of
    Pietras, Clusella & Montbrió (2024):
    1. **Fig. 1**: `a_j^* = 50/3` and `τ = 50/3 ms` at `β = 5, I_j = 20, τ_a = 100 ms`.
    2. **Fig. 4 & Fig. 6 Yellow Star (`β = 1, J = 10, η̄ = -1.74`)**: unique positive equilibrium
       with `u* ∈ (396/1000, 399/1000)` that is **strictly locally asymptotically stable**
       (`∀ z, det(z I - M) = 0 → Re(z) < 0`).
    3. **Fig. 4 & Fig. 6 Black Star (`β = 1, J = 10, η̄ = 0`)**: unique positive equilibrium
       with `u* ∈ (159/100, 162/100)` that is **strictly Hopf-unstable**
       (`∃ z, det(z I - M) = 0 ∧ Re(z) > 0`), refuting L841–843's claim that starting at `η̄ = 0`
       converges to an asynchronous fixed point.
    4. **Verbatim Erratum 2 (Main Text L843 `β = 1, J = 10, η̄ = +1.74`)**: unique positive
       equilibrium with `u* ∈ (202/100, 204/100)` that is **strictly locally asymptotically stable**
       (`∀ z, det(z I - M) = 0 → Re(z) < 0`), proving L843's claimed step `η̄: 0 → +1.74`
       inverts the true Fig. 6 caption protocol (`-1.74 → 0 → -1.74`).
    5. **Appendix B Figs. S1–S2 (`β = 1/3`)**: proves `9 < J_cusp(1/3, 1) < 20`, proves strict
       Hopf instability inside the Fig. S2 oscillatory window (`J = 9, η̄ = -1.6`, `u* ∈ (1.272, 1.279)`),
       proves strict linear stability outside it (`J = 9, η̄ = -1.4`, `u* ∈ (1.480, 1.488)`),
       and proves the exact horizontal asymptote hierarchy
       `J_H^∞(β=1) = 20 π < J_H^∞(β=1/2) = 160 π / 3 < J_H^∞(β=1/3) = 90 π`. -/
theorem solution_published_figures_witnesses_and_erratum2_fig6 :
    -- (1) Fig. 1 exact steady state & effective adaptation time constant
    (singleNeuronAFP witnessFig1.beta witnessFig1.etaBar = 50 / 3 ∧
      tauEff witnessFig1 = 50 / 3) ∧
    -- (2) Fig. 4 & Fig. 6 Yellow Star (η̄ = -1.74): unique stable LAS equilibrium
    (∃! u : ℝ, 0 < u ∧ eqResidualU witnessFig4_YellowStar u = 0 ∧
      (396 / 1000 : ℝ) < u ∧ u < (399 / 1000 : ℝ) ∧
      ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (jac3Dimless witnessFig4_YellowStar u).map Complex.ofReal) = 0 → z.re < 0) ∧
    -- (3) Fig. 4 & Fig. 6 Black Star (η̄ = 0): unique Hopf-unstable equilibrium
    (∃! u : ℝ, 0 < u ∧ eqResidualU witnessFig4_BlackStar u = 0 ∧
      (159 / 100 : ℝ) < u ∧ u < (162 / 100 : ℝ) ∧
      ∃ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (jac3Dimless witnessFig4_BlackStar u).map Complex.ofReal) = 0 ∧ 0 < z.re) ∧
    -- (4) Verbatim Erratum 2 (Main Text L843 η̄ = +1.74): unique STABLE equilibrium
    (∃! u : ℝ, 0 < u ∧ eqResidualU witnessFig6_ErrText u = 0 ∧
      (202 / 100 : ℝ) < u ∧ u < (204 / 100 : ℝ) ∧
      ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (jac3Dimless witnessFig6_ErrText u).map Complex.ofReal) = 0 → z.re < 0) ∧
    -- (5) Appendix B Figs. S1-S2 (β = 1/3): cusp bounds, Fig. S2 Hopf window & asymptote hierarchy
    ((9 : ℝ) < JCusp (1 / 3) 1 ∧ JCusp (1 / 3) 1 < (20 : ℝ)) ∧
    (∃! u : ℝ, 0 < u ∧ eqResidualU witnessFigS2_Osc u = 0 ∧
      (1272 / 1000 : ℝ) < u ∧ u < (1279 / 1000 : ℝ) ∧
      ∃ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (jac3Dimless witnessFigS2_Osc u).map Complex.ofReal) = 0 ∧ 0 < z.re) ∧
    (∃! u : ℝ, 0 < u ∧ eqResidualU witnessFigS2_Stable u = 0 ∧
      (1480 / 1000 : ℝ) < u ∧ u < (1488 / 1000 : ℝ) ∧
      ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (jac3Dimless witnessFigS2_Stable u).map Complex.ofReal) = 0 → z.re < 0) ∧
    (JHopfAsymp witnessFig4_BlackStar = 20 * Real.pi ∧
      JHopfAsymp { witnessFig4_BlackStar with beta := 1 / 2 } = 160 * Real.pi / 3 ∧
      JHopfAsymp witnessFigS2_Osc = 90 * Real.pi ∧
      JHopfAsymp witnessFig4_BlackStar <
        JHopfAsymp { witnessFig4_BlackStar with beta := 1 / 2 } ∧
      JHopfAsymp { witnessFig4_BlackStar with beta := 1 / 2 } <
        JHopfAsymp witnessFigS2_Osc) := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Cusp bounds for β = 1 (`10 < JCusp 1 1`) and β = 1/3 (`9 < JCusp (1/3) 1 < 20`)
  have hJC_b1_gt10 : (10 : ℝ) < JCusp 1 1 := by
    have h4 := JCusp_pow4_eq 1 1 (by norm_num) (by norm_num)
    have hJC_pos : 0 < JCusp 1 1 := by
      unfold JCusp
      exact div_pos (by positivity) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have hpi4 : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
    have hpow4 : (10 : ℝ) ^ 4 < JCusp 1 1 ^ 4 := by rw [h4]; nlinarith
    have hpow2 : (10 : ℝ) ^ 2 < JCusp 1 1 ^ 2 := by nlinarith [sq_nonneg (JCusp 1 1)]
    nlinarith
  have hJC_b13_bounds : (9 : ℝ) < JCusp (1 / 3) 1 ∧ JCusp (1 / 3) 1 < (20 : ℝ) := by
    have h4 := JCusp_pow4_eq (1 / 3) 1 (by norm_num) (by norm_num)
    have hJC_pos : 0 < JCusp (1 / 3) 1 := by
      unfold JCusp
      exact div_pos (by positivity) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have hpi4_lo : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
    have hpi4_hi : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_lt (le_of_lt hpi_pos) (by norm_num)
    constructor
    · have hpow4 : (9 : ℝ) ^ 4 < JCusp (1 / 3) 1 ^ 4 := by rw [h4]; nlinarith
      have hpow2 : (9 : ℝ) ^ 2 < JCusp (1 / 3) 1 ^ 2 := by nlinarith [sq_nonneg (JCusp (1 / 3) 1)]
      nlinarith
    · have hpow4 : JCusp (1 / 3) 1 ^ 4 < (20 : ℝ) ^ 4 := by rw [h4]; nlinarith
      have hpow2 : JCusp (1 / 3) 1 ^ 2 < (20 : ℝ) ^ 2 := by nlinarith [sq_nonneg (JCusp (1 / 3) 1)]
      nlinarith
  -- Bounds on `k = 10 / π` and `k = 9 / π`
  have hk10_lo : (10 / 3.1416 : ℝ) < 10 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
  have hk10_hi : 10 / Real.pi < (10 / 3.1415 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  have hk9_lo : (9 / 3.1416 : ℝ) < 9 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
  have hk9_hi : 9 / Real.pi < (9 / 3.1415 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  have hP_y : ParamsPos witnessFig4_YellowStar := adapt_to_pos nonvacuous.2.1
  have hP_b : ParamsPos witnessFig4_BlackStar := adapt_to_pos nonvacuous.2.2.1
  have hP_e : ParamsPos witnessFig6_ErrText := adapt_to_pos nonvacuous.2.2.2.1
  have hP_so : ParamsPos witnessFigS2_Osc := adapt_to_pos nonvacuous.2.2.2.2.1
  have hP_ss : ParamsPos witnessFigS2_Stable := adapt_to_pos nonvacuous.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, hJC_b13_bounds, ?_, ?_, ?_⟩
  · -- (1) Fig. 1 exact witness
    unfold singleNeuronAFP tauEff witnessFig1; norm_num
  · -- (2) Fig. 4 / Fig. 6 Yellow Star (η̄ = -1.74): unique stable equilibrium in (0.396, 0.399)
    have hGlo : eqResidualU witnessFig4_YellowStar (396 / 1000) < 0 := by
      unfold eqResidualU witnessFig4_YellowStar dEff kCoupling; nlinarith [hk10_lo]
    have hGhi : 0 < eqResidualU witnessFig4_YellowStar (399 / 1000) := by
      unfold eqResidualU witnessFig4_YellowStar dEff kCoupling; nlinarith [hk10_hi]
    obtain ⟨u, ⟨hu_pos, hu0, h1, h2⟩, huniq⟩ := bracket_equilibrium_in witnessFig4_YellowStar hP_y
      (le_of_lt hJC_b1_gt10) (by norm_num) (by norm_num) hGlo hGhi
    have hbnd := interval_c3_H2_bounds witnessFig4_YellowStar hP_y (by norm_num) h1 h2
      (by unfold kCoupling witnessFig4_YellowStar; exact hk10_lo)
      (by unfold kCoupling witnessFig4_YellowStar; exact hk10_hi)
      (by norm_num)
    have hc3 : 0 < charC3 witnessFig4_YellowStar u := hbnd.1 (by
      unfold dEff witnessFig4_YellowStar; norm_num)
    have hH2 : 0 < routhH2 witnessFig4_YellowStar u := hbnd.2.1 (by
      unfold dEff pEff muRatio witnessFig4_YellowStar; norm_num)
    have hstab := (solution_jacobian_routh_hurwitz_and_exact_hopf_curve
      witnessFig4_YellowStar hP_y).2.2.1 u hu_pos hc3 hH2
    refine ⟨u, ⟨hu_pos, hu0, h1, h2, hstab⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'0, h1', h2', _⟩
    exact huniq u' ⟨hu'_pos, hu'0, h1', h2'⟩
  · -- (3) Fig. 4 / Fig. 6 Black Star (η̄ = 0): unique Hopf-unstable equilibrium in (1.59, 1.62)
    have hGlo : eqResidualU witnessFig4_BlackStar (159 / 100) < 0 := by
      unfold eqResidualU witnessFig4_BlackStar dEff kCoupling; nlinarith [hk10_lo]
    have hGhi : 0 < eqResidualU witnessFig4_BlackStar (162 / 100) := by
      unfold eqResidualU witnessFig4_BlackStar dEff kCoupling; nlinarith [hk10_hi]
    obtain ⟨u, ⟨hu_pos, hu0, h1, h2⟩, huniq⟩ := bracket_equilibrium_in witnessFig4_BlackStar hP_b
      (le_of_lt hJC_b1_gt10) (by norm_num) (by norm_num) hGlo hGhi
    have hbnd := interval_c3_H2_bounds witnessFig4_BlackStar hP_b (by norm_num) h1 h2
      (by unfold kCoupling witnessFig4_BlackStar; exact hk10_lo)
      (by unfold kCoupling witnessFig4_BlackStar; exact hk10_hi)
      (by norm_num)
    have hc3 : 0 < charC3 witnessFig4_BlackStar u := hbnd.1 (by
      unfold dEff witnessFig4_BlackStar; norm_num)
    have hH2 : routhH2 witnessFig4_BlackStar u < 0 := hbnd.2.2 (by
      unfold dEff pEff muRatio witnessFig4_BlackStar; norm_num)
    have hunst := (solution_jacobian_routh_hurwitz_and_exact_hopf_curve
      witnessFig4_BlackStar hP_b).2.2.2.1 u hu_pos hc3 hH2
    refine ⟨u, ⟨hu_pos, hu0, h1, h2, hunst⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'0, h1', h2', _⟩
    exact huniq u' ⟨hu'_pos, hu'0, h1', h2'⟩
  · -- (4) Verbatim Erratum 2 (Main Text L843 η̄ = +1.74): unique STABLE equilibrium in (2.02, 2.04)
    have hGlo : eqResidualU witnessFig6_ErrText (202 / 100) < 0 := by
      unfold eqResidualU witnessFig6_ErrText dEff kCoupling; nlinarith [hk10_lo]
    have hGhi : 0 < eqResidualU witnessFig6_ErrText (204 / 100) := by
      unfold eqResidualU witnessFig6_ErrText dEff kCoupling; nlinarith [hk10_hi]
    obtain ⟨u, ⟨hu_pos, hu0, h1, h2⟩, huniq⟩ := bracket_equilibrium_in witnessFig6_ErrText hP_e
      (le_of_lt hJC_b1_gt10) (by norm_num) (by norm_num) hGlo hGhi
    have hbnd := interval_c3_H2_bounds witnessFig6_ErrText hP_e (by norm_num) h1 h2
      (by unfold kCoupling witnessFig6_ErrText; exact hk10_lo)
      (by unfold kCoupling witnessFig6_ErrText; exact hk10_hi)
      (by norm_num)
    have hc3 : 0 < charC3 witnessFig6_ErrText u := hbnd.1 (by
      unfold dEff witnessFig6_ErrText; norm_num)
    have hH2 : 0 < routhH2 witnessFig6_ErrText u := hbnd.2.1 (by
      unfold dEff pEff muRatio witnessFig6_ErrText; norm_num)
    have hstab := (solution_jacobian_routh_hurwitz_and_exact_hopf_curve
      witnessFig6_ErrText hP_e).2.2.1 u hu_pos hc3 hH2
    refine ⟨u, ⟨hu_pos, hu0, h1, h2, hstab⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'0, h1', h2', _⟩
    exact huniq u' ⟨hu'_pos, hu'0, h1', h2'⟩
  · -- (5b) Fig. S2 oscillatory window (β = 1/3, J = 9, η̄ = -1.6): Hopf-unstable in (1.272, 1.279)
    have hGlo : eqResidualU witnessFigS2_Osc (1272 / 1000) < 0 := by
      unfold eqResidualU witnessFigS2_Osc dEff kCoupling; nlinarith [hk9_lo]
    have hGhi : 0 < eqResidualU witnessFigS2_Osc (1279 / 1000) := by
      unfold eqResidualU witnessFigS2_Osc dEff kCoupling; nlinarith [hk9_hi]
    obtain ⟨u, ⟨hu_pos, hu0, h1, h2⟩, huniq⟩ := bracket_equilibrium_in witnessFigS2_Osc hP_so
      (le_of_lt hJC_b13_bounds.1) (by norm_num) (by norm_num) hGlo hGhi
    have hbnd := interval_c3_H2_bounds witnessFigS2_Osc hP_so (by norm_num) h1 h2
      (by unfold kCoupling witnessFigS2_Osc; exact hk9_lo)
      (by unfold kCoupling witnessFigS2_Osc; exact hk9_hi)
      (by norm_num)
    have hc3 : 0 < charC3 witnessFigS2_Osc u := hbnd.1 (by
      unfold dEff witnessFigS2_Osc; norm_num)
    have hH2 : routhH2 witnessFigS2_Osc u < 0 := hbnd.2.2 (by
      unfold dEff pEff muRatio witnessFigS2_Osc; norm_num)
    have hunst := (solution_jacobian_routh_hurwitz_and_exact_hopf_curve
      witnessFigS2_Osc hP_so).2.2.2.1 u hu_pos hc3 hH2
    refine ⟨u, ⟨hu_pos, hu0, h1, h2, hunst⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'0, h1', h2', _⟩
    exact huniq u' ⟨hu'_pos, hu'0, h1', h2'⟩
  · -- (5c) Fig. S2 stable PS (β = 1/3, J = 9, η̄ = -1.4): locally asymptotically stable in (1.480, 1.488)
    have hGlo : eqResidualU witnessFigS2_Stable (1480 / 1000) < 0 := by
      unfold eqResidualU witnessFigS2_Stable dEff kCoupling; nlinarith [hk9_lo]
    have hGhi : 0 < eqResidualU witnessFigS2_Stable (1488 / 1000) := by
      unfold eqResidualU witnessFigS2_Stable dEff kCoupling; nlinarith [hk9_hi]
    obtain ⟨u, ⟨hu_pos, hu0, h1, h2⟩, huniq⟩ := bracket_equilibrium_in witnessFigS2_Stable hP_ss
      (le_of_lt hJC_b13_bounds.1) (by norm_num) (by norm_num) hGlo hGhi
    have hbnd := interval_c3_H2_bounds witnessFigS2_Stable hP_ss (by norm_num) h1 h2
      (by unfold kCoupling witnessFigS2_Stable; exact hk9_lo)
      (by unfold kCoupling witnessFigS2_Stable; exact hk9_hi)
      (by norm_num)
    have hc3 : 0 < charC3 witnessFigS2_Stable u := hbnd.1 (by
      unfold dEff witnessFigS2_Stable; norm_num)
    have hH2 : 0 < routhH2 witnessFigS2_Stable u := hbnd.2.1 (by
      unfold dEff pEff muRatio witnessFigS2_Stable; norm_num)
    have hstab := (solution_jacobian_routh_hurwitz_and_exact_hopf_curve
      witnessFigS2_Stable hP_ss).2.2.1 u hu_pos hc3 hH2
    refine ⟨u, ⟨hu_pos, hu0, h1, h2, hstab⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'0, h1', h2', _⟩
    exact huniq u' ⟨hu'_pos, hu'0, h1', h2'⟩
  · -- (5d) Exact horizontal asymptote hierarchy
    have h1 : JHopfAsymp witnessFig4_BlackStar = 20 * Real.pi := by
      unfold JHopfAsymp witnessFig4_BlackStar; ring
    have h2 : JHopfAsymp { witnessFig4_BlackStar with beta := 1 / 2 } = 160 * Real.pi / 3 := by
      unfold JHopfAsymp witnessFig4_BlackStar; ring
    have h3 : JHopfAsymp witnessFigS2_Osc = 90 * Real.pi := by
      unfold JHopfAsymp witnessFigS2_Osc; ring
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [h1, h2]; linarith
    · rw [h2, h3]; linarith

end

end BioProblems.AdaptiveQIFMeanField
