import BioProblems.Statements.NextGenNeuralMassWholeBrainFC
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Formal Proofs for Next-Generation Neural Mass Whole-Brain Functional Connectivity

Machine-verified Lean 4.33.1 + Mathlib proofs of 8 core theorem suites and 4 published-paper
errata audits for Forrester et al. (2024), *PLoS Computational Biology* 20(12): e1012647
(PMC11651611, PMID:39637233, Eqs. (1)–(27)):

1. `solution_alpha_synapse_and_mobius_equivalence` (Eqs. (1)–(6), line 54)
2. `solution_positive_invariance_and_gap_junction_cusp` (Eqs. (4)–(5))
3. `solution_local_jacobian_trace_and_gap_junction_instability` (Eqs. (4)–(5), (7)–(9), (23))
4. `solution_meg_gim_bounds_invariance_and_eq12_erratum` (Eqs. (11)–(15))
5. `solution_balloon_windkessel_stability_and_fc_metrics` (Eqs. (17)–(19))
6. `solution_network_steady_state_and_eq24_erratum` (Eqs. (20)–(24))
7. `solution_master_stability_kronecker_block_diag_and_line199_erratum` (Eqs. (25)–(27), line 199)
8. `solution_row_normalized_connectome_real_spectrum_and_rank1_msf` (Line 93, Eqs. (20), (27))
-/

namespace BioProblems.NextGenNeuralMassWholeBrainFC

noncomputable section

open Finset Matrix
open scoped Kronecker

/-! ### Helper lemmas -/

private lemma hasDerivAt_alphaKernel (α t : ℝ) :
    HasDerivAt (alphaKernel α) (alphaKernelDeriv α t) t := by
  have h1 : HasDerivAt (fun x : ℝ => α ^ 2 * x) (α ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (α ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t := by
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    exact hlin.exp
  have hmul : HasDerivAt (fun x : ℝ => α ^ 2 * x * Real.exp (-α * x))
      (α ^ 2 * Real.exp (-α * t) + α ^ 2 * t * (Real.exp (-α * t) * (-α))) t :=
    h1.mul h2
  change HasDerivAt (fun x : ℝ => α ^ 2 * x * Real.exp (-α * x))
    (α ^ 2 * (1 - α * t) * Real.exp (-α * t)) t
  convert hmul using 1
  ring

private lemma hasDerivAt_alphaKernelDeriv (α t : ℝ) :
    HasDerivAt (alphaKernelDeriv α) (alphaKernelDeriv2 α t) t := by
  have h1 : HasDerivAt (fun x : ℝ => α ^ 2 * (1 - α * x)) (α ^ 2 * (-α)) t := by
    have ha : HasDerivAt (fun x : ℝ => α * x) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hlin : HasDerivAt (fun x : ℝ => 1 - α * x) (-α) t := by
      simpa using ha.const_sub 1
    exact hlin.const_mul (α ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t := by
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    exact hlin.exp
  have hmul : HasDerivAt (fun x : ℝ => α ^ 2 * (1 - α * x) * Real.exp (-α * x))
      (α ^ 2 * (-α) * Real.exp (-α * t) + α ^ 2 * (1 - α * t) * (Real.exp (-α * t) * (-α))) t :=
    h1.mul h2
  change HasDerivAt (fun x : ℝ => α ^ 2 * (1 - α * x) * Real.exp (-α * x))
    (α ^ 3 * (α * t - 2) * Real.exp (-α * t)) t
  convert hmul using 1
  ring

private lemma hasDerivAt_alphaLaplaceAntideriv (α lam t : ℝ) (hsum : α + lam ≠ 0) :
    HasDerivAt (alphaLaplaceAntideriv α lam) (α ^ 2 * t * Real.exp (-(α + lam) * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => -((α + lam) * x + 1) * (α / (α + lam)) ^ 2)
      (-(α + lam) * (α / (α + lam)) ^ 2) t := by
    have ha : HasDerivAt (fun x : ℝ => (α + lam) * x) (α + lam) t := by
      simpa using (hasDerivAt_id t).const_mul (α + lam)
    have hlin : HasDerivAt (fun x : ℝ => (α + lam) * x + 1) (α + lam) t :=
      ha.add_const (1 : ℝ)
    exact (hlin.neg).mul_const ((α / (α + lam)) ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(α + lam) * x))
      (Real.exp (-(α + lam) * t) * (-(α + lam))) t := by
    have hlin : HasDerivAt (fun x : ℝ => -(α + lam) * x) (-(α + lam)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(α + lam))
    exact hlin.exp
  have hmul := h1.mul h2
  have hfun : alphaLaplaceAntideriv α lam =
      (fun x => -((α + lam) * x + 1) * (α / (α + lam)) ^ 2) *
        (fun x => Real.exp (-(α + lam) * x)) := by
    ext x; rfl
  have hder : α ^ 2 * t * Real.exp (-(α + lam) * t) =
      -(α + lam) * (α / (α + lam)) ^ 2 * Real.exp (-(α + lam) * t) +
        -((α + lam) * t + 1) * (α / (α + lam)) ^ 2 *
          (Real.exp (-(α + lam) * t) * -(α + lam)) := by
    field_simp [hsum]
    ring
  rw [hfun, hder]
  exact hmul

private lemma mobius_denom_ne_zero_of_re_pos {W : ℂ} (hW : 0 < W.re) :
    (1 : ℂ) + starRingEnd ℂ W ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private lemma mobius_denom_ne_zero_of_normSq_lt_one {Z : ℂ} (hZ : Complex.normSq Z < 1) :
    (1 : ℂ) + starRingEnd ℂ Z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  have hns : Complex.normSq Z = Z.re * Z.re + Z.im * Z.im := by
    simp [Complex.normSq_apply]
  nlinarith

private lemma normSq_one_add_conj (W : ℂ) :
    Complex.normSq (1 + starRingEnd ℂ W) = (1 + W.re) ^ 2 + W.im ^ 2 := by
  simp [Complex.normSq_apply]
  ring

private lemma normSq_one_sub_conj (W : ℂ) :
    Complex.normSq (1 - starRingEnd ℂ W) = (1 - W.re) ^ 2 + W.im ^ 2 := by
  simp [Complex.normSq_apply]
  ring

private lemma normSq_one_add (Z : ℂ) :
    Complex.normSq (1 + Z) = (1 + Z.re) ^ 2 + Z.im ^ 2 := by
  simp [Complex.normSq_apply]
  ring

private lemma mobius_involution {W : ℂ} (h1 : 1 + starRingEnd ℂ W ≠ 0) :
    mobiusMap (mobiusMap W) = W := by
  have hconj : starRingEnd ℂ (mobiusMap W) = (1 - W) / (1 + W) := by
    simp [mobiusMap]
  have h1' : (1 : ℂ) + W ≠ 0 := by
    intro h0
    apply h1
    have := congrArg (starRingEnd ℂ) h0
    simpa using this
  change (1 - starRingEnd ℂ (mobiusMap W)) / (1 + starRingEnd ℂ (mobiusMap W)) = W
  rw [hconj]
  field_simp [h1']
  ring

/-! ### Theorem 1: Alpha-synapse operator, Eq. (2)–(3) rescaling audit & Mobius ODE equivalence -/

/-- Theorem 1 (Eqs. (1)–(6), line 54):
    1. Alpha-synapse Green's function satisfies `Q eta = 0` on `t > 0`, attains its unique
       global maximum at `t = 1/alpha` with value `alpha / e`, and has exact Laplace transform
       antiderivative yielding `(1 + lam/alpha)^{-2}` (`1` at `lam = 0`).
    2. Unstated rescaling audit between Eq. (2)–(3) (`Q g_raw = R`) and Eq. (4)–(5)
       (`Q g = kappa_s R`): `g = kappa_s * g_raw, s = kappa_s * s_raw` maps the unscaled
       equations identically onto Eqs. (4)–(5).
    3. Exact anti-conformal Mobius involution `mobiusMap` bijects `{Re W > 0}` onto `{|Z| < 1}`
       with exact firing-rate and voltage inversion formulas.
    4. Exact algebraic equivalence between the `(R, V)` Eqs. (4)–(5), the complex `W`-ODE,
       and the Kuramoto `Z`-ODE with gap-junction synchronization term. -/
theorem solution_alpha_synapse_and_mobius_equivalence
    (p : SinglePopParams) :
    (∀ t : ℝ,
      HasDerivAt (alphaKernel p.α) (alphaKernelDeriv p.α t) t ∧
      HasDerivAt (alphaKernelDeriv p.α) (alphaKernelDeriv2 p.α t) t ∧
      alphaOperatorApply p.α (alphaKernel p.α t) (alphaKernelDeriv p.α t)
        (alphaKernelDeriv2 p.α t) = 0) ∧
    (alphaKernel p.α (1 / p.α) = p.α * Real.exp (-1) ∧
      ∀ t : ℝ, t ≠ 1 / p.α → alphaKernel p.α t < p.α * Real.exp (-1)) ∧
    (∀ lam : ℝ, 0 < p.α + lam →
      (∀ t : ℝ, HasDerivAt (alphaLaplaceAntideriv p.α lam)
        (p.α ^ 2 * t * Real.exp (-(p.α + lam) * t)) t) ∧
      -alphaLaplaceAntideriv p.α lam 0 = (1 + lam / p.α)⁻¹ ^ 2) ∧
    (∀ R V gRaw sRaw : ℝ,
      singlePopRhsR p R V (p.κs * gRaw) = singlePopUnscaledRhsR p R V gRaw ∧
      singlePopRhsV p R V (p.κs * gRaw) = singlePopUnscaledRhsV p R V gRaw ∧
      singlePopRhsG p (p.κs * gRaw) (p.κs * sRaw) = p.κs * singlePopUnscaledRhsG p gRaw sRaw ∧
      singlePopRhsS p R (p.κs * sRaw) = p.κs * singlePopUnscaledRhsS p R sRaw) ∧
    (∀ W : ℂ, 0 < W.re →
      1 + starRingEnd ℂ W ≠ 0 ∧
      Complex.normSq (mobiusMap W) < 1 ∧
      1 - Complex.normSq (mobiusMap W) = 4 * W.re / Complex.normSq (1 + starRingEnd ℂ W) ∧
      mobiusMap (mobiusMap W) = W) ∧
    (∀ Z : ℂ, Complex.normSq Z < 1 →
      1 + starRingEnd ℂ Z ≠ 0 ∧
      (mobiusMap Z).re = (1 - Complex.normSq Z) / Complex.normSq (1 + Z) ∧
      0 < (mobiusMap Z).re ∧
      (mobiusMap Z).im = 2 * Z.im / Complex.normSq (1 + Z) ∧
      mobiusMap (mobiusMap Z) = Z) ∧
    (∀ R V g : ℝ,
      ((Real.pi * p.τ * (p.τ * singlePopRhsR p R V g) : ℝ) : ℂ) +
        ((p.τ * singlePopRhsV p R V g : ℝ) : ℂ) * Complex.I = complexWRhs p R V g) ∧
    (∀ R V g : ℝ, 0 < R →
      let W := complexW p.τ R V
      let Z := mobiusMap W
      (-2 : ℂ) / (1 + starRingEnd ℂ W) ^ 2 * starRingEnd ℂ (complexWRhs p R V g) =
        kuramotoZRhs p g Z) := by
  have hα : p.α ≠ 0 := ne_of_gt p.hα
  have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨hasDerivAt_alphaKernel p.α t, hasDerivAt_alphaKernelDeriv p.α t, ?_⟩
    simp only [alphaOperatorApply, alphaKernel, alphaKernelDeriv, alphaKernelDeriv2]
    field_simp [hα]
    ring
  · constructor
    · simp only [alphaKernel]
      have h1 : -p.α * (1 / p.α) = -1 := by field_simp [hα]
      rw [h1]
      field_simp [hα]
    · intro t ht
      simp only [alphaKernel]
      have hne : p.α * t - 1 ≠ 0 := by
        intro h0
        apply ht
        have : p.α * t = 1 := by linarith
        field_simp [hα]
        linarith
      have hexp : p.α * t < Real.exp (p.α * t - 1) := by
        have hlt := Real.add_one_lt_exp hne
        linarith
      have hmul : p.α * t * Real.exp (-p.α * t) < Real.exp (p.α * t - 1) * Real.exp (-p.α * t) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
      have hcomb : Real.exp (p.α * t - 1) * Real.exp (-p.α * t) = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hcomb] at hmul
      have hmul2 : p.α * (p.α * t * Real.exp (-p.α * t)) < p.α * Real.exp (-1) :=
        mul_lt_mul_of_pos_left hmul p.hα
      linarith [show p.α ^ 2 * t * Real.exp (-p.α * t) =
        p.α * (p.α * t * Real.exp (-p.α * t)) by ring]
  · intro lam hsum
    have hsum_ne : p.α + lam ≠ 0 := ne_of_gt hsum
    refine ⟨fun t => hasDerivAt_alphaLaplaceAntideriv p.α lam t hsum_ne, ?_⟩
    simp only [alphaLaplaceAntideriv, mul_zero, zero_add, Real.exp_zero, mul_one]
    field_simp [hα, hsum_ne]
  · intro R V gRaw sRaw
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [singlePopRhsG, singlePopUnscaledRhsG]; ring
    · simp only [singlePopRhsS, singlePopUnscaledRhsS]; ring
  · intro W hW
    have hd1 : 1 + starRingEnd ℂ W ≠ 0 := mobius_denom_ne_zero_of_re_pos hW
    have hns_pos : 0 < Complex.normSq (1 + starRingEnd ℂ W) :=
      Complex.normSq_pos.mpr hd1
    have hns_eq : 1 - Complex.normSq (mobiusMap W) =
        4 * W.re / Complex.normSq (1 + starRingEnd ℂ W) := by
      simp only [mobiusMap, map_div₀]
      rw [normSq_one_sub_conj, normSq_one_add_conj]
      have hden_ne : (1 + W.re) ^ 2 + W.im ^ 2 ≠ 0 := by positivity
      field_simp [hden_ne]
      ring
    have hlt : Complex.normSq (mobiusMap W) < 1 := by
      have hpos : 0 < 4 * W.re / Complex.normSq (1 + starRingEnd ℂ W) := by positivity
      linarith
    exact ⟨hd1, hlt, hns_eq, mobius_involution hd1⟩
  · intro Z hZ
    have hd1 : 1 + starRingEnd ℂ Z ≠ 0 := mobius_denom_ne_zero_of_normSq_lt_one hZ
    have h1Z : (1 : ℂ) + Z ≠ 0 := by
      intro h0
      apply hd1
      have := congrArg (starRingEnd ℂ) h0
      simpa using this
    have hns_pos : 0 < Complex.normSq (1 + Z) := Complex.normSq_pos.mpr h1Z
    have hns_eq : Complex.normSq (1 + starRingEnd ℂ Z) = Complex.normSq (1 + Z) := by
      rw [normSq_one_add_conj, normSq_one_add]
    have hre : (mobiusMap Z).re = (1 - Complex.normSq Z) / Complex.normSq (1 + Z) := by
      simp only [mobiusMap, Complex.div_re, Complex.sub_re, Complex.one_re, Complex.conj_re,
        Complex.add_re, Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.add_im]
      rw [hns_eq, normSq_one_add, Complex.normSq_apply]
      have hden_ne : (1 + Z.re) ^ 2 + Z.im ^ 2 ≠ 0 := by
        simpa [normSq_one_add] using ne_of_gt hns_pos
      field_simp [hden_ne]
      ring
    have hre_pos : 0 < (mobiusMap Z).re := by
      rw [hre]
      have hnum : 0 < 1 - Complex.normSq Z := by linarith
      exact div_pos hnum hns_pos
    have him : (mobiusMap Z).im = 2 * Z.im / Complex.normSq (1 + Z) := by
      simp only [mobiusMap, Complex.div_im, Complex.sub_re, Complex.one_re, Complex.conj_re,
        Complex.add_re, Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.add_im]
      rw [hns_eq, normSq_one_add]
      have hden_ne : (1 + Z.re) ^ 2 + Z.im ^ 2 ≠ 0 := by
        simpa [normSq_one_add] using ne_of_gt hns_pos
      field_simp [hden_ne]
      ring
    exact ⟨hd1, hre, hre_pos, him, mobius_involution hd1⟩
  · intro R V g
    have hWsq : (complexW p.τ R V) ^ 2 =
        (((Real.pi * p.τ * R) ^ 2 - V ^ 2 : ℝ) : ℂ) +
        (((2 * (Real.pi * p.τ * R) * V : ℝ) : ℂ)) * Complex.I := by
      apply Complex.ext
      · simp [complexW, sq]
      · simp [complexW, sq]; ring
    rw [complexWRhs, hWsq]
    apply Complex.ext
    · simp only [singlePopRhsR, complexW,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hτ, Real.pi_ne_zero]
      ring
    · simp only [singlePopRhsV, complexW,
        Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hτ]
      ring
  · intro R V g hR
    dsimp only
    set W := complexW p.τ R V
    have hWre : 0 < W.re := by
      simp only [W, complexW, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      have hpos : 0 < Real.pi * p.τ * R := mul_pos (mul_pos Real.pi_pos p.hτ) hR
      linarith
    have hd1 : (1 : ℂ) + starRingEnd ℂ W ≠ 0 := mobius_denom_ne_zero_of_re_pos hWre
    have hd1' : (1 : ℂ) + W ≠ 0 := by
      intro h0
      apply hd1
      have := congrArg (starRingEnd ℂ) h0
      simpa using this
    have hconjZ : starRingEnd ℂ (mobiusMap W) = (1 - W) / (1 + W) := by
      simp [mobiusMap]
    have h1pZconj : (1 : ℂ) + starRingEnd ℂ (mobiusMap W) = 2 / (1 + W) := by
      rw [hconjZ]
      field_simp [hd1']
      ring
    have h1pZ : (1 : ℂ) + mobiusMap W = 2 / (1 + starRingEnd ℂ W) := by
      simp only [mobiusMap]
      field_simp [hd1]
      ring
    have hnsZ : ((Complex.normSq (mobiusMap W) : ℝ) : ℂ) =
        mobiusMap W * starRingEnd ℂ (mobiusMap W) := by
      rw [Complex.mul_conj]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    have hV : ((V : ℝ) : ℂ) = (W - starRingEnd ℂ W) / (2 * Complex.I) := by
      refine (eq_div_iff h2I).mpr ?_
      apply Complex.ext
      · simp [W, complexW]
      · simp [W, complexW]; ring
    have hW_eq : complexW p.τ R V = W := rfl
    simp only [kuramotoZRhs, complexWRhs, hW_eq, map_add, map_sub, map_mul, map_pow,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hnsZ, h1pZ, h1pZconj, hconjZ, hV]
    simp only [mobiusMap]
    field_simp [hd1, hd1', h2I]
    ring

/-! ### Theorem 2: Positive invariance, equilibrium existence & gap-junction cusp bistability -/

private lemma amgm4_poly (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h4 : 16 * (a + b) ^ 2 * (c + d) ^ 2 ≤ ((a + b) + (c + d)) ^ 4 := by
    have hab : 0 ≤ (a + b) * (c + d) := by positivity
    nlinarith [sq_nonneg (((a + b) + (c + d)) ^ 2 - 4 * (a + b) * (c + d)),
      sq_nonneg ((a + b) - (c + d))]
  have h5 : 16 * a * b * c * d ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  nlinarith

private lemma four_u4_plus_Delta2_ge (u Δ κv : ℝ) (hu : 0 < u) (hΔ : 0 < Δ) (hκv : 0 ≤ κv)
    (hcusp : 27 * κv ^ 4 ≤ 1024 * Δ ^ 2) :
    Δ * κv * u ≤ 4 * u ^ 4 + Δ ^ 2 := by
  have h4 := amgm4_poly (4 * u ^ 4) (Δ ^ 2 / 3) (Δ ^ 2 / 3) (Δ ^ 2 / 3)
    (by positivity) (by positivity) (by positivity) (by positivity)
  have hsum : 4 * u ^ 4 + Δ ^ 2 / 3 + Δ ^ 2 / 3 + Δ ^ 2 / 3 = 4 * u ^ 4 + Δ ^ 2 := by ring
  rw [hsum] at h4
  have hpow : (Δ * κv * u) ^ 4 ≤ (4 * u ^ 4 + Δ ^ 2) ^ 4 := by
    have hle : (Δ * κv * u) ^ 4 ≤ 256 * (4 * u ^ 4) * (Δ ^ 2 / 3) * (Δ ^ 2 / 3) * (Δ ^ 2 / 3) := by
      have hu4 : 0 ≤ Δ ^ 4 * u ^ 4 := by positivity
      have hmul : 27 * κv ^ 4 * (Δ ^ 4 * u ^ 4) ≤ 1024 * Δ ^ 2 * (Δ ^ 4 * u ^ 4) :=
        mul_le_mul_of_nonneg_right hcusp hu4
      linarith
    linarith
  have hA : 0 ≤ Δ * κv * u := by positivity
  have hB : 0 ≤ 4 * u ^ 4 + Δ ^ 2 := by positivity
  by_contra hlt
  push Not at hlt
  have hsq : (4 * u ^ 4 + Δ ^ 2) ^ 2 < (Δ * κv * u) ^ 2 := by nlinarith
  have hq : (4 * u ^ 4 + Δ ^ 2) ^ 4 < (Δ * κv * u) ^ 4 := by nlinarith
  linarith

private lemma four_u4_eq_of_amgm_eq (u Δ κv : ℝ) (hΔ : 0 < Δ)
    (hcusp : 27 * κv ^ 4 ≤ 1024 * Δ ^ 2)
    (heq : Δ * κv * u = 4 * u ^ 4 + Δ ^ 2) :
    4 * u ^ 4 = Δ ^ 2 / 3 := by
  set a : ℝ := 4 * u ^ 4
  set b : ℝ := Δ ^ 2 / 3
  have ha : 0 ≤ a := by positivity
  have hb : 0 < b := by positivity
  have hsum : a + 3 * b = 4 * u ^ 4 + Δ ^ 2 := by simp only [a, b]; ring
  have hpow_le : (a + 3 * b) ^ 4 ≤ 256 * a * b ^ 3 := by
    rw [hsum, ← heq]
    have hu4 : 0 ≤ Δ ^ 4 * u ^ 4 := by positivity
    have hmul : 27 * κv ^ 4 * (Δ ^ 4 * u ^ 4) ≤ 1024 * Δ ^ 2 * (Δ ^ 4 * u ^ 4) :=
      mul_le_mul_of_nonneg_right hcusp hu4
    have hrhs : 256 * a * b ^ 3 = (1024 / 27 : ℝ) * Δ ^ 6 * u ^ 4 := by
      simp only [a, b]; ring
    rw [hrhs]
    linarith
  have hstep1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hstep2 : 16 * (a + b) ^ 2 * (2 * b) ^ 2 ≤ (a + 3 * b) ^ 4 := by
    have hAB : a + 3 * b = (a + b) + (2 * b) := by ring
    rw [hAB]
    set X := a + b
    set Y := 2 * b
    have hX : 0 ≤ X := by linarith
    have hY : 0 ≤ Y := by linarith
    have hxy : 4 * X * Y ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    nlinarith [mul_nonneg hX hY]
  have hstep3 : 64 * b ^ 2 * (4 * a * b) ≤ 64 * b ^ 2 * (a + b) ^ 2 :=
    mul_le_mul_of_nonneg_left hstep1 (by positivity)
  have h256 : 64 * b ^ 2 * (4 * a * b) = 256 * a * b ^ 3 := by ring
  have h64 : 64 * b ^ 2 * (a + b) ^ 2 = 16 * (a + b) ^ 2 * (2 * b) ^ 2 := by ring
  have htight : 64 * b ^ 2 * (a + b) ^ 2 = 64 * b ^ 2 * (4 * a * b) := by linarith
  have hb2 : (64 * b ^ 2 : ℝ) ≠ 0 := by positivity
  have hcancel : (a + b) ^ 2 = 4 * a * b := mul_left_cancel₀ hb2 htight
  nlinarith [sq_nonneg (a - b)]

private lemma hasDerivAt_eqRateReduced (p : SinglePopParams) (R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (eqRateReduced p)
      (p.Δ * (p.κv * (Real.pi * p.τ * R) - p.Δ) / (2 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 3) +
        p.κs * p.vsyn - 2 * (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * R) R := by
  have hπτ : Real.pi * p.τ ≠ 0 := mul_ne_zero Real.pi_ne_zero (ne_of_gt p.hτ)
  have hden : 2 * Real.pi * p.τ * R ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt p.hτ)) hR
  have hinv : HasDerivAt (fun x : ℝ => p.Δ / (2 * Real.pi * p.τ * x))
      (-p.Δ / (2 * Real.pi * p.τ * R ^ 2)) R := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * p.τ * x) (2 * Real.pi * p.τ) R := by
      simpa using (hasDerivAt_id R).const_mul (2 * Real.pi * p.τ)
    have hq := (hlin.inv hden).const_mul p.Δ
    have hfun : (fun x : ℝ => p.Δ / (2 * Real.pi * p.τ * x)) =
        (fun y : ℝ => p.Δ * (fun x : ℝ => 2 * Real.pi * p.τ * x)⁻¹ y) := by
      ext x; exact div_eq_mul_inv _ _
    have hder : -p.Δ / (2 * Real.pi * p.τ * R ^ 2) =
        p.Δ * (-(2 * Real.pi * p.τ) / (2 * Real.pi * p.τ * R) ^ 2) := by
      field_simp [hπτ, hR]
    rw [hfun, hder]
    exact hq
  have hsq : HasDerivAt (fun x : ℝ => (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * x)) ^ 2)
      (2 * (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * R)) * (p.Δ / (2 * Real.pi * p.τ * R ^ 2))) R := by
    have hsub : HasDerivAt (fun x : ℝ => p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * x))
        (p.Δ / (2 * Real.pi * p.τ * R ^ 2)) R := by
      have h0 := hinv.const_sub (p.κv / 2)
      have hder : p.Δ / (2 * Real.pi * p.τ * R ^ 2) = -(-p.Δ / (2 * Real.pi * p.τ * R ^ 2)) := by
        ring
      rw [hder]
      exact h0
    have hp2 := hsub.pow 2
    have hfun : (fun x : ℝ => (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * x)) ^ 2) =
        (fun x : ℝ => p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * x)) ^ 2 := rfl
    have hder : 2 * (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * R)) * (p.Δ / (2 * Real.pi * p.τ * R ^ 2)) =
        ((2 : ℕ) : ℝ) * (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * R)) ^ (2 - 1) *
          (p.Δ / (2 * Real.pi * p.τ * R ^ 2)) := by
      norm_num
    rw [hfun, hder]
    exact hp2
  have hlin1 : HasDerivAt (fun x : ℝ => p.κs * p.vsyn * x) (p.κs * p.vsyn) R := by
    simpa using (hasDerivAt_id R).const_mul (p.κs * p.vsyn)
  have hquad : HasDerivAt (fun x : ℝ => (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * x ^ 2)
      ((Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * (2 * R)) R := by
    have hp := (hasDerivAt_pow 2 R).const_mul (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4)
    have hder : (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * (2 * R) =
        (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * (((2 : ℕ) : ℝ) * R ^ (2 - 1)) := by
      norm_num
    rw [hder]
    exact hp
  have hall := (((hsq.const_add p.η₀).add hlin1).sub hquad)
  have hfun : eqRateReduced p =
      (((fun x => p.η₀ + (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * x)) ^ 2) +
        fun x => p.κs * p.vsyn * x) -
        fun x => (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * x ^ 2) := by
    ext x; rfl
  have hder : p.Δ * (p.κv * (Real.pi * p.τ * R) - p.Δ) / (2 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 3) +
      p.κs * p.vsyn - 2 * (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * R =
      2 * (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * R)) * (p.Δ / (2 * Real.pi * p.τ * R ^ 2)) +
        p.κs * p.vsyn - (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * (2 * R) := by
    have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
    field_simp [Real.pi_ne_zero, hτ, hR]
  rw [hfun, hder]
  exact hall

/-- Theorem 2 (Eqs. (4)–(5)):
    1. Strict inward drift at `R = 0` (`singlePopRhsR p 0 V g = Delta / (pi * tau^2) > 0`),
       enforcing positive invariance of `{R > 0}` (equivalently `{|Z| < 1}`).
    2. Exact equilibrium equivalence & miraculous cross-term cancellation in `eqRateReduced`
       and its quartic polynomial `eqRateQuartic`.
    3. Unconditional existence of at least one positive steady state `R* > 0` for EVERY
       parameter vector with `tau > 0, Delta > 0`.
    4. Exact gap-junction cusp uniqueness theorem: whenever `kappa_s * v_syn <= 0`,
       `0 <= kappa_v`, and `27 * kappa_v^4 <= 1024 * Delta^2`, `eqRateReduced` is strictly
       decreasing on `(0, infinity)` and the positive steady state is globally unique.
    5. Explicit bistability witness above the cusp (`Delta = 1, kappa_v = 3, kappa_s = 0`,
       `27 * 3^4 = 2187 > 1024`) with THREE exact distinct positive steady states
       `(sqrt(17) - 3) / 4 < 1 / 2 < 1`. -/
theorem solution_positive_invariance_and_gap_junction_cusp :
    (∀ (p : SinglePopParams) (V g : ℝ),
      singlePopRhsR p 0 V g = p.Δ / (Real.pi * p.τ ^ 2) ∧ 0 < singlePopRhsR p 0 V g) ∧
    (∀ (p : SinglePopParams) (R V g s : ℝ), 0 < R →
      (IsSinglePopEquilibrium p R V g s ↔
        g = p.κs * R ∧ s = p.κs * R ∧ V = eqVoltageOfRate p R ∧ eqRateReduced p R = 0) ∧
      eqRateQuartic p R = 4 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 2 * eqRateReduced p R) ∧
    (∀ p : SinglePopParams, ∃ R V g s : ℝ, IsSinglePopEquilibrium p R V g s) ∧
    (∀ p : SinglePopParams,
      p.κs * p.vsyn ≤ 0 → 0 ≤ p.κv → 27 * p.κv ^ 4 ≤ 1024 * p.Δ ^ 2 →
      StrictAntiOn (eqRateReduced p) (Set.Ioi 0) ∧
      ∀ R₁ V₁ g₁ s₁ R₂ V₂ g₂ s₂ : ℝ,
        IsSinglePopEquilibrium p R₁ V₁ g₁ s₁ → IsSinglePopEquilibrium p R₂ V₂ g₂ s₂ →
        R₁ = R₂ ∧ V₁ = V₂ ∧ g₁ = g₂ ∧ s₁ = s₂) ∧
    (1024 * gapBistableWitnessParams.Δ ^ 2 < 27 * gapBistableWitnessParams.κv ^ 4 ∧
      let R₁ := (Real.sqrt 17 - 3) / 4
      let R₂ := (1 : ℝ) / 2
      let R₃ := (1 : ℝ)
      0 < R₁ ∧ R₁ < R₂ ∧ R₂ < R₃ ∧
      IsSinglePopEquilibrium gapBistableWitnessParams R₁
        (eqVoltageOfRate gapBistableWitnessParams R₁) 0 0 ∧
      IsSinglePopEquilibrium gapBistableWitnessParams R₂
        (eqVoltageOfRate gapBistableWitnessParams R₂) 0 0 ∧
      IsSinglePopEquilibrium gapBistableWitnessParams R₃
        (eqVoltageOfRate gapBistableWitnessParams R₃) 0 0) := by
  have hEqChar : ∀ (p : SinglePopParams) (R V g s : ℝ), 0 < R →
      (IsSinglePopEquilibrium p R V g s ↔
        g = p.κs * R ∧ s = p.κs * R ∧ V = eqVoltageOfRate p R ∧ eqRateReduced p R = 0) ∧
      eqRateQuartic p R = 4 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 2 * eqRateReduced p R := by
    intro p R V g s hR
    have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
    have hα : p.α ≠ 0 := ne_of_gt p.hα
    have hRne : R ≠ 0 := ne_of_gt hR
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    constructor
    · constructor
      · rintro ⟨_, hR0, hV0, hG0, hS0⟩
        have hs : s = p.κs * R := by
          simp only [singlePopRhsS, mul_eq_zero] at hS0
          rcases hS0 with h | h
          · exact absurd h hα
          · linarith
        have hg : g = p.κs * R := by
          simp only [singlePopRhsG, mul_eq_zero] at hG0
          rcases hG0 with h | h
          · exact absurd h hα
          · linarith
        have hV : V = eqVoltageOfRate p R := by
          simp only [singlePopRhsR, div_eq_zero_iff] at hR0
          rcases hR0 with hnum | hden
          · rw [hg] at hnum
            simp only [eqVoltageOfRate]
            field_simp [hπ, hτ, hRne] at hnum ⊢
            linarith
          · exact absurd hden hτ
        have hred : eqRateReduced p R = 0 := by
          simp only [singlePopRhsV, div_eq_zero_iff] at hV0
          rcases hV0 with hnum | hden
          · rw [hg, hV] at hnum
            simp only [eqVoltageOfRate, eqRateReduced] at hnum ⊢
            field_simp [hπ, hτ, hRne] at hnum ⊢
            linarith
          · exact absurd hden hτ
        exact ⟨hg, hs, hV, hred⟩
      · rintro ⟨hg, hs, hV, hred⟩
        refine ⟨hR, ?_, ?_, ?_, ?_⟩
        · simp only [singlePopRhsR, hg, hV, eqVoltageOfRate]
          field_simp [hπ, hτ, hRne]
          ring
        · simp only [singlePopRhsV, hg, hV, eqVoltageOfRate]
          simp only [eqRateReduced] at hred
          field_simp [hπ, hτ, hRne] at hred ⊢
          linarith
        · simp only [singlePopRhsG, hg, hs]; ring
        · simp only [singlePopRhsS, hs]; ring
    · simp only [eqRateQuartic, eqRateReduced]
      field_simp [hπ, hτ, hRne]
      ring
  refine ⟨?_, hEqChar, ?_, ?_, ?_⟩
  · intro p V g
    have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
    have heq : singlePopRhsR p 0 V g = p.Δ / (Real.pi * p.τ ^ 2) := by
      simp only [singlePopRhsR]
      field_simp [hτ, Real.pi_ne_zero]
      ring
    rw [heq]
    exact ⟨rfl, by have := p.hΔ; have := p.hτ; positivity⟩
  · intro p
    have hcont : Continuous (eqRateQuartic p) := by
      unfold eqRateQuartic
      fun_prop
    have h0 : 0 < eqRateQuartic p 0 := by
      simp only [eqRateQuartic]
      nlinarith [sq_pos_of_pos p.hΔ]
    set a4 : ℝ := Real.pi ^ 2 * p.τ ^ 2 * (p.κs ^ 2 + 4 * Real.pi ^ 2 * p.τ ^ 2)
    have ha4 : 0 < a4 := by have := p.hτ; positivity
    set b3 : ℝ := |4 * Real.pi ^ 2 * p.τ ^ 2 * p.κs * p.vsyn|
    set b2 : ℝ := |Real.pi ^ 2 * p.τ ^ 2 * (4 * p.η₀ + p.κv ^ 2)|
    set b1 : ℝ := |2 * Real.pi * p.τ * p.Δ * p.κv|
    set b0 : ℝ := p.Δ ^ 2
    set Rhi : ℝ := max 1 ((b3 + b2 + b1 + b0 + 1) / a4)
    have hRhi1 : 1 ≤ Rhi := le_max_left _ _
    have hRhi2 : (b3 + b2 + b1 + b0 + 1) / a4 ≤ Rhi := le_max_right _ _
    have hRhi_pos : 0 < Rhi := lt_of_lt_of_le zero_lt_one hRhi1
    have hhi_neg : eqRateQuartic p Rhi < 0 := by
      have h1 : 4 * Real.pi ^ 2 * p.τ ^ 2 * p.κs * p.vsyn * Rhi ^ 3 ≤ b3 * Rhi ^ 3 := by
        have := le_abs_self (4 * Real.pi ^ 2 * p.τ ^ 2 * p.κs * p.vsyn)
        nlinarith [pow_nonneg (le_of_lt hRhi_pos) 3]
      have h2 : Real.pi ^ 2 * p.τ ^ 2 * (4 * p.η₀ + p.κv ^ 2) * Rhi ^ 2 ≤ b2 * Rhi ^ 3 := by
        have hle := le_abs_self (Real.pi ^ 2 * p.τ ^ 2 * (4 * p.η₀ + p.κv ^ 2))
        have hpow : Rhi ^ 2 ≤ Rhi ^ 3 := by nlinarith
        have hbm : 0 ≤ b2 := abs_nonneg _
        nlinarith
      have h3 : -(2 * Real.pi * p.τ * p.Δ * p.κv * Rhi) ≤ b1 * Rhi ^ 3 := by
        have hle := neg_le_abs (2 * Real.pi * p.τ * p.Δ * p.κv)
        have hpow : Rhi ≤ Rhi ^ 3 := by nlinarith
        have hbm : 0 ≤ b1 := abs_nonneg _
        nlinarith
      have h4 : p.Δ ^ 2 ≤ b0 * Rhi ^ 3 := by
        have hpow : 1 ≤ Rhi ^ 3 := by nlinarith
        have hb0 : 0 ≤ b0 := sq_nonneg _
        nlinarith
      have ha4R : b3 + b2 + b1 + b0 + 1 ≤ a4 * Rhi := by
        have := (div_le_iff₀ ha4).mp hRhi2
        linarith
      have hR3pos : 0 < Rhi ^ 3 := pow_pos hRhi_pos 3
      have ha4R4 : (b3 + b2 + b1 + b0 + 1) * Rhi ^ 3 ≤ a4 * Rhi ^ 4 := by nlinarith
      have hdef : eqRateQuartic p Rhi = -a4 * Rhi ^ 4 +
          4 * Real.pi ^ 2 * p.τ ^ 2 * p.κs * p.vsyn * Rhi ^ 3 +
          Real.pi ^ 2 * p.τ ^ 2 * (4 * p.η₀ + p.κv ^ 2) * Rhi ^ 2 -
          2 * Real.pi * p.τ * p.Δ * p.κv * Rhi + p.Δ ^ 2 := by
        simp only [eqRateQuartic, a4]; ring
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (eqRateQuartic p Rhi) (eqRateQuartic p 0) :=
      ⟨le_of_lt hhi_neg, le_of_lt h0⟩
    have hivt := intermediate_value_Icc' (le_of_lt hRhi_pos) hcont.continuousOn hmem
    rcases hivt with ⟨Rstar, ⟨hRlo, _⟩, hRq0⟩
    have hRstar_pos : 0 < Rstar := by
      rcases eq_or_lt_of_le hRlo with hzero | hpos
      · rw [← hzero] at hRq0
        linarith
      · exact hpos
    have hred0 : eqRateReduced p Rstar = 0 := by
      have hfac := (hEqChar p Rstar 0 0 0 hRstar_pos).2
      rw [hRq0] at hfac
      have hcpos : 0 < 4 * Real.pi ^ 2 * p.τ ^ 2 * Rstar ^ 2 := by
        have := p.hτ; positivity
      nlinarith
    exact ⟨Rstar, eqVoltageOfRate p Rstar, p.κs * Rstar, p.κs * Rstar,
      (hEqChar p Rstar _ _ _ hRstar_pos).1.mpr ⟨rfl, rfl, rfl, hred0⟩⟩
  · intro p hks hκv hcusp
    have hanti : AntitoneOn (eqRateReduced p) (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      · intro R hR
        exact (hasDerivAt_eqRateReduced p R (ne_of_gt hR)).continuousAt.continuousWithinAt
      · intro R hR
        have hRpos : 0 < R := by simpa [interior_Ioi] using hR
        exact (hasDerivAt_eqRateReduced p R (ne_of_gt hRpos)).differentiableAt.differentiableWithinAt
      · intro R hR
        have hRpos : 0 < R := by simpa [interior_Ioi] using hR
        rw [(hasDerivAt_eqRateReduced p R (ne_of_gt hRpos)).deriv]
        set u : ℝ := Real.pi * p.τ * R
        have hu : 0 < u := by have := p.hτ; positivity
        have hbound := four_u4_plus_Delta2_ge u p.Δ p.κv hu p.hΔ hκv hcusp
        have hterm1 : p.Δ * (p.κv * u - p.Δ) / (2 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 3) -
            2 * Real.pi ^ 2 * p.τ ^ 2 * R ≤ 0 := by
          have hden : 0 < 2 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 3 := by
            have := p.hτ; positivity
          have heq : p.Δ * (p.κv * u - p.Δ) / (2 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 3) -
              2 * Real.pi ^ 2 * p.τ ^ 2 * R =
              (p.Δ * p.κv * u - (4 * u ^ 4 + p.Δ ^ 2)) / (2 * Real.pi ^ 2 * p.τ ^ 2 * R ^ 3) := by
            have hne := ne_of_gt hden
            field_simp [hne]
            simp only [u]
            ring
          rw [heq]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
        have hterm2 : 0 ≤ (p.κs ^ 2 / 2) * R := by positivity
        linarith
    have hstrict : StrictAntiOn (eqRateReduced p) (Set.Ioi 0) := by
      intro R₁ hR₁ R₂ hR₂ hlt
      have hle := hanti hR₁ hR₂ (le_of_lt hlt)
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exfalso
        have hconst : ∀ x ∈ Set.Icc R₁ R₂, eqRateReduced p x = eqRateReduced p R₁ := by
          intro x ⟨hx1, hx2⟩
          have hxpos : 0 < x := lt_of_lt_of_le hR₁ hx1
          have h1 := hanti hR₁ hxpos hx1
          have h2 := hanti hxpos hR₂ hx2
          linarith
        set x1 : ℝ := (2 * R₁ + R₂) / 3
        set x2 : ℝ := (R₁ + 2 * R₂) / 3
        have hx1_gt : R₁ < x1 := by simp only [x1]; linarith
        have hx1_lt : x1 < x2 := by simp only [x1, x2]; linarith
        have hx2_lt : x2 < R₂ := by simp only [x2]; linarith
        have hderiv0 : ∀ x : ℝ, R₁ < x → x < R₂ → deriv (eqRateReduced p) x = 0 := by
          intro x h1 h2
          have hIoo : Set.Ioo R₁ R₂ ∈ nhds x := Ioo_mem_nhds h1 h2
          have hev : eqRateReduced p =ᶠ[nhds x] fun _ => eqRateReduced p R₁ := by
            filter_upwards [hIoo] with y ⟨hy1, hy2⟩
            exact hconst y ⟨le_of_lt hy1, le_of_lt hy2⟩
          rw [hev.deriv_eq, deriv_const]
        have hd1 := hderiv0 x1 hx1_gt (lt_trans hx1_lt hx2_lt)
        have hd2 := hderiv0 x2 (lt_trans hx1_gt hx1_lt) hx2_lt
        have hx1pos : 0 < x1 := lt_trans hR₁ hx1_gt
        have hx2pos : 0 < x2 := lt_trans hx1pos hx1_lt
        rw [(hasDerivAt_eqRateReduced p x1 (ne_of_gt hx1pos)).deriv] at hd1
        rw [(hasDerivAt_eqRateReduced p x2 (ne_of_gt hx2pos)).deriv] at hd2
        have heq_u : ∀ x : ℝ, 0 < x →
            p.Δ * (p.κv * (Real.pi * p.τ * x) - p.Δ) / (2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3) +
              p.κs * p.vsyn - 2 * (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * x = 0 →
            4 * (Real.pi * p.τ * x) ^ 4 = p.Δ ^ 2 / 3 := by
          intro x hx hdx
          set u : ℝ := Real.pi * p.τ * x
          have hu : 0 < u := by have := p.hτ; positivity
          have hden : 0 < 2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3 := by
            have := p.hτ; positivity
          have hbound := four_u4_plus_Delta2_ge u p.Δ p.κv hu p.hΔ hκv hcusp
          have hterm1 : p.Δ * (p.κv * u - p.Δ) / (2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3) -
              2 * Real.pi ^ 2 * p.τ ^ 2 * x =
              (p.Δ * p.κv * u - (4 * u ^ 4 + p.Δ ^ 2)) / (2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3) := by
            have hne := ne_of_gt hden
            field_simp [hne]
            simp only [u]
            ring
          have hnonneg : 0 ≤ (p.κs ^ 2 / 2) * x := by positivity
          have hnum0 : p.Δ * p.κv * u = 4 * u ^ 4 + p.Δ ^ 2 := by
            have hle0 : (p.Δ * p.κv * u - (4 * u ^ 4 + p.Δ ^ 2)) /
                (2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
            have hge0 : 0 ≤ (p.Δ * p.κv * u - (4 * u ^ 4 + p.Δ ^ 2)) /
                (2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3) := by linarith
            have hz : (p.Δ * p.κv * u - (4 * u ^ 4 + p.Δ ^ 2)) /
                (2 * Real.pi ^ 2 * p.τ ^ 2 * x ^ 3) = 0 := le_antisymm hle0 hge0
            have hsub0 := (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt hden)
            linarith
          exact four_u4_eq_of_amgm_eq u p.Δ p.κv p.hΔ hcusp hnum0
        have hu1 := heq_u x1 hx1pos hd1
        have hu2 := heq_u x2 hx2pos hd2
        have hlt_u : Real.pi * p.τ * x1 < Real.pi * p.τ * x2 :=
          mul_lt_mul_of_pos_left hx1_lt (mul_pos Real.pi_pos p.hτ)
        have hu1pos : 0 < Real.pi * p.τ * x1 := by have := p.hτ; positivity
        have hlt2 : (Real.pi * p.τ * x1) ^ 2 < (Real.pi * p.τ * x2) ^ 2 := by nlinarith
        have hlt4 : (Real.pi * p.τ * x1) ^ 4 < (Real.pi * p.τ * x2) ^ 4 := by
          have hsq1 : 0 ≤ (Real.pi * p.τ * x1) ^ 2 := sq_nonneg _
          nlinarith
        linarith
      · exact hlt'
    refine ⟨hstrict, ?_⟩
    intro R₁ V₁ g₁ s₁ R₂ V₂ g₂ s₂ h1 h2
    have hR₁ : 0 < R₁ := h1.1
    have hR₂ : 0 < R₂ := h2.1
    rcases (hEqChar p R₁ V₁ g₁ s₁ hR₁).1.mp h1 with ⟨hg1, hs1, hV1, hr1⟩
    rcases (hEqChar p R₂ V₂ g₂ s₂ hR₂).1.mp h2 with ⟨hg2, hs2, hV2, hr2⟩
    have hReq : R₁ = R₂ := by
      rcases lt_trichotomy R₁ R₂ with hlt | heq | hgt
      · exfalso; have := hstrict hR₁ hR₂ hlt; linarith
      · exact heq
      · exfalso; have := hstrict hR₂ hR₁ hgt; linarith
    subst hReq
    exact ⟨rfl, by rw [hV1, hV2], by rw [hg1, hg2], by rw [hs1, hs2]⟩
  · refine ⟨by simp [gapBistableWitnessParams]; norm_num, ?_⟩
    dsimp only
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hsqrt_gt : 3 < Real.sqrt 17 := by
      have : Real.sqrt 9 < Real.sqrt 17 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hsqrt_lt : Real.sqrt 17 < 5 := by
      have : Real.sqrt 17 < Real.sqrt 25 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h25 : Real.sqrt 25 = 5 := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hR1_pos : 0 < (Real.sqrt 17 - 3) / 4 := by linarith
    have hR1_lt : (Real.sqrt 17 - 3) / 4 < 1 / 2 := by linarith
    have hR2_lt : (1 : ℝ) / 2 < 1 := by norm_num
    refine ⟨hR1_pos, hR1_lt, hR2_lt, ?_, ?_, ?_⟩
    · refine (hEqChar gapBistableWitnessParams _ _ 0 0 hR1_pos).1.mpr
        ⟨by simp [gapBistableWitnessParams], by simp [gapBistableWitnessParams], rfl, ?_⟩
      simp only [eqRateReduced, gapBistableWitnessParams]
      have hne : Real.sqrt 17 - 3 ≠ 0 := by linarith
      field_simp [Real.pi_ne_zero, hne]
      nlinarith [hsq17]
    · refine (hEqChar gapBistableWitnessParams (1 / 2) _ 0 0 (by norm_num)).1.mpr
        ⟨by simp [gapBistableWitnessParams], by simp [gapBistableWitnessParams], rfl, ?_⟩
      simp only [eqRateReduced, gapBistableWitnessParams]
      field_simp [Real.pi_ne_zero]
      ring
    · refine (hEqChar gapBistableWitnessParams 1 _ 0 0 (by norm_num)).1.mpr
        ⟨by simp [gapBistableWitnessParams], by simp [gapBistableWitnessParams], rfl, ?_⟩
      simp only [eqRateReduced, gapBistableWitnessParams]
      field_simp [Real.pi_ne_zero]
      ring

/-! ### Theorem 3: 4D & 12D local Jacobian traces & gap-junction destabilization -/

/-- Theorem 3 (Eqs. (4)–(5), (7)–(9), (23)):
    1. Exact equilibrium trace of the 4D single-population Jacobian `J_4`:
       `Tr(J_4) = -2 * Delta / (pi * tau^2 * R) - 2 * alpha + kappa_v / tau`.
    2. Without gap junctions (`kappa_v = 0`), both the 4D trace and the 2D `(R, V)` trace are
       strictly negative (ruling out 2D Hopf bifurcations without electrical coupling).
    3. Sufficiently strong gap junctions (`kappa_v > 2*alpha*tau + 2*Delta/(pi*tau*R)`) force
       `Tr(J_4) > 0`, immediately violating Routh–Hurwitz stability.
    4. Exact 12D E–I local Jacobian trace at Eq. (23) equilibrium: cross-population gap
       junctions `(kappa_v^{EI}, kappa_v^{IE})` cancel identically, leaving only intra-population
       gap-junction shifts `kappa_v^{EE}/tau_E + kappa_v^{II}/tau_I`, and paper defaults
       strictly satisfy `Tr(Df) < 0` for all positive `(RE, RI)`. -/
theorem solution_local_jacobian_trace_and_gap_junction_instability :
    (∀ (p : SinglePopParams) (R V g s : ℝ),
      IsSinglePopEquilibrium p R V g s →
      Matrix.trace (singlePopJacobian4 p R V g) =
        -2 * p.Δ / (Real.pi * p.τ ^ 2 * R) - 2 * p.α + p.κv / p.τ) ∧
    (∀ (p : SinglePopParams) (R V g s : ℝ),
      IsSinglePopEquilibrium p R V g s → p.κv = 0 →
      Matrix.trace (singlePopJacobian4 p R V g) < 0 ∧
      (2 * V - g - p.κv) / p.τ + (2 * V - g) / p.τ = -2 * p.Δ / (Real.pi * p.τ ^ 2 * R) ∧
      (2 * V - g - p.κv) / p.τ + (2 * V - g) / p.τ < 0) ∧
    (∀ (p : SinglePopParams) (R V g s : ℝ),
      IsSinglePopEquilibrium p R V g s →
      2 * p.α * p.τ + 2 * p.Δ / (Real.pi * p.τ * R) < p.κv →
      0 < Matrix.trace (singlePopJacobian4 p R V g)) ∧
    (∀ (p : EIParams) (RE RI VE VI : ℝ),
      0 < RE → 0 < RI →
      eiRateEqResidualE p RE RI VE = 0 → eiRateEqResidualI p RE RI VI = 0 →
      Matrix.trace (eiLocalJacobian12 p RE RI VE VI
        (p.κsEE * RE) (p.κsEI * RI) (p.κsIE * RE) (p.κsII * RI)) =
        -2 * p.ΔE / (Real.pi * p.τE ^ 2 * RE) -
        2 * p.ΔI / (Real.pi * p.τI ^ 2 * RI) +
        p.κvEE / p.τE + p.κvII / p.τI -
        2 * (p.αEE + p.αEI + p.αIE + p.αII)) ∧
    (∀ RE RI VE VI : ℝ,
      0 < RE → 0 < RI →
      eiRateEqResidualE paperDefaultEIParams RE RI VE = 0 →
      eiRateEqResidualI paperDefaultEIParams RE RI VI = 0 →
      Matrix.trace (eiLocalJacobian12 paperDefaultEIParams RE RI VE VI
        (paperDefaultEIParams.κsEE * RE) (paperDefaultEIParams.κsEI * RI)
        (paperDefaultEIParams.κsIE * RE) (paperDefaultEIParams.κsII * RI)) < 0) := by
  have htr4_raw : ∀ (p : SinglePopParams) (R V g : ℝ),
      Matrix.trace (singlePopJacobian4 p R V g) =
        (2 * V - g - p.κv) / p.τ + (2 * V - g) / p.τ - 2 * p.α := by
    intro p R V g
    simp only [Matrix.trace, Matrix.diag, singlePopJacobian4, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have htr4 : ∀ (p : SinglePopParams) (R V g s : ℝ),
      IsSinglePopEquilibrium p R V g s →
      Matrix.trace (singlePopJacobian4 p R V g) =
        -2 * p.Δ / (Real.pi * p.τ ^ 2 * R) - 2 * p.α + p.κv / p.τ := by
    intro p R V g s ⟨hR, hR0, _, _, _⟩
    have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
    have hRne : R ≠ 0 := ne_of_gt hR
    have hRnum : -R * (g + p.κv) + 2 * R * V + p.Δ / (Real.pi * p.τ) = 0 := by
      simp only [singlePopRhsR, div_eq_zero_iff] at hR0
      exact hR0.resolve_right hτ
    have hlin : 2 * V - g - p.κv = -p.Δ / (Real.pi * p.τ * R) := by
      field_simp [Real.pi_ne_zero, hτ, hRne] at hRnum ⊢
      linarith
    rw [htr4_raw]
    have htr_simp : (2 * V - g - p.κv) / p.τ + (2 * V - g) / p.τ - 2 * p.α =
        (2 * (2 * V - g - p.κv) + p.κv) / p.τ - 2 * p.α := by ring
    rw [htr_simp, hlin]
    field_simp [Real.pi_ne_zero, hτ, hRne]
    ring
  have htr12 : ∀ (p : EIParams) (RE RI VE VI : ℝ),
      0 < RE → 0 < RI →
      eiRateEqResidualE p RE RI VE = 0 → eiRateEqResidualI p RE RI VI = 0 →
      Matrix.trace (eiLocalJacobian12 p RE RI VE VI
        (p.κsEE * RE) (p.κsEI * RI) (p.κsIE * RE) (p.κsII * RI)) =
        -2 * p.ΔE / (Real.pi * p.τE ^ 2 * RE) -
        2 * p.ΔI / (Real.pi * p.τI ^ 2 * RI) +
        p.κvEE / p.τE + p.κvII / p.τI -
        2 * (p.αEE + p.αEI + p.αIE + p.αII) := by
    intro p RE RI VE VI hRE hRI hresE hresI
    have hτE : p.τE ≠ 0 := ne_of_gt p.hτE
    have hτI : p.τI ≠ 0 := ne_of_gt p.hτI
    have hREne : RE ≠ 0 := ne_of_gt hRE
    have hRIne : RI ≠ 0 := ne_of_gt hRI
    have hlinE : 2 * VE - p.κsEE * RE - p.κsEI * RI - p.κvEE - p.κvEI =
        -p.ΔE / (Real.pi * p.τE * RE) := by
      simp only [eiRateEqResidualE] at hresE
      field_simp [Real.pi_ne_zero, hτE, hREne] at hresE ⊢
      linarith
    have hlinI : 2 * VI - p.κsIE * RE - p.κsII * RI - p.κvIE - p.κvII =
        -p.ΔI / (Real.pi * p.τI * RI) := by
      simp only [eiRateEqResidualI] at hresI
      field_simp [Real.pi_ne_zero, hτI, hRIne] at hresI ⊢
      linarith
    have hdiag : Matrix.trace (eiLocalJacobian12 p RE RI VE VI
        (p.κsEE * RE) (p.κsEI * RI) (p.κsIE * RE) (p.κsII * RI)) =
        (2 * VE - p.κsEE * RE - p.κsEI * RI - p.κvEE - p.κvEI) / p.τE +
        (2 * VI - p.κsIE * RE - p.κsII * RI - p.κvIE - p.κvII) / p.τI +
        (2 * VE - p.κsEE * RE - p.κsEI * RI - p.κvEI) / p.τE +
        (2 * VI - p.κsIE * RE - p.κsII * RI - p.κvIE) / p.τI -
        2 * (p.αEE + p.αEI + p.αIE + p.αII) := by
      have huniv : (univ : Finset (Fin 12)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
           ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
           ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩} := by decide
      simp only [Matrix.trace, Matrix.diag, eiLocalJacobian12, Matrix.of_apply, ite_true]
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.mk.injEq, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true, eiLocalJacobian12Diag]
      ring
    rw [hdiag]
    have hE2 : 2 * VE - p.κsEE * RE - p.κsEI * RI - p.κvEI =
        (2 * VE - p.κsEE * RE - p.κsEI * RI - p.κvEE - p.κvEI) + p.κvEE := by ring
    have hI2 : 2 * VI - p.κsIE * RE - p.κsII * RI - p.κvIE =
        (2 * VI - p.κsIE * RE - p.κsII * RI - p.κvIE - p.κvII) + p.κvII := by ring
    rw [hE2, hI2, hlinE, hlinI]
    field_simp [Real.pi_ne_zero, hτE, hτI, hREne, hRIne]
    ring
  refine ⟨htr4, ?_, ?_, htr12, ?_⟩
  · intro p R V g s heq hkv0
    have hR : 0 < R := heq.1
    have htr := htr4 p R V g s heq
    have hraw := htr4_raw p R V g
    rw [hkv0] at htr
    simp only [zero_div, add_zero] at htr
    have hpos1 : 0 < 2 * p.Δ / (Real.pi * p.τ ^ 2 * R) := by
      have := p.hΔ; have := p.hτ; positivity
    have hneg1 : -2 * p.Δ / (Real.pi * p.τ ^ 2 * R) = -(2 * p.Δ / (Real.pi * p.τ ^ 2 * R)) := by
      ring
    have hpos2 : 0 < 2 * p.α := by have := p.hα; positivity
    have h2d : (2 * V - g - p.κv) / p.τ + (2 * V - g) / p.τ =
        -2 * p.Δ / (Real.pi * p.τ ^ 2 * R) := by
      rw [hkv0] at hraw ⊢
      linarith
    exact ⟨by rw [htr, hneg1]; linarith, h2d, by rw [h2d, hneg1]; linarith⟩
  · intro p R V g s heq hkv
    have hR : 0 < R := heq.1
    have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
    have hRne : R ≠ 0 := ne_of_gt hR
    have htr := htr4 p R V g s heq
    rw [htr]
    have hdiv : (2 * p.α * p.τ + 2 * p.Δ / (Real.pi * p.τ * R)) / p.τ < p.κv / p.τ :=
      div_lt_div_of_pos_right hkv p.hτ
    have heq2 : (2 * p.α * p.τ + 2 * p.Δ / (Real.pi * p.τ * R)) / p.τ =
        2 * p.α + 2 * p.Δ / (Real.pi * p.τ ^ 2 * R) := by
      field_simp [Real.pi_ne_zero, hτ, hRne]
    have hneg1 : -2 * p.Δ / (Real.pi * p.τ ^ 2 * R) = -(2 * p.Δ / (Real.pi * p.τ ^ 2 * R)) := by
      ring
    rw [hneg1]
    linarith
  · intro RE RI VE VI hRE hRI hresE hresI
    rw [htr12 paperDefaultEIParams RE RI VE VI hRE hRI hresE hresI]
    have hpE : 0 < 2 * paperDefaultEIParams.ΔE / (Real.pi * paperDefaultEIParams.τE ^ 2 * RE) := by
      have := paperDefaultEIParams.hΔE; have := paperDefaultEIParams.hτE; positivity
    have hpI : 0 < 2 * paperDefaultEIParams.ΔI / (Real.pi * paperDefaultEIParams.τI ^ 2 * RI) := by
      have := paperDefaultEIParams.hΔI; have := paperDefaultEIParams.hτI; positivity
    have hnegE : -2 * paperDefaultEIParams.ΔE / (Real.pi * paperDefaultEIParams.τE ^ 2 * RE) =
        -(2 * paperDefaultEIParams.ΔE / (Real.pi * paperDefaultEIParams.τE ^ 2 * RE)) := by ring
    have hnum : paperDefaultEIParams.κvEE / paperDefaultEIParams.τE +
        paperDefaultEIParams.κvII / paperDefaultEIParams.τI <
        2 * (paperDefaultEIParams.αEE + paperDefaultEIParams.αEI +
          paperDefaultEIParams.αIE + paperDefaultEIParams.αII) := by
      simp only [paperDefaultEIParams]
      norm_num
    rw [hnegE]
    linarith

/-! ### Theorem 4: MEG MIM/GIM bounds, GL_2(R) invariance & Eq. (12)-to-(15) erratum -/

/-- Theorem 4 (Eqs. (11)–(15)):
    1. Exact inverse verification for Eq. (14).
    2. Eq. (12)-to-(15) erratum audit: inserting the 2x2 matrices of Eqs. (13)–(14) into Eq. (12)
       produces `2 * GIM` (missing Ewald et al.'s factor `1/2`), whereas applying Eq. (12) to 1D
       scalar channels produces `MIM_1D = (c_{AB}^I)^2 / (c_{AA} c_{BB})`, strictly smaller than
       `GIM` whenever `c_{AB}^R != 0` and `c_{AB}^I != 0`.
    3. Exact PSD sandwich inequality `0 <= MIM_1D <= GIM <= 1` for all positive semidefinite
       cross-spectral matrices `C_{AB} >= 0` with invertible `C_{AB}^R`, with `GIM = 1` iff
       `C_{AB}` is rank-1 (perfect non-zero-lag coherence).
    4. Exact `GL_2(R)` linear-mixing (volume-conduction) invariance of `GIM_{AB}(f)`. -/
theorem solution_meg_gim_bounds_invariance_and_eq12_erratum :
    (∀ cAA cBB cR : ℝ, cAA * cBB - cR ^ 2 ≠ 0 →
      csdReal2 cAA cBB cR * csdReal2Inv cAA cBB cR = 1) ∧
    (∀ cAA cBB cR cI : ℝ, cAA * cBB - cR ^ 2 ≠ 0 →
      mimTrace2 cAA cBB cR cI = 2 * gim2Direct cAA cBB cR cI ∧
      (cAA * cBB ≠ 0 → gim2 cAA cBB cR cI = gim2Direct cAA cBB cR cI ∧
        mimTrace2 cAA cBB cR cI = 2 * gim2 cAA cBB cR cI)) ∧
    (∀ cAA cBB cR cI : ℝ,
      0 < cAA → 0 < cBB → cR ^ 2 < cAA * cBB → cR ≠ 0 → cI ≠ 0 →
      mim1D cAA cBB cI < gim2 cAA cBB cR cI) ∧
    (∀ cAA cBB cR cI : ℝ,
      0 < cAA → 0 < cBB → cR ^ 2 < cAA * cBB → cR ^ 2 + cI ^ 2 ≤ cAA * cBB →
      0 ≤ mim1D cAA cBB cI ∧
      mim1D cAA cBB cI ≤ gim2 cAA cBB cR cI ∧
      gim2 cAA cBB cR cI ≤ 1 ∧
      (gim2 cAA cBB cR cI = 1 ↔ cR ^ 2 + cI ^ 2 = cAA * cBB)) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (cAA cBB cR cI : ℝ),
      Matrix.det A ≠ 0 → cAA * cBB - cR ^ 2 ≠ 0 →
      let CR' := A * csdReal2 cAA cBB cR * Aᵀ
      let CI' := A * csdImag2 cI * Aᵀ
      CR' 0 0 * CR' 1 1 - CR' 0 1 ^ 2 = (Matrix.det A) ^ 2 * (cAA * cBB - cR ^ 2) ∧
      CI' 0 1 = Matrix.det A * cI ∧
      gim2Direct (CR' 0 0) (CR' 1 1) (CR' 0 1) (CI' 0 1) = gim2Direct cAA cBB cR cI) := by
  have hgim_eq : ∀ cAA cBB cR cI : ℝ, cAA * cBB ≠ 0 →
      gim2 cAA cBB cR cI = gim2Direct cAA cBB cR cI := by
    intro cAA cBB cR cI hne
    have hcA : cAA ≠ 0 := left_ne_zero_of_mul hne
    have hcB : cBB ≠ 0 := right_ne_zero_of_mul hne
    simp only [gim2, gim2Direct]
    congr 1
    field_simp [hcA, hcB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cAA cBB cR hD
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [csdReal2, csdReal2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hD] <;> ring
  · intro cAA cBB cR cI hD
    have htr : mimTrace2 cAA cBB cR cI = 2 * gim2Direct cAA cBB cR cI := by
      simp only [mimTrace2, gim2Direct, Matrix.trace, Matrix.diag, csdReal2Inv, csdImag2,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [hD]
      ring
    refine ⟨htr, fun hne => ⟨hgim_eq cAA cBB cR cI hne, by rw [hgim_eq cAA cBB cR cI hne]; exact htr⟩⟩
  · intro cAA cBB cR cI hA hB hD hR hI
    have hAB : 0 < cAA * cBB := mul_pos hA hB
    rw [hgim_eq cAA cBB cR cI (ne_of_gt hAB)]
    simp only [mim1D, gim2Direct]
    have hDpos : 0 < cAA * cBB - cR ^ 2 := by linarith
    have hR2 : 0 < cR ^ 2 := sq_pos_of_ne_zero hR
    have hI2 : 0 < cI ^ 2 := sq_pos_of_ne_zero hI
    rw [div_lt_div_iff₀ hAB hDpos]
    nlinarith
  · intro cAA cBB cR cI hA hB hD hPSD
    have hAB : 0 < cAA * cBB := mul_pos hA hB
    have hDpos : 0 < cAA * cBB - cR ^ 2 := by linarith
    rw [hgim_eq cAA cBB cR cI (ne_of_gt hAB)]
    simp only [mim1D, gim2Direct]
    refine ⟨div_nonneg (sq_nonneg _) (le_of_lt hAB), ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ hAB hDpos]
      nlinarith [sq_nonneg cR, sq_nonneg cI]
    · exact (div_le_one hDpos).mpr (by linarith)
    · rw [div_eq_one_iff_eq (ne_of_gt hDpos)]
      constructor <;> intro h <;> linarith
  · intro A cAA cBB cR cI hdetA hD
    dsimp only
    have hdet_eq : Matrix.det A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      simp [Matrix.det_fin_two]
    have h1 : (A * csdReal2 cAA cBB cR * Aᵀ) 0 0 * (A * csdReal2 cAA cBB cR * Aᵀ) 1 1 -
        (A * csdReal2 cAA cBB cR * Aᵀ) 0 1 ^ 2 =
        (Matrix.det A) ^ 2 * (cAA * cBB - cR ^ 2) := by
      rw [hdet_eq]
      simp only [csdReal2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h2 : (A * csdImag2 cI * Aᵀ) 0 1 = Matrix.det A * cI := by
      rw [hdet_eq]
      simp only [csdImag2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨h1, h2, ?_⟩
    simp only [gim2Direct]
    rw [h1, h2]
    field_simp [hdetA, hD]

/-! ### Theorem 5: Balloon–Windkessel stability & FC comparison metrics (Eqs. (17)–(19)) -/

/-- Theorem 5 (Eqs. (17)–(19)):
    1. Resting equilibrium `(0, 1, 1, 1)` of Eq. (17) at `S = 0` for all valid `BWParams`.
    2. Exact 4D characteristic polynomial of `bwJacobian4 p`, unconditional Hurwitz stability
       (`Re(lam) < 0` for every complex eigenvalue `lam`), and underdamped 3T paper defaults
       (`k^2 - 4*gamma = -487/400 < 0`).
    3. Eq. (18) modified Pearson distance is always nonnegative (`>= 0`), yet fails identity of
       indiscernibles (not a metric): `X = ![-1, 1]`, `Y = ![-2, 2]` gives `X != Y` and `delta = 0`.
    4. Eq. (19) multiplex structure-function clustering `C_wsf(i)` lies in `[0, 1]` and vanishes
       identically under binary structural-functional congruence (`w1 in {0, 1}` and `w2 = w1`). -/
theorem solution_balloon_windkessel_stability_and_fc_metrics :
    (∀ p : BWParams,
      bwRhsX p 0 0 1 = 0 ∧ bwRhsF 0 = 0 ∧ bwRhsV p 1 1 = 0 ∧ bwRhsQ p 1 1 1 = 0) ∧
    (∀ (p : BWParams) (lam : ℂ),
      Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bwJacobian4 p) =
        (lam + ((1 / p.τB : ℝ) : ℂ)) * (lam + ((1 / (p.α * p.τB) : ℝ) : ℂ)) *
          (lam ^ 2 + (p.k : ℂ) * lam + (p.γ : ℂ)) ∧
      (Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bwJacobian4 p) = 0 → lam.re < 0)) ∧
    (paperDefaultBWParams.k ^ 2 - 4 * paperDefaultBWParams.γ = -487 / 400 ∧
      -(1 / paperDefaultBWParams.τB) = -1 / 2 ∧
      -(1 / (paperDefaultBWParams.α * paperDefaultBWParams.τB)) = -25 / 16 ∧
      -(paperDefaultBWParams.k / 2) = -13 / 40) ∧
    (∀ (n : ℕ) (X Y : Fin n → ℝ), 0 < vecSS X → 0 < vecSS Y →
      0 ≤ pearsonDistanceEq18 X Y) ∧
    ((![(-1 : ℝ), 1] : Fin 2 → ℝ) ≠ ![(-2 : ℝ), 2] ∧
      pearsonDistanceEq18 (![(-1 : ℝ), 1] : Fin 2 → ℝ) ![(-2 : ℝ), 2] = 0) ∧
    (∀ (N : ℕ) (w1 w2 : Fin N → Fin N → ℝ) (i : Fin N),
      (∀ a b, 0 ≤ w1 a b ∧ w1 a b ≤ 1 ∧ 0 ≤ w2 a b ∧ w2 a b ≤ 1) →
      0 < wsfDen w1 i →
      0 ≤ wsfClustering w1 w2 i ∧ wsfClustering w1 w2 i ≤ 1) ∧
    (∀ (N : ℕ) (w1 : Fin N → Fin N → ℝ) (i : Fin N),
      (∀ a b, w1 a b = 0 ∨ w1 a b = 1) →
      wsfNum w1 w1 i = 0 ∧ wsfClustering w1 w1 i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hρ : p.ρ ≠ 0 := ne_of_gt p.hρ0
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp [bwRhsX]
    · simp [bwRhsV, Real.one_rpow]
    · simp only [bwRhsQ, div_one, Real.rpow_one, Real.one_rpow, one_mul]
      field_simp [hρ]
      ring
  · intro p lam
    have hdet : Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bwJacobian4 p) =
        (lam + ((1 / p.τB : ℝ) : ℂ)) * (lam + ((1 / (p.α * p.τB) : ℝ) : ℂ)) *
          (lam ^ 2 + (p.k : ℂ) * lam + (p.γ : ℂ)) := by
      have hM : lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bwJacobian4 p =
          !![lam + (p.k : ℂ), (p.γ : ℂ), 0, 0;
             -1, lam, 0, 0;
             0, -((1 / p.τB : ℝ) : ℂ), lam + ((1 / (p.α * p.τB) : ℝ) : ℂ), 0;
             0, -(((p.ρ - (p.ρ - 1) * Real.log (1 - p.ρ)) / (p.ρ * p.τB) : ℝ) : ℂ),
               -(((p.α - 1) / (p.α * p.τB) : ℝ) : ℂ), lam + ((1 / p.τB : ℝ) : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [bwJacobian4]
      rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have hs00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
      have hs01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
      have hs02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
      have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
      have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
      have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, hs2, hs00, hs01, hs02, hs10, hs11, hs12,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        one_mul, neg_one_mul, zero_mul, mul_zero, add_zero]
      ring
    refine ⟨hdet, fun h0 => ?_⟩
    rw [hdet, mul_eq_zero, mul_eq_zero] at h0
    rcases h0 with (h1 | h2) | h3
    · have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have : 0 < 1 / p.τB := one_div_pos.mpr p.hτB
      linarith
    · have hre := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have : 0 < 1 / (p.α * p.τB) := one_div_pos.mpr (mul_pos p.hα p.hτB)
      linarith
    · have hre := congrArg Complex.re h3
      have him := congrArg Complex.im h3
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
      by_cases hy : lam.im = 0
      · rw [hy] at hre
        have hk := p.hk
        have hγ := p.hγ
        nlinarith [sq_nonneg lam.re]
      · have h2x : lam.im * (2 * lam.re + p.k) = 0 := by linarith
        have hlin : 2 * lam.re + p.k = 0 := (mul_eq_zero.mp h2x).resolve_left hy
        linarith [p.hk]
  · simp only [paperDefaultBWParams]
    norm_num
  · intro n X Y hX hY
    simp only [pearsonDistanceEq18, pearsonCorr]
    have hCS : (vecCross X Y) ^ 2 ≤ vecSS X * vecSS Y := by
      simpa only [vecCross, vecSS] using
        Finset.sum_mul_sq_le_sq_mul_sq univ
          (fun i : Fin n => X i - vecMean X) (fun i : Fin n => Y i - vecMean Y)
    have hsqrt_pos : 0 < Real.sqrt (vecSS X * vecSS Y) := Real.sqrt_pos.mpr (mul_pos hX hY)
    have hle : vecCross X Y ≤ Real.sqrt (vecSS X * vecSS Y) := by
      have hsq : (vecCross X Y) ^ 2 ≤ (Real.sqrt (vecSS X * vecSS Y)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt (mul_pos hX hY))]
        exact hCS
      nlinarith
    have hcorr : vecCross X Y / Real.sqrt (vecSS X * vecSS Y) ≤ 1 :=
      (div_le_one hsqrt_pos).mpr hle
    nlinarith [sq_nonneg (vecMean Y - vecMean X)]
  · constructor
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · simp only [pearsonDistanceEq18, pearsonCorr, vecCross, vecSS, vecMean, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · intro N w1 w2 i hw hden
    simp only [wsfClustering]
    have hterm_nonneg : ∀ j ∈ (univ : Finset (Fin N)), ∀ k ∈ univ.erase j,
        0 ≤ w1 i j * w2 j k * w1 k i * (1 - w1 j k) := by
      intro j _ k _
      have ⟨h1a, _, _, _⟩ := hw i j
      have ⟨_, h2b, h2c, _⟩ := hw j k
      have ⟨h3a, _, _, _⟩ := hw k i
      have h4 : 0 ≤ 1 - w1 j k := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg h1a h2c) h3a) h4
    have hterm_le : ∀ j ∈ (univ : Finset (Fin N)), ∀ k ∈ univ.erase j,
        w1 i j * w2 j k * w1 k i * (1 - w1 j k) ≤ w1 i j * w1 k i * (1 - w1 j k) := by
      intro j _ k _
      have ⟨h1a, _, _, _⟩ := hw i j
      have ⟨_, h2b, _, h2d⟩ := hw j k
      have ⟨h3a, _, _, _⟩ := hw k i
      have h4 : 0 ≤ w1 i j * w1 k i * (1 - w1 j k) :=
        mul_nonneg (mul_nonneg h1a h3a) (by linarith)
      nlinarith
    have hnum_nonneg : 0 ≤ wsfNum w1 w2 i :=
      Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => hterm_nonneg j hj k hk
    have hnum_le : wsfNum w1 w2 i ≤ wsfDen w1 i :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hterm_le j hj k hk
    exact ⟨div_nonneg hnum_nonneg (le_of_lt hden), (div_le_one hden).mpr hnum_le⟩
  · intro N w1 i hbin
    have hnum0 : wsfNum w1 w1 i = 0 := by
      simp only [wsfNum]
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro k _
      rcases hbin j k with h0 | h1
      · simp [h0]
      · simp [h1]
    exact ⟨hnum0, by simp [wsfClustering, hnum0]⟩

/-! ### Theorem 6: Whole-brain network steady state & Eq. (24) missing coupling factor erratum -/

/-- Theorem 6 (Eqs. (20)–(24)):
    1. Under row-sum normalization `sum_j w_{ij} = 1`, absorbing `k_ext * v_syn^{ext}` into
       `w_{ij}` (line 177) gives row sum `k_ext * v_syn^{ext}` (NOT `1`), so the exact steady-state
       residual of Eq. (20) differs from printed Eq. (24) by `(k_ext * v_syn^{ext} - 1) * RE`.
    2. Whenever `RE > 0` and `k_ext * v_syn^{ext} != 1`, printed Eq. (24) cannot match Eq. (20):
       explicitly audited at paper defaults (`k_ext = 1/5, v_ext = 10`, residual error `+RE`),
       Fig. 8(b) (`k_ext = 1/2, v_ext = 10`, residual error `+4 * RE`), and uncoupled limit
       (`k_ext = 0`, residual error `-RE`).
    3. Exact shunting discrepancy between the full network Eqs. (7)–(10) and repaired non-shunted
       Eq. (20): `-k_ext * RE^2` in `tau_E * dRE/dt` and `-k_ext * RE * VE` in `tau_E * dVE/dt`. -/
theorem solution_network_steady_state_and_eq24_erratum
    {N : ℕ} (p : EIParams) (w : Fin N → Fin N → ℝ) (i : Fin N)
    (hrow : ∑ j : Fin N, w i j = 1) (RE RI VE VI : ℝ) :
    (∀ kext vExt : ℝ,
      eiVoltEqRepairedNonShuntedE p w kext vExt i RE RI VE VI -
        eiVoltEqPrintedE p RE RI VE VI = (kext * vExt - 1) * RE) ∧
    (0 < RE →
      (∀ kext vExt : ℝ, kext * vExt ≠ 1 →
        eiVoltEqPrintedE p RE RI VE VI = 0 →
        eiVoltEqRepairedNonShuntedE p w kext vExt i RE RI VE VI ≠ 0) ∧
      eiVoltEqRepairedNonShuntedE p w (1 / 5) 10 i RE RI VE VI -
        eiVoltEqPrintedE p RE RI VE VI = RE ∧
      eiVoltEqRepairedNonShuntedE p w (1 / 2) 10 i RE RI VE VI -
        eiVoltEqPrintedE p RE RI VE VI = 4 * RE ∧
      eiVoltEqRepairedNonShuntedE p w 0 10 i RE RI VE VI -
        eiVoltEqPrintedE p RE RI VE VI = -RE) ∧
    (∀ kext vExt : ℝ,
      eiRateEqFullShuntedE p w kext i RE RI VE - eiRateEqResidualE p RE RI VE =
        -kext * RE ^ 2 ∧
      eiVoltEqFullShuntedE p w kext vExt i RE RI VE VI -
        eiVoltEqRepairedNonShuntedE p w kext vExt i RE RI VE VI = -kext * RE * VE) := by
  have hdiff : ∀ kext vExt : ℝ,
      eiVoltEqRepairedNonShuntedE p w kext vExt i RE RI VE VI -
        eiVoltEqPrintedE p RE RI VE VI = (kext * vExt - 1) * RE := by
    intro kext vExt
    simp only [eiVoltEqRepairedNonShuntedE, eiVoltEqPrintedE]
    have hsum : ∑ j : Fin N, kext * vExt * w i j = kext * vExt := by
      rw [← Finset.mul_sum, hrow, mul_one]
    rw [hsum]
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · intro hRE
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro kext vExt hne hpr
      have hd := hdiff kext vExt
      rw [hpr, sub_zero] at hd
      rw [hd]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (ne_of_gt hRE)
    · rw [hdiff]; ring
    · rw [hdiff]; ring
    · rw [hdiff]; ring
  · intro kext vExt
    have hsum1 : ∑ j : Fin N, kext * w i j * RE = kext * RE := by
      have : (fun j : Fin N => kext * w i j * RE) = (fun j : Fin N => (kext * RE) * w i j) := by
        ext j; ring
      rw [this, ← Finset.mul_sum, hrow, mul_one]
    have hsum2 : ∑ j : Fin N, kext * vExt * w i j = kext * vExt := by
      rw [← Finset.mul_sum, hrow, mul_one]
    constructor
    · simp only [eiRateEqFullShuntedE]
      rw [hsum1]
      ring
    · simp only [eiVoltEqFullShuntedE, eiVoltEqRepairedNonShuntedE]
      rw [hsum1, hsum2]
      ring

/-! ### Theorem 7: Master-stability Kronecker block diagonalization & Line-199 erratum -/

/-- Theorem 7 (Eqs. (25)–(27) & line 199):
    1. Repaired Kronecker Master-Stability Theorem: for ANY diagonalizable delay-weighted
       matrix `W = w_tilde(lam)` with `Pinv * W * P = diag(gamma_1, ..., gamma_N)`, the
       transformation `P x I_M` block-diagonalizes `networkSpectralMatrix A B W lam` and
       factors its determinant as `prod_mu det(lam * I_M - A - gamma_mu * B)` (repairing
       the `I_m -> I_M` typo in Eq. (27)).
    2. Uniform-delay special case: when `W = c * w` (`T_{ij} = T, alpha_{ij} = alpha`), the
       line-199 biorthogonal formula `sum_{i,j} W_{ij} u_i v_j` IS an exact eigenvalue `c * nu`.
    3. Formal Disproof of line 199 for heterogeneous tract-length delays: on the 3-node
       symmetric row-stochastic SC matrix `sc3Symmetric` with normalized eigenvector `v1Unit3`
       and delay matrix `wTilde3 a`:
       - `gamma1Line199 a = (2 + a) / 3`,
       - `det(gamma1Line199 a * I_3 - wTilde3 a) = -(a - 1)^2 * (5 * a + 4) / 108`,
       - nonzero for all `a != 1, 5 * a + 4 != 0`,
       - at the Hopf point `a = -1`, `gamma1Line199 (-1) = 1/3` gives `det = 1/27 != 0` while
         the true characteristic polynomial is `(gamma + 1) * (gamma - 1/2)^2`,
       - and `wTilde3 a * v1Unit3 != gamma1Line199 a * v1Unit3` for EVERY `a != 1`. -/
theorem solution_master_stability_kronecker_block_diag_and_line199_erratum :
    (∀ {N M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (W P Pinv : Matrix (Fin N) (Fin N) ℂ)
      (γ : Fin N → ℂ) (lam : ℂ),
      Pinv * P = 1 → P * Pinv = 1 → Pinv * W * P = Matrix.diagonal γ →
      (∀ μ ν : Fin N, ∀ r s : Fin M,
        ((Pinv ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) * networkSpectralMatrix A B W lam *
          (P ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ))) (μ, r) (ν, s) =
          if μ = ν then (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - A - γ μ • B) r s else 0) ∧
      Matrix.det (networkSpectralMatrix A B W lam) =
        ∏ μ : Fin N, Matrix.det (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - A - γ μ • B)) ∧
    (∀ {N : ℕ} (w : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) (c ν : ℂ),
      w *ᵥ v = ν • v → dotProduct u v = 1 →
      (∑ i : Fin N, ∑ j : Fin N, (c • w) i j * u i * v j) = c * ν ∧
      (c • w) *ᵥ v = (c * ν) • v) ∧
    (sc3Symmetric *ᵥ v1Unit3 = v1Unit3 ∧
      dotProduct v1Unit3 v1Unit3 = 1 ∧
      (∀ a : ℂ, gamma1Line199 a = (2 + a) / 3) ∧
      (∀ a : ℂ, Matrix.det (gamma1Line199 a • (1 : Matrix (Fin 3) (Fin 3) ℂ) - wTilde3 a) =
        -(a - 1) ^ 2 * (5 * a + 4) / 108) ∧
      (∀ a : ℂ, a ≠ 1 → 5 * a + 4 ≠ 0 →
        Matrix.det (gamma1Line199 a • (1 : Matrix (Fin 3) (Fin 3) ℂ) - wTilde3 a) ≠ 0) ∧
      (gamma1Line199 (-1) = 1 / 3 ∧
        Matrix.det (gamma1Line199 (-1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - wTilde3 (-1)) = 1 / 27 ∧
        (∀ γ : ℂ, Matrix.det (γ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - wTilde3 (-1)) =
          (γ + 1) * (γ - 1 / 2) ^ 2)) ∧
      (∀ a : ℂ, a ≠ 1 → wTilde3 a *ᵥ v1Unit3 ≠ gamma1Line199 a • v1Unit3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N M A B W P Pinv γ lam hPP1 _ hdiag
    set IM : Matrix (Fin M) (Fin M) ℂ := 1
    set IN : Matrix (Fin N) (Fin N) ℂ := 1
    set Q : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := P ⊗ₖ IM
    set Qinv : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := Pinv ⊗ₖ IM
    have hQQ : Qinv * Q = 1 := by
      show (Pinv ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) * (P ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) = 1
      rw [← Matrix.mul_kronecker_mul, hPP1, mul_one, Matrix.one_kronecker_one]
    have hsim : Qinv * networkSpectralMatrix A B W lam * Q =
        lam • (IN ⊗ₖ IM) - (IN ⊗ₖ A) - (Matrix.diagonal γ ⊗ₖ B) := by
      simp only [networkSpectralMatrix, Qinv, Q, IN, IM,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [IN, Matrix.mul_one, Matrix.one_mul, hPP1, hdiag]
    have hentry : ∀ μ ν : Fin N, ∀ r s : Fin M,
        (Qinv * networkSpectralMatrix A B W lam * Q) (μ, r) (ν, s) =
          if μ = ν then (lam • IM - A - γ μ • B) r s else 0 := by
      intro μ ν r s
      rw [hsim]
      by_cases hμν : μ = ν
      · subst hμν
        simp [IN, IM, Matrix.kroneckerMap_apply, Matrix.one_apply]
      · simp [IN, IM, Matrix.kroneckerMap_apply, hμν]
    refine ⟨hentry, ?_⟩
    set e := Equiv.prodComm (Fin N) (Fin M)
    have hreindex : Matrix.reindex e e (Qinv * networkSpectralMatrix A B W lam * Q) =
        Matrix.blockDiagonal (fun μ : Fin N => lam • IM - A - γ μ • B) := by
      ext ⟨r, μ⟩ ⟨s, ν⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
      exact hentry μ ν r s
    have hdetQ : Matrix.det Qinv * Matrix.det Q = 1 := by
      rw [← Matrix.det_mul, hQQ, Matrix.det_one]
    have hdet_sim : Matrix.det (Qinv * networkSpectralMatrix A B W lam * Q) =
        Matrix.det (networkSpectralMatrix A B W lam) := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc Matrix.det Qinv * Matrix.det (networkSpectralMatrix A B W lam) * Matrix.det Q
          = (Matrix.det Qinv * Matrix.det Q) * Matrix.det (networkSpectralMatrix A B W lam) := by ring
        _ = 1 * Matrix.det (networkSpectralMatrix A B W lam) := by rw [hdetQ]
        _ = Matrix.det (networkSpectralMatrix A B W lam) := one_mul _
    rw [← hdet_sim, ← Matrix.det_reindex_self e (Qinv * networkSpectralMatrix A B W lam * Q),
      hreindex, Matrix.det_blockDiagonal]
  · intro N w u v c ν hv huv
    have h1 : (∑ i : Fin N, ∑ j : Fin N, (c • w) i j * u i * v j) = c * ν := by
      have hrewrite : ∀ i : Fin N,
          (∑ j : Fin N, (c • w) i j * u i * v j) = c * u i * (w *ᵥ v) i := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hrewrite, hv, Pi.smul_apply, smul_eq_mul]
      have hfac : (∑ i : Fin N, c * u i * (ν * v i)) = c * ν * dotProduct u v := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hfac, huv, mul_one]
    have h2 : (c • w) *ᵥ v = (c * ν) • v := by
      rw [Matrix.smul_mulVec, hv, smul_smul]
    exact ⟨h1, h2⟩
  · have hsq3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
      have hreal : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = 1 / 3 := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
        linarith
      rw [← Complex.ofReal_mul, hreal]
      norm_num
    have hgam : ∀ a : ℂ, gamma1Line199 a = (2 + a) / 3 := by
      intro a
      simp only [gamma1Line199, wTilde3, v1Unit3, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hstep : ∀ x : ℂ, x * ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) =
          x * (1 / 3 : ℂ) := by
        intro x
        rw [mul_assoc, hsq3]
      simp_rw [hstep]
      ring
    have hdet_poly : ∀ a : ℂ,
        Matrix.det (gamma1Line199 a • (1 : Matrix (Fin 3) (Fin 3) ℂ) - wTilde3 a) =
          -(a - 1) ^ 2 * (5 * a + 4) / 108 := by
      intro a
      rw [hgam]
      simp [wTilde3, Matrix.det_fin_three, Fin.ext_iff]
      ring
    refine ⟨?_, ?_, hgam, hdet_poly, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [sc3Symmetric, v1Unit3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · simp only [dotProduct, v1Unit3, Fin.sum_univ_three]
      rw [hsq3]
      norm_num
    · intro a ha1 ha2
      rw [hdet_poly]
      have h1 : (a - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr ha1)
      have hnum : -(a - 1) ^ 2 * (5 * a + 4) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1) ha2
      exact div_ne_zero hnum (by norm_num)
    · refine ⟨by rw [hgam]; norm_num, by rw [hdet_poly]; norm_num, ?_⟩
      intro γ
      simp [wTilde3, Matrix.det_fin_three, Fin.ext_iff]
      ring
    · intro a ha heq
      have h0 := congrFun heq 0
      simp only [wTilde3, v1Unit3, hgam, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0
      have hv_ne : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
        exact_mod_cast ne_of_gt hpos
      have hcoef : (1 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) =
          ((2 + a) / 3) * ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
        linear_combination h0
      have h1 : (1 : ℂ) = (2 + a) / 3 := mul_right_cancel₀ hv_ne hcoef
      apply ha
      linear_combination -3 * h1

/-! ### Theorem 8: Row-normalized symmetric connectome spectrum & rank-1 determinant lemma -/

/-- Theorem 8 (Methods line 93, Eqs. (20), (27)):
    1. Row-normalized symmetric connectome `W = D^{-1} A`:
       - Exact row-stochasticity `W * 1 = 1` and stationary left eigenvector `u_i = d_i / sum d_k`.
       - Exact symmetric similarity `D^{1/2} W D^{-1/2} = S = S^T`.
       - Every complex eigenvalue `nu` of `W` is purely real (`nu.im = 0`) and lies in the unit
         interval (`‖nu‖ <= 1`), justifying real eigenmode ordering in Figs. 3–4.
    2. Rank-1 Master Stability Determinant Lemma: because `Dchi(xbar) = (1/tau_E) e_3 e_1^T`
       has rank 1, for EVERY `M x M` matrix `K` and scalar `s`,
       `det(K - s * e_r e_c^T) = det(K) - s * (adj K)_{c, r}` (exact affine linearity in
       `gamma_mu(lam)` for Eq. (27)). -/
theorem solution_row_normalized_connectome_real_spectrum_and_rank1_msf :
    (∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ),
      Aᵀ = A → (∀ i j, 0 ≤ A i j) → (∀ i, 0 < rowDegree A i) →
      (∀ i, ∑ j : Fin N, rowNormSC A i j = 1) ∧
      (∀ j, ∑ i : Fin N, rowDegree A i * rowNormSC A i j = rowDegree A j) ∧
      (symNormSC A)ᵀ = symNormSC A ∧
      (∀ i j, Real.sqrt (rowDegree A i) * rowNormSC A i j =
        symNormSC A i j * Real.sqrt (rowDegree A j)) ∧
      (∀ (ν : ℂ) (z : Fin N → ℂ),
        (∃ i, z i ≠ 0) →
        (∀ i, ∑ j : Fin N, ((rowNormSC A i j : ℝ) : ℂ) * z j = ν * z i) →
        ν.im = 0 ∧ ‖ν‖ ≤ 1)) ∧
    (∀ {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (r c : Fin M) (s : ℂ),
      Matrix.det (K - rankOneEntry r c s) = Matrix.det K - s * Matrix.adjugate K c r) := by
  constructor
  · intro N A hsym hnonneg hdeg
    have hrow : ∀ i : Fin N, ∑ j : Fin N, rowNormSC A i j = 1 := by
      intro i
      simp only [rowNormSC, Matrix.of_apply]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (hdeg i))
    have hleft : ∀ j : Fin N, ∑ i : Fin N, rowDegree A i * rowNormSC A i j = rowDegree A j := by
      intro j
      have hterm : ∀ i : Fin N, rowDegree A i * rowNormSC A i j = A j i := by
        intro i
        simp only [rowNormSC, Matrix.of_apply]
        rw [mul_div_cancel₀ _ (ne_of_gt (hdeg i))]
        have := congrFun (congrFun hsym j) i
        simpa [Matrix.transpose_apply] using this
      simp_rw [hterm]
      rfl
    have hsymS : (symNormSC A)ᵀ = symNormSC A := by
      ext i j
      simp only [Matrix.transpose_apply, symNormSC, Matrix.of_apply]
      have hij : A j i = A i j := by
        have := congrFun (congrFun hsym i) j
        simpa [Matrix.transpose_apply] using this
      rw [hij, mul_comm (rowDegree A j)]
    have hsimS : ∀ i j : Fin N,
        Real.sqrt (rowDegree A i) * rowNormSC A i j =
          symNormSC A i j * Real.sqrt (rowDegree A j) := by
      intro i j
      simp only [rowNormSC, symNormSC, Matrix.of_apply]
      have hdi : 0 < rowDegree A i := hdeg i
      have hdj : 0 < rowDegree A j := hdeg j
      rw [Real.sqrt_mul (le_of_lt hdi)]
      have hsi : Real.sqrt (rowDegree A i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdi)
      have hsj : Real.sqrt (rowDegree A j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdj)
      have hsq : Real.sqrt (rowDegree A i) ^ 2 = rowDegree A i := Real.sq_sqrt (le_of_lt hdi)
      field_simp [hsi, hsj, ne_of_gt hdi]
      rw [hsq]
      ring
    refine ⟨hrow, hleft, hsymS, hsimS, ?_⟩
    intro ν z ⟨i0, hz0⟩ heig
    set y : Fin N → ℂ := fun i => ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * z i
    have hy_eig : ∀ i : Fin N, ∑ j : Fin N, ((symNormSC A i j : ℝ) : ℂ) * y j = ν * y i := by
      intro i
      have hmul : ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) *
          (∑ j : Fin N, ((rowNormSC A i j : ℝ) : ℂ) * z j) =
          ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * (ν * z i) :=
        congrArg (fun x => ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * x) (heig i)
      rw [Finset.mul_sum] at hmul
      have hterm : ∀ j : Fin N,
          ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * (((rowNormSC A i j : ℝ) : ℂ) * z j) =
            ((symNormSC A i j : ℝ) : ℂ) * y j := by
        intro j
        simp only [y]
        have hcast : ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * ((rowNormSC A i j : ℝ) : ℂ) =
            ((symNormSC A i j : ℝ) : ℂ) * ((Real.sqrt (rowDegree A j) : ℝ) : ℂ) := by
          exact_mod_cast hsimS i j
        calc ((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * (((rowNormSC A i j : ℝ) : ℂ) * z j)
            = (((Real.sqrt (rowDegree A i) : ℝ) : ℂ) * ((rowNormSC A i j : ℝ) : ℂ)) * z j := by ring
          _ = (((symNormSC A i j : ℝ) : ℂ) * ((Real.sqrt (rowDegree A j) : ℝ) : ℂ)) * z j := by rw [hcast]
          _ = ((symNormSC A i j : ℝ) : ℂ) * (((Real.sqrt (rowDegree A j) : ℝ) : ℂ) * z j) := by ring
      simp_rw [hterm] at hmul
      rw [hmul]
      simp only [y]
      ring
    set Q : ℂ := ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (y i) * ((symNormSC A i j : ℝ) : ℂ) * y j
    set Ynorm : ℝ := ∑ i : Fin N, Complex.normSq (y i)
    have hYpos : 0 < Ynorm := by
      have hi0 : 0 < Complex.normSq (y i0) := by
        apply Complex.normSq_pos.mpr
        simp only [y]
        have hs0 : ((Real.sqrt (rowDegree A i0) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (hdeg i0))
        exact mul_ne_zero hs0 hz0
      have hle : Complex.normSq (y i0) ≤ Ynorm :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (y i)) (Finset.mem_univ i0)
      linarith
    have hQ_eq : Q = ν * (Ynorm : ℂ) := by
      have h1 : ∀ i : Fin N,
          (∑ j : Fin N, starRingEnd ℂ (y i) * ((symNormSC A i j : ℝ) : ℂ) * y j) =
            ν * (Complex.normSq (y i) : ℂ) := by
        intro i
        have hstep : (∑ j : Fin N, starRingEnd ℂ (y i) * ((symNormSC A i j : ℝ) : ℂ) * y j) =
            starRingEnd ℂ (y i) * (∑ j : Fin N, ((symNormSC A i j : ℝ) : ℂ) * y j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hstep, hy_eig i]
        have hns : starRingEnd ℂ (y i) * y i = (Complex.normSq (y i) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        calc starRingEnd ℂ (y i) * (ν * y i) = ν * (starRingEnd ℂ (y i) * y i) := by ring
          _ = ν * (Complex.normSq (y i) : ℂ) := by rw [hns]
      simp only [Q, Ynorm, Complex.ofReal_sum]
      simp_rw [h1, ← Finset.mul_sum]
    have hQ_conj : starRingEnd ℂ Q = Q := by
      simp only [Q, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hSji : symNormSC A j i = symNormSC A i j := by
        have := congrFun (congrFun hsymS i) j
        simpa [Matrix.transpose_apply] using this
      rw [hSji]
      ring
    have hνim : ν.im = 0 := by
      have him := congrArg Complex.im hQ_conj
      rw [hQ_eq] at him
      simp only [Complex.conj_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero] at him
      have hYne : Ynorm ≠ 0 := ne_of_gt hYpos
      nlinarith
    have hNpos : Nonempty (Fin N) := ⟨i0⟩
    obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin N)) (fun i => ‖z i‖)
      Finset.univ_nonempty
    have hmax_pos : 0 < ‖z imax‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr hz0) (hmax i0 (Finset.mem_univ i0))
    have hnorm_le : ‖ν‖ * ‖z imax‖ ≤ ‖z imax‖ := by
      have heq_norm : ‖ν‖ * ‖z imax‖ =
          ‖∑ j : Fin N, ((rowNormSC A imax j : ℝ) : ℂ) * z j‖ := by
        rw [heig imax, norm_mul]
      rw [heq_norm]
      calc ‖∑ j : Fin N, ((rowNormSC A imax j : ℝ) : ℂ) * z j‖
          ≤ ∑ j : Fin N, ‖((rowNormSC A imax j : ℝ) : ℂ) * z j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, rowNormSC A imax j * ‖z imax‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hw0 : 0 ≤ rowNormSC A imax j :=
              div_nonneg (hnonneg imax j) (le_of_lt (hdeg imax))
            rw [abs_of_nonneg hw0]
            exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) hw0
        _ = (∑ j : Fin N, rowNormSC A imax j) * ‖z imax‖ := (Finset.sum_mul ..).symm
        _ = ‖z imax‖ := by rw [hrow imax, one_mul]
    have hνle : ‖ν‖ ≤ 1 := by nlinarith
    exact ⟨hνim, hνle⟩
  · intro M K r c s
    have hsplit : K - rankOneEntry r c s =
        Matrix.updateRow K r (K r + (-s) • Pi.single c (1 : ℂ)) := by
      ext i j
      by_cases hi : i = r
      · subst hi
        by_cases hj : j = c
        · subst hj
          simp [rankOneEntry, Matrix.updateRow_self, Pi.single_eq_same]
          ring
        · simp [rankOneEntry, Matrix.updateRow_self, hj]
      · simp [rankOneEntry, hi]
    rw [hsplit, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hadj : Matrix.det (Matrix.updateRow K r (Pi.single c (1 : ℂ))) = Matrix.adjugate K c r := by
      rw [Matrix.det_eq_sum_mul_adjugate_row (Matrix.updateRow K r (Pi.single c (1 : ℂ))) r]
      have hrow_single : ∀ j : Fin M,
          Matrix.updateRow K r (Pi.single c (1 : ℂ)) r j = if j = c then 1 else 0 := by
        intro j
        by_cases hj : j = c
        · subst hj; simp [Matrix.updateRow_self, Pi.single_eq_same]
        · simp [Matrix.updateRow_self, hj]
      simp_rw [hrow_single]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
      congr 1
      ext i j
      by_cases hi : i = r
      · subst hi; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hi]
    rw [hadj]
    ring

end

end BioProblems.NextGenNeuralMassWholeBrainFC
