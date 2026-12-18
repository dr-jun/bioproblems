import BioProblems.Statements.PrionStrainCoexistence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Formal Proofs for Prion Strain Coexistence and Co-Stability (Lemarre, Pujo-Menjouet & Sindi 2019)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
and all 5 verbatim-verified published mathematical errata for:

Paul Lemarre, Laurent Pujo-Menjouet & Suzanne S. Sindi (2019),
*Generalizing a mathematical model of prion aggregation allows strain coexistence and
co-stability by including a novel misfolded species*,
*Journal of Mathematical Biology* 78(1), 465-495,
DOI:10.1007/s00285-018-1280-4, PMID:30116882, PMCID:PMC6399074.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.PrionStrainCoexistence

noncomputable section

open Matrix Finset

/-! ### Auxiliary Analytical, Spectral, Routh-Hurwitz & Matrix Lyapunov Helpers -/

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  have hs0 : ∀ i : Fin 3, (0 : Fin 4).succAbove i = i.succ := fun _ => rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hf2 : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [hs0, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hf2, hv3,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

private lemma strainThreshold_pos (s : StrainNPParams) : 0 < strainThreshold s := by
  unfold strainThreshold
  have h1 : 0 < s.μ + s.β * s.x := by nlinarith [s.hμ, s.hβ, s.hx]
  exact div_pos (sq_pos_of_pos h1) (mul_pos s.hβ s.hτ)

private lemma strainDisassembly_pos (s : StrainNPParams) : 0 < strainDisassembly s := by
  unfold strainDisassembly
  exact div_pos (mul_pos s.hβ (sq_pos_of_pos s.hx)) s.hτ

private lemma strainThreshold_sub_disassembly (s : StrainNPParams) :
    strainThreshold s - strainDisassembly s = s.μ * (s.μ + 2 * s.β * s.x) / (s.β * s.τ) := by
  unfold strainThreshold strainDisassembly
  have hβ : s.β ≠ 0 := ne_of_gt s.hβ
  have hτ : s.τ ≠ 0 := ne_of_gt s.hτ
  field_simp
  ring

private lemma strainThreshold_gt_disassembly (s : StrainNPParams) :
    strainDisassembly s < strainThreshold s := by
  have h := strainThreshold_sub_disassembly s
  have h1 : 0 < s.μ + 2 * s.β * s.x := by nlinarith [s.hμ, s.hβ, s.hx]
  have hpos : 0 < s.μ * (s.μ + 2 * s.β * s.x) / (s.β * s.τ) :=
    div_pos (mul_pos s.hμ h1) (mul_pos s.hβ s.hτ)
  linarith

private lemma tau_mul_threshold_sub (s : StrainNPParams) :
    s.τ * strainThreshold s - s.β * s.x ^ 2 = s.μ * (s.μ + 2 * s.β * s.x) / s.β := by
  unfold strainThreshold
  have hβ : s.β ≠ 0 := ne_of_gt s.hβ
  have hτ : s.τ ≠ 0 := ne_of_gt s.hτ
  field_simp
  ring

private lemma domWeight_pos (s : StrainNPParams) : 0 < domWeight s := by
  unfold domWeight
  rw [tau_mul_threshold_sub]
  have h1 : 0 < s.μ + 2 * s.β * s.x := by nlinarith [s.hμ, s.hβ, s.hx]
  have hden : 0 < s.μ * (s.μ + 2 * s.β * s.x) / s.β := div_pos (mul_pos s.hμ h1) s.hβ
  have hnum : 0 < s.β * s.x ^ 2 := mul_pos s.hβ (sq_pos_of_pos s.hx)
  linarith [div_pos hnum hden]

private lemma basicReproNumber_eq_ratio {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) :
    basicReproNumber p i = (p.lam / p.γ) / strainThreshold (p.strain i) := by
  unfold basicReproNumber strainThreshold
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ
  have hβ : (p.strain i).β ≠ 0 := ne_of_gt (p.strain i).hβ
  have hτ : (p.strain i).τ ≠ 0 := ne_of_gt (p.strain i).hτ
  have hsum : (p.strain i).μ + (p.strain i).β * (p.strain i).x ≠ 0 := by
    nlinarith [(p.strain i).hμ, (p.strain i).hβ, (p.strain i).hx]
  field_simp

private lemma volterraPhi_nonneg {ξ ξs : ℝ} (hξ : 0 < ξ) (hξs : 0 < ξs) :
    0 ≤ volterraPhi ξ ξs := by
  unfold volterraPhi
  have hlog : Real.log (ξ / ξs) ≤ ξ / ξs - 1 := Real.log_le_sub_one_of_pos (div_pos hξ hξs)
  have hmul : ξs * Real.log (ξ / ξs) ≤ ξs * (ξ / ξs - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hξs)
  have hsimp : ξs * (ξ / ξs - 1) = ξ - ξs := by
    have hne : ξs ≠ 0 := ne_of_gt hξs
    field_simp
  linarith

private lemma volterraPhi_eq_zero_iff {ξ ξs : ℝ} (hξ : 0 < ξ) (hξs : 0 < ξs) :
    volterraPhi ξ ξs = 0 ↔ ξ = ξs := by
  constructor
  · intro h0
    by_contra hne
    have hdiv : ξ / ξs ≠ 1 := by
      intro h1
      apply hne
      exact (div_eq_one_iff_eq (ne_of_gt hξs)).mp h1
    have hlt : Real.log (ξ / ξs) < ξ / ξs - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hξ hξs) hdiv
    have hmul : ξs * Real.log (ξ / ξs) < ξs * (ξ / ξs - 1) :=
      mul_lt_mul_of_pos_left hlt hξs
    have hsimp : ξs * (ξ / ξs - 1) = ξ - ξs := by
      have hξs0 : ξs ≠ 0 := ne_of_gt hξs
      field_simp
    unfold volterraPhi at h0
    linarith
  · intro heq
    subst heq
    unfold volterraPhi
    rw [div_self (ne_of_gt hξ), Real.log_one]
    ring

private lemma amgm3_le_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 - x - y - (x * y)⁻¹ ≤ 0 := by
  set a : ℝ := x ^ ((1 : ℝ) / 3)
  set b : ℝ := y ^ ((1 : ℝ) / 3)
  set c : ℝ := (x * y)⁻¹ ^ ((1 : ℝ) / 3)
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hb : 0 < b := Real.rpow_pos_of_pos hy _
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hx hy)) _
  have ha3 : a ^ 3 = x := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  have hb3 : b ^ 3 = y := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy)]
    norm_num
  have hc3 : c ^ 3 = (x * y)⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (inv_pos.mpr (mul_pos hx hy)))]
    norm_num
  have habc : a * b * c = 1 := by
    have h3 : (a * b * c) ^ 3 = 1 := by
      calc
        (a * b * c) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 := by ring
        _ = x * y * (x * y)⁻¹ := by rw [ha3, hb3, hc3]
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (mul_pos hx hy))
    have hpos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
    nlinarith [sq_nonneg (a * b * c - 1), h3]
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
  have hnonneg : 0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
    rw [hid]
    have hs : 0 < a + b + c := by linarith
    positivity
  rw [ha3, hb3, hc3] at hnonneg
  have h3eq : 3 * a * b * c = 3 := by
    calc
      3 * a * b * c = 3 * (a * b * c) := by ring
      _ = 3 := by rw [habc]; ring
  linarith

private lemma amgm3_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 - x - y - (x * y)⁻¹ = 0 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h0
    set a : ℝ := x ^ ((1 : ℝ) / 3)
    set b : ℝ := y ^ ((1 : ℝ) / 3)
    set c : ℝ := (x * y)⁻¹ ^ ((1 : ℝ) / 3)
    have ha : 0 < a := Real.rpow_pos_of_pos hx _
    have hb : 0 < b := Real.rpow_pos_of_pos hy _
    have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hx hy)) _
    have ha3 : a ^ 3 = x := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx)]
      norm_num
    have hb3 : b ^ 3 = y := by
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy)]
      norm_num
    have hc3 : c ^ 3 = (x * y)⁻¹ := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (inv_pos.mpr (mul_pos hx hy)))]
      norm_num
    have habc : a * b * c = 1 := by
      have h3 : (a * b * c) ^ 3 = 1 := by
        calc
          (a * b * c) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 := by ring
          _ = x * y * (x * y)⁻¹ := by rw [ha3, hb3, hc3]
          _ = 1 := mul_inv_cancel₀ (ne_of_gt (mul_pos hx hy))
      have hpos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
      nlinarith [sq_nonneg (a * b * c - 1), h3]
    have hsum0 : (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 0 := by
      have hid : (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) =
          a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) := by ring
      rw [hid, ha3, hb3, hc3, habc]
      linarith
    have hpos_s : 0 < (1 / 2 : ℝ) * (a + b + c) := by linarith
    have hsq0 : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hsum0 with h1 | h2
      · linarith
      · exact h2
    have hab : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hbc : b = c := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have ha1 : a = 1 := by
      have h1 : a ^ 3 = 1 := by
        calc
          a ^ 3 = a * a * a := by ring
          _ = a * b * c := by rw [← hab, ← hbc, ← hab]
          _ = 1 := habc
      nlinarith [sq_nonneg (a - 1), h1]
    have hb1 : b = 1 := by linarith
    exact ⟨by rw [← ha3, ha1]; norm_num, by rw [← hb3, hb1]; norm_num⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Core algebraic 4th-order Routh-Hurwitz theorem: if `a1, a2, a3, a4 > 0` and
    `Delta_3 = a1*a2*a3 - a3^2 - a1^2*a4 > 0`, every complex root of
    `z^4 + a1 z^3 + a2 z^2 + a3 z + a4 = 0` has strictly negative real part. -/
private lemma routh_hurwitz_deg4 {a1 a2 a3 a4 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hD3 : 0 < a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4) :
    ∀ z : ℂ, z ^ 4 + (a1 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a3 : ℂ) * z + (a4 : ℂ) = 0 →
      z.re < 0 := by
  rintro ⟨x, y⟩ hz
  by_contra hge
  push Not at hge
  have hge' : 0 ≤ x := hge
  have hre : x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 + a1 * (x ^ 3 - 3 * x * y ^ 2) +
      a2 * (x ^ 2 - y ^ 2) + a3 * x + a4 = 0 := by
    have h := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, pow_succ, pow_zero, Complex.one_re, Complex.one_im,
      Complex.mul_im] at h
    linarith
  have him : y * (4 * x ^ 3 - 4 * x * y ^ 2 + a1 * (3 * x ^ 2 - y ^ 2) + 2 * a2 * x + a3) = 0 := by
    have h := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, pow_succ, pow_zero, Complex.one_re, Complex.one_im,
      Complex.mul_re] at h
    linarith
  by_cases hy0 : y = 0
  · rw [hy0] at hre
    have hpos : 0 < x ^ 4 + a1 * x ^ 3 + a2 * x ^ 2 + a3 * x + a4 := by
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hx3 : 0 ≤ x ^ 3 := by positivity
      have hx4 : 0 ≤ x ^ 4 := by positivity
      nlinarith
    linarith
  · have him2 : (4 * x + a1) * y ^ 2 = 4 * x ^ 3 + 3 * a1 * x ^ 2 + 2 * a2 * x + a3 := by
      rcases mul_eq_zero.mp him with h1 | h2
      · exact absurd h1 hy0
      · linarith
    set D : ℝ := 4 * x + a1
    set N : ℝ := 4 * x ^ 3 + 3 * a1 * x ^ 2 + 2 * a2 * x + a3
    have hDy2 : D * y ^ 2 = N := him2
    have helim : N ^ 2 + (-6 * x ^ 2 - 3 * a1 * x - a2) * (N * D) +
        (x ^ 4 + a1 * x ^ 3 + a2 * x ^ 2 + a3 * x + a4) * D ^ 2 = 0 := by
      linear_combination
        D ^ 2 * hre + (N + D * y ^ 2 + (-6 * x ^ 2 - 3 * a1 * x - a2) * D) * (-hDy2)
    have hpoly_id : -(N ^ 2 + (-6 * x ^ 2 - 3 * a1 * x - a2) * (N * D) +
        (x ^ 4 + a1 * x ^ 3 + a2 * x ^ 2 + a3 * x + a4) * D ^ 2) =
        64 * x ^ 6 + 96 * a1 * x ^ 5 + 16 * (3 * a1 ^ 2 + 2 * a2) * x ^ 4 +
        8 * a1 * (a1 ^ 2 + 4 * a2) * x ^ 3 +
        4 * (2 * a1 ^ 2 * a2 + (a1 * a3 + a2 ^ 2 - 4 * a4)) * x ^ 2 +
        2 * a1 * (a1 * a3 + a2 ^ 2 - 4 * a4) * x +
        (a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4) := by
      dsimp [N, D]
      ring
    have hkey : 0 < a1 * a3 + a2 ^ 2 - 4 * a4 := by
      have hsq : a1 ^ 2 * (a1 * a3 + a2 ^ 2 - 4 * a4) =
          a1 ^ 3 * a3 + (a1 * a2 - 2 * a3) ^ 2 + 4 * (a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4) := by
        ring
      have hpos_rhs : 0 < a1 ^ 3 * a3 + (a1 * a2 - 2 * a3) ^ 2 +
          4 * (a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4) := by
        have h1 : 0 < a1 ^ 3 * a3 := mul_pos (pow_pos ha1 3) ha3
        have h2 : 0 ≤ (a1 * a2 - 2 * a3) ^ 2 := sq_nonneg _
        linarith
      nlinarith [sq_pos_of_pos ha1]
    have hpos_sum : 0 < 64 * x ^ 6 + 96 * a1 * x ^ 5 + 16 * (3 * a1 ^ 2 + 2 * a2) * x ^ 4 +
        8 * a1 * (a1 ^ 2 + 4 * a2) * x ^ 3 +
        4 * (2 * a1 ^ 2 * a2 + (a1 * a3 + a2 ^ 2 - 4 * a4)) * x ^ 2 +
        2 * a1 * (a1 * a3 + a2 ^ 2 - 4 * a4) * x +
        (a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4) := by
      have t6 : 0 ≤ 64 * x ^ 6 := by positivity
      have t5 : 0 ≤ 96 * a1 * x ^ 5 := by positivity
      have t4 : 0 ≤ 16 * (3 * a1 ^ 2 + 2 * a2) * x ^ 4 := by positivity
      have t3 : 0 ≤ 8 * a1 * (a1 ^ 2 + 4 * a2) * x ^ 3 := by positivity
      have t2 : 0 ≤ 4 * (2 * a1 ^ 2 * a2 + (a1 * a3 + a2 ^ 2 - 4 * a4)) * x ^ 2 := by positivity
      have t1 : 0 ≤ 2 * a1 * (a1 * a3 + a2 ^ 2 - 4 * a4) * x := by positivity
      linarith
    linarith

/-- Exact Faddeev-LeVerrier identity for any `4 x 4` real matrix `J` and complex `z`:
    `det (z • 1 - J_C) = z^4 + a1 z^3 + a2 z^2 + a3 z + a4`. -/
private lemma det_sub_fin4_eq_charPoly4 (J : Matrix (Fin 4) (Fin 4) ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map (Complex.ofReal : ℝ → ℂ)) =
      z ^ 4 + ((charPoly4Coeffs J).1 : ℂ) * z ^ 3 + ((charPoly4Coeffs J).2.1 : ℂ) * z ^ 2 +
      ((charPoly4Coeffs J).2.2.1 : ℂ) * z + ((charPoly4Coeffs J).2.2.2 : ℂ) := by
  unfold charPoly4Coeffs
  simp only [det_fin_four, Matrix.trace, Matrix.diag, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul]
  norm_num
  push_cast
  ring

/-- Closed-form Faddeev-LeVerrier coefficients for any `4 x 4` matrix of the sparse
    template-assistance Jacobian shape `!![a, b, 0, 0; c, d, e, 0; 0, 0, f, g; 0, h, k, m]`. -/
private lemma charPoly4Coeffs_taShape (a b c d e f g h k m : ℝ) :
    charPoly4Coeffs !![a, b, 0, 0; c, d, e, 0; 0, 0, f, g; 0, h, k, m] =
      (-(a + d + f + m),
       a * d - b * c + (a + d) * (f + m) + f * m - g * k,
       -((a * d - b * c) * (f + m) + (a + d) * (f * m - g * k) + e * g * h),
       (a * d - b * c) * (f * m - g * k) + a * e * g * h) := by
  unfold charPoly4Coeffs
  ext <;>
    simp only [det_fin_four, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val] <;>
    ring

/-- Connecting any eigenpair `(lam, z)` of `J_C` to vanishing of `det (lam • 1 - J_C)`. -/
private lemma det_sub_eq_zero_of_eigenpair {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (z : Fin n → ℂ) (hz : z ≠ 0)
    (heig : (J.map (Complex.ofReal : ℝ → ℂ)) *ᵥ z = lam • z) :
    Matrix.det (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map (Complex.ofReal : ℝ → ℂ)) = 0 := by
  have hmul : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map (Complex.ofReal : ℝ → ℂ)) *ᵥ z = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz, hmul⟩

/-- Full 4D Routh-Hurwitz matrix criterion: `a1, a2, a3, a4, Delta_3 > 0 -> IsHurwitz J`. -/
private lemma isHurwitz_of_routh_hurwitz_4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (ha1 : 0 < (charPoly4Coeffs J).1)
    (ha2 : 0 < (charPoly4Coeffs J).2.1)
    (ha3 : 0 < (charPoly4Coeffs J).2.2.1)
    (ha4 : 0 < (charPoly4Coeffs J).2.2.2)
    (hD3 : 0 < (charPoly4Coeffs J).1 * (charPoly4Coeffs J).2.1 * (charPoly4Coeffs J).2.2.1 -
      (charPoly4Coeffs J).2.2.1 ^ 2 - (charPoly4Coeffs J).1 ^ 2 * (charPoly4Coeffs J).2.2.2) :
    IsHurwitz J := by
  intro lam z hz heig
  have hdet := det_sub_eq_zero_of_eigenpair J lam z hz heig
  rw [det_sub_fin4_eq_charPoly4] at hdet
  exact routh_hurwitz_deg4 ha1 ha2 ha3 ha4 hD3 lam hdet

/-- Positive trace of a `4 x 4` real matrix forbids Hurwitz stability. -/
private lemma not_isHurwitz_of_trace_pos_4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (htr : 0 < Matrix.trace J) : ¬ IsHurwitz J := by
  intro hH
  set a1 : ℝ := (charPoly4Coeffs J).1
  set a2 : ℝ := (charPoly4Coeffs J).2.1
  set a3 : ℝ := (charPoly4Coeffs J).2.2.1
  set a4 : ℝ := (charPoly4Coeffs J).2.2.2
  have ha1 : a1 = -Matrix.trace J := rfl
  set p : Polynomial ℂ :=
    Polynomial.X ^ 4 + Polynomial.C (a1 : ℂ) * Polynomial.X ^ 3 +
    Polynomial.C (a2 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (a3 : ℂ) * Polynomial.X +
    Polynomial.C (a4 : ℂ)
  have hdeg : p.natDegree = 4 := by
    dsimp [p]
    compute_degree!
  have hmonic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp [p]
    simp [Polynomial.coeff_X_pow]
  have hcard : p.roots.card = 4 := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, hdeg]
  have hex_roots : ∃ r1 r2 r3 r4 : ℂ, p.roots = {r1, r2, r3, r4} := by
    obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
    rw [← hl] at hcard ⊢
    rcases l with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩ <;> simp at hcard
    exact ⟨r1, r2, r3, r4, rfl⟩
  obtain ⟨r1, r2, r3, r4, hroots_eq⟩ := hex_roots
  have hp_prod : p = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) := by
    have hsplit := (IsAlgClosed.splits p).eq_prod_roots_of_monic hmonic
    rw [hroots_eq] at hsplit
    simpa [mul_assoc] using hsplit
  have hcoeff3 : (a1 : ℂ) = -(r1 + r2 + r3 + r4) := by
    have h1 : p.coeff 3 = (a1 : ℂ) := by
      dsimp [p]
      simp [Polynomial.coeff_X_pow]
    have h2 : p.coeff 3 = -(r1 + r2 + r3 + r4) := by
      rw [hp_prod]
      have hexp : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
          (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) =
          Polynomial.X ^ 4 + Polynomial.C (-(r1 + r2 + r3 + r4)) * Polynomial.X ^ 3 +
          Polynomial.C (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * Polynomial.X ^ 2 +
          Polynomial.C (-(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4)) * Polynomial.X +
          Polynomial.C (r1 * r2 * r3 * r4) := by
        simp only [map_add, map_neg, map_mul]
        ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    exact h1.symm.trans h2
  have hroot_neg : ∀ r : ℂ, r ∈ p.roots → r.re < 0 := by
    intro r hr
    have heval : Polynomial.eval r p = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hr
    have hdet : Matrix.det (r • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        J.map (Complex.ofReal : ℝ → ℂ)) = 0 := by
      rw [det_sub_fin4_eq_charPoly4]
      simpa [p, a1, a2, a3, a4] using heval
    obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have heig : J.map (Complex.ofReal : ℝ → ℂ) *ᵥ v = r • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
      exact (sub_eq_zero.mp hvmul).symm
    exact hH r v hv0 heig
  have hr1 : r1.re < 0 := hroot_neg r1 (by rw [hroots_eq]; simp)
  have hr2 : r2.re < 0 := hroot_neg r2 (by rw [hroots_eq]; simp)
  have hr3 : r3.re < 0 := hroot_neg r3 (by rw [hroots_eq]; simp)
  have hr4 : r4.re < 0 := hroot_neg r4 (by rw [hroots_eq]; simp)
  have hre := congrArg Complex.re hcoeff3
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.add_re] at hre
  linarith

/-- Any symmetric strictly diagonally dominant real matrix is strictly positive definite. -/
private lemma posDef_of_symm_sdd {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hsym : Sᵀ = S) (hsdd : IsStrictlyDiagDominant S) :
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (S *ᵥ v) := by
  intro v hv
  have hex : ∃ i0 : Fin n, v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  have hquad : v ⬝ᵥ (S *ᵥ v) =
      ∑ i : Fin n, S i i * (v i) ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, S i j * (v i * v j) := by
    simp only [dotProduct, mulVec]
    calc
      ∑ i : Fin n, v i * ∑ j : Fin n, S i j * v j
          = ∑ i : Fin n, ∑ j : Fin n, S i j * (v i * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, (S i i * (v i) ^ 2 + ∑ j ∈ Finset.univ.erase i, S i j * (v i * v j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            ring
      _ = _ := Finset.sum_add_distrib
  have hbound : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-(|S i j| * ((v i) ^ 2 + (v j) ^ 2) / 2)) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, S i j * (v i * v j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have habs : -( |S i j| * |v i * v j| ) ≤ S i j * (v i * v j) := by
      have := neg_abs_le (S i j * (v i * v j))
      rwa [abs_mul] at this
    have hamgm : |v i * v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
      have h1 : |v i| ^ 2 = (v i) ^ 2 := sq_abs _
      have h2 : |v j| ^ 2 = (v j) ^ 2 := sq_abs _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hamgm (abs_nonneg (S i j))
    linarith
  have hsym_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v j) ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v i) ^ 2 := by
    have h1 : ∀ f : Fin n → Fin n → ℝ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp [Finset.mem_erase, Finset.mem_filter]
    rw [h1, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [hij]
    · have hji : i ≠ j := Ne.symm hij
      have hSji : S j i = S i j := by
        have := congr_fun (congr_fun hsym i) j
        simpa [Matrix.transpose_apply] using this
      simp [hij, hji, hSji]
  have hsplit : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-(|S i j| * ((v i) ^ 2 + (v j) ^ 2) / 2)) =
      -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |S i j|) * (v i) ^ 2) := by
    have hhalf : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * ((v i) ^ 2 + (v j) ^ 2) / 2 =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v i) ^ 2 +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v j) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-(|S i j| * ((v i) ^ 2 + (v j) ^ 2) / 2))
          = -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * ((v i) ^ 2 + (v j) ^ 2) / 2) := by
            simp only [Finset.sum_neg_distrib]
      _ = -((1 / 2 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v i) ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v j) ^ 2)) := by rw [hhalf]
      _ = -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| * (v i) ^ 2) := by
            rw [hsym_sum]; ring
      _ = -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |S i j|) * (v i) ^ 2) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hlower : ∑ i : Fin n, (S i i - ∑ j ∈ Finset.univ.erase i, |S i j|) * (v i) ^ 2 ≤
      v ⬝ᵥ (S *ᵥ v) := by
    rw [hquad]
    have hsub : ∑ i : Fin n, (S i i - ∑ j ∈ Finset.univ.erase i, |S i j|) * (v i) ^ 2 =
        ∑ i : Fin n, S i i * (v i) ^ 2 -
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |S i j|) * (v i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hpos_lower : 0 < ∑ i : Fin n, (S i i - ∑ j ∈ Finset.univ.erase i, |S i j|) * (v i) ^ 2 := by
    rcases hex with ⟨i0, hi0⟩
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
    · exact mul_nonneg (le_of_lt (sub_pos.mpr (hsdd i))) (sq_nonneg _)
    · exact mul_pos (sub_pos.mpr (hsdd i0)) (sq_pos_of_ne_zero hi0)
  linarith

private lemma dotProduct_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply]
  calc
    ∑ i : Fin n, (∑ j : Fin n, A j i * u j) * v i
        = ∑ i : Fin n, ∑ j : Fin n, u j * (A j i * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin n, ∑ i : Fin n, u j * (A j i * v i) := Finset.sum_comm
    _ = ∑ j : Fin n, u j * ∑ i : Fin n, A j i * v i := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Lower-triangular congruence with nonzero diagonal transfers strict positive definiteness
    from `S = C * M * Cᵀ` back to `M`. -/
private lemma posDef_of_congruence_sdd {n : ℕ} (M C : Matrix (Fin n) (Fin n) ℝ)
    (hMsym : Mᵀ = M)
    (hClow : C.BlockTriangular OrderDual.toDual)
    (hCdiag : ∀ i : Fin n, C i i ≠ 0)
    (hsdd : IsStrictlyDiagDominant (C * M * Cᵀ)) :
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
  have hCdet : C.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular C hClow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hCdiag i
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hCdet
  have hCTunit : IsUnit (Cᵀ).det := by rw [Matrix.det_transpose]; exact hCunit
  have hSsym : (C * M * Cᵀ)ᵀ = C * M * Cᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMsym, Matrix.mul_assoc]
  intro v hv
  set w : Fin n → ℝ := (Cᵀ)⁻¹ *ᵥ v
  have hw0 : w ≠ 0 := by
    intro hw
    apply hv
    calc
      v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (Cᵀ * (Cᵀ)⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv _ hCTunit]
      _ = Cᵀ *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hCw : Cᵀ *ᵥ w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hCTunit, Matrix.one_mulVec]
  have heq : v ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ ((C * M * Cᵀ) *ᵥ w) := by
    calc
      v ⬝ᵥ (M *ᵥ v) = (Cᵀ *ᵥ w) ⬝ᵥ (M *ᵥ (Cᵀ *ᵥ w)) := by rw [hCw]
      _ = w ⬝ᵥ (C *ᵥ (M *ᵥ (Cᵀ *ᵥ w))) := dotProduct_mulVec_transpose C w (M *ᵥ (Cᵀ *ᵥ w))
      _ = w ⬝ᵥ ((C * M * Cᵀ) *ᵥ w) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]
  exact posDef_of_symm_sdd (C * M * Cᵀ) hSsym hsdd w hw0

/-- General `n x n` complex matrix Lyapunov Hurwitz theorem: if `P = P^T > 0` and
    `Q = -(J^T P + P J) > 0`, then EVERY complex eigenvalue of `J` has `Re(lam) < 0`. -/
private lemma isHurwitz_of_lyapunov_matrix {n : ℕ} (J P : Matrix (Fin n) (Fin n) ℝ)
    (hPsym : Pᵀ = P)
    (hPpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (P *ᵥ v))
    (hQpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ v)) :
    IsHurwitz J := by
  intro lam z hz heig
  set u : Fin n → ℝ := fun i => (z i).re
  set w : Fin n → ℝ := fun i => (z i).im
  have hJu : J *ᵥ u = lam.re • u - lam.im • w := by
    ext i
    have h := congrArg Complex.re (congr_fun heig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply] at h ⊢
    rw [Complex.re_sum] at h
    simpa [u, w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  have hJw : J *ᵥ w = lam.im • u + lam.re • w := by
    ext i
    have h := congrArg Complex.im (congr_fun heig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply] at h ⊢
    rw [Complex.im_sum] at h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
    dsimp [u, w]
    linarith
  have hsym_dot : ∀ a b : Fin n → ℝ, a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
    intro a b
    calc
      a ⬝ᵥ (P *ᵥ b) = (Pᵀ *ᵥ a) ⬝ᵥ b := (dotProduct_mulVec_transpose P a b).symm
      _ = (P *ᵥ a) ⬝ᵥ b := by rw [hPsym]
      _ = b ⬝ᵥ (P *ᵥ a) := dotProduct_comm _ _
  have hquad_Q : ∀ v : Fin n → ℝ,
      v ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ v) = -(2 * (v ⬝ᵥ (P *ᵥ (J *ᵥ v)))) := by
    intro v
    have h1 : v ⬝ᵥ ((Jᵀ * P) *ᵥ v) = (J *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
      calc
        v ⬝ᵥ ((Jᵀ * P) *ᵥ v) = v ⬝ᵥ (Jᵀ *ᵥ (P *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
        _ = (Jᵀ *ᵥ (P *ᵥ v)) ⬝ᵥ v := dotProduct_comm _ _
        _ = (P *ᵥ v) ⬝ᵥ (J *ᵥ v) := dotProduct_mulVec_transpose J (P *ᵥ v) v
        _ = (J *ᵥ v) ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
    have h2 : (J *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ (J *ᵥ v)) := hsym_dot _ _
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add,
      h1, h2, Matrix.mulVec_mulVec]
    ring
  have hcalc : u ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ u) + w ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ w) =
      -(2 * lam.re * (u ⬝ᵥ (P *ᵥ u) + w ⬝ᵥ (P *ᵥ w))) := by
    rw [hquad_Q u, hquad_Q w, hJu, hJw]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [hsym_dot w u]
    ring
  have hne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hz
    funext i
    apply Complex.ext
    · simpa [u] using congr_fun hboth.1 i
    · simpa [w] using congr_fun hboth.2 i
  have hP_nonneg : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (P *ᵥ v) := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact le_of_lt (hPpos v hv)
  have hQ_nonneg : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ v) := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact le_of_lt (hQpos v hv)
  have hPsum : 0 < u ⬝ᵥ (P *ᵥ u) + w ⬝ᵥ (P *ᵥ w) := by
    rcases hne with hu | hw
    · linarith [hPpos u hu, hP_nonneg w]
    · linarith [hPpos w hw, hP_nonneg u]
  have hQsum : 0 < u ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ u) + w ⬝ᵥ ((-(Jᵀ * P + P * J)) *ᵥ w) := by
    rcases hne with hu | hw
    · linarith [hQpos u hu, hQ_nonneg w]
    · linarith [hQpos w hw, hQ_nonneg u]
  nlinarith

/-! ### Suite 1: Classical Multi-Strain NP Model, Competitive Exclusion & Erratum 4 -/

/-- **Suite 1 (`Sect. 2`, Eqs. 3-8, Theorem 1 & Appendix A.1 Erratum 4)**:
    Proves positive invariance and total mass dissipation of System (6), exact endemic
    feasibility `R_0^i > 1`, strict competitive exclusion (distinct `R_0^i` forbids coexistence),
    the repaired Appendix A.1 DFE Lyapunov proof (`dL/dt <= 0` when `max_i R_0^i <= 1`), and
    **Verbatim Erratum 4** (`-1/gamma` printed instead of `-gamma` in `Equ24`-`Equ25`, sign
    error in `Equ24` line 1, and `dL/dt = 0` at non-DFE states `(lambda/gamma, 0, P > 0)`). -/
theorem solution_classical_np_competitive_exclusion {N : ℕ} (p : MultiStrainNPParams N) :
    -- (a) Positive invariance of X = {V >= 0, U_i >= 0, P_i >= x_i U_i} and mass dissipation
    (∀ U : Fin N → ℝ, (∀ i, 0 ≤ U i) → 0 < npRhsV p 0 U) ∧
    (∀ (i : Fin N) (P : ℝ), 0 ≤ P → 0 ≤ npRhsU (p.strain i) 0 P) ∧
    (∀ (i : Fin N) (V U : ℝ), 0 ≤ V → 0 ≤ U →
      0 ≤ npRhsP (p.strain i) V U ((p.strain i).x * U) -
          (p.strain i).x * npRhsU (p.strain i) U ((p.strain i).x * U)) ∧
    (∀ (V : ℝ) (U P : Fin N → ℝ) (ε : ℝ),
      0 ≤ V → (∀ i, 0 ≤ P i) → ε ≤ p.γ → (∀ i, ε ≤ (p.strain i).μ) →
      npRhsV p V U + ∑ i : Fin N, npRhsP (p.strain i) V (U i) (P i) ≤
        p.lam - ε * (V + ∑ i : Fin N, P i)) ∧
    -- (b) Exact strain-i endemic equilibrium & feasibility equivalence R_0^i > 1
    (∀ i : Fin N,
      npRhsV p (strainThreshold (p.strain i)) (fun j => if j = i then npEndemicU p i else 0) = 0 ∧
      npRhsU (p.strain i) (npEndemicU p i) (npEndemicP p i) = 0 ∧
      npRhsP (p.strain i) (strainThreshold (p.strain i)) (npEndemicU p i) (npEndemicP p i) = 0 ∧
      (0 < npEndemicU p i ↔ 1 < basicReproNumber p i) ∧
      (0 < npEndemicP p i ↔ 1 < basicReproNumber p i) ∧
      (1 < basicReproNumber p i → (p.strain i).x * npEndemicU p i < npEndemicP p i)) ∧
    -- (c) Competitive exclusion (Eq. 8): coexistence forces equal R_0^i
    (∀ (V : ℝ) (U P : Fin N → ℝ) (i j : Fin N),
      npRhsU (p.strain i) (U i) (P i) = 0 → npRhsP (p.strain i) V (U i) (P i) = 0 → U i ≠ 0 →
      npRhsU (p.strain j) (U j) (P j) = 0 → npRhsP (p.strain j) V (U j) (P j) = 0 → U j ≠ 0 →
      V = (p.lam / p.γ) / basicReproNumber p i ∧ basicReproNumber p i = basicReproNumber p j) ∧
    -- (d) Repaired Appendix A.1 DFE Lyapunov proof (Equ23-Equ25)
    ((∀ i : Fin N, basicReproNumber p i ≤ 1) →
      (∀ i : Fin N, 0 < dfeLyapWeight p i) ∧
      (∀ (V : ℝ) (U P : Fin N → ℝ), (∀ i, 0 ≤ U i) → (∀ i, 0 ≤ P i) →
        0 ≤ dfeLyap p V U P ∧
        (dfeLyap p V U P = 0 ↔ V = p.lam / p.γ ∧ ∀ i, U i = 0 ∧ P i = 0) ∧
        dfeLyapDeriv p V U P =
          -p.γ * (V - p.lam / p.γ) ^ 2 -
            ∑ i : Fin N, (p.strain i).τ * U i *
              ((V - strainThreshold (p.strain i)) ^ 2 +
                (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
                  ((p.strain i).β * (p.strain i).τ) *
                  (strainThreshold (p.strain i) - p.lam / p.γ)) ∧
        dfeLyapDeriv p V U P ≤ 0)) ∧
    -- (e) Verbatim Erratum 4 (Equ24, Equ25, Par69)
    (∀ (V : ℝ) (U P : Fin N → ℝ),
      dfeLyapDeriv p V U P - dfeLyapDeriv_verbatimEqu25 p V U =
        -(p.γ - 1 / p.γ) * (V - p.lam / p.γ) ^ 2 ∧
      dfeLyapDeriv p V U P - dfeLyapDeriv_verbatimEqu24Line1 p V U =
        2 * (V - p.lam / p.γ) * ∑ i : Fin N, (p.strain i).β * (p.strain i).x ^ 2 * U i ∧
      dfeLyapDeriv p (p.lam / p.γ) (fun _ => 0) P = 0) := by
  have hderiv_gen : ∀ (V : ℝ) (U P : Fin N → ℝ),
      dfeLyapDeriv p V U P =
        -p.γ * (V - p.lam / p.γ) ^ 2 -
          ∑ i : Fin N, (p.strain i).τ * U i *
            ((V - strainThreshold (p.strain i)) ^ 2 +
              (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
                ((p.strain i).β * (p.strain i).τ) *
                (strainThreshold (p.strain i) - p.lam / p.γ)) := by
    intro V U P
    unfold dfeLyapDeriv npRhsV npRhsU npRhsP
    have hγ : p.γ ≠ 0 := ne_of_gt p.hγ
    have hfirst : (V - p.lam / p.γ) *
        (p.lam - p.γ * V +
          ∑ i : Fin N, (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i)) =
        -p.γ * (V - p.lam / p.γ) ^ 2 +
        ∑ i : Fin N, (V - p.lam / p.γ) *
          (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      field_simp
      ring
    rw [hfirst, add_assoc, ← Finset.sum_add_distrib]
    have hneg_sum : ∑ i : Fin N,
        ((V - p.lam / p.γ) * (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i) +
          dfeLyapWeight p i *
            ((p.strain i).μ / (p.strain i).β *
                ((p.strain i).β * P i - (p.strain i).μ * U i - 2 * (p.strain i).β * (p.strain i).x * U i) +
              ((p.strain i).τ * V * U i - (p.strain i).μ * P i - (p.strain i).β * (p.strain i).x ^ 2 * U i))) =
        -(∑ i : Fin N, (p.strain i).τ * U i *
          ((V - strainThreshold (p.strain i)) ^ 2 +
            (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
              ((p.strain i).β * (p.strain i).τ) *
              (strainThreshold (p.strain i) - p.lam / p.γ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hβ : (p.strain i).β ≠ 0 := ne_of_gt (p.strain i).hβ
      have hτ : (p.strain i).τ ≠ 0 := ne_of_gt (p.strain i).hτ
      unfold dfeLyapWeight strainThreshold strainDisassembly
      field_simp
      ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    unfold npRhsV
    have hsum : 0 ≤ ∑ i : Fin N,
        (-(p.strain i).τ * 0 * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have h1 : 0 ≤ (p.strain i).β * (p.strain i).x ^ 2 * U i :=
        mul_nonneg (mul_nonneg (le_of_lt (p.strain i).hβ) (sq_nonneg (p.strain i).x)) (hU i)
      linarith
    linarith [p.hlam]
  · intro i P hP
    unfold npRhsU
    nlinarith [(p.strain i).hβ]
  · intro i V U hV hU
    unfold npRhsP npRhsU
    have hid : (p.strain i).τ * V * U - (p.strain i).μ * ((p.strain i).x * U) -
        (p.strain i).β * (p.strain i).x ^ 2 * U -
        (p.strain i).x * ((p.strain i).β * ((p.strain i).x * U) -
          (p.strain i).μ * U - 2 * (p.strain i).β * (p.strain i).x * U) =
        (p.strain i).τ * V * U := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (le_of_lt (p.strain i).hτ) hV) hU
  · intro V U P ε hV hP hεγ hεμ
    unfold npRhsV npRhsP
    have hsum_eq : p.lam - p.γ * V +
        ∑ i : Fin N, (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i) +
        ∑ i : Fin N, ((p.strain i).τ * V * U i - (p.strain i).μ * P i -
          (p.strain i).β * (p.strain i).x ^ 2 * U i) =
        p.lam - p.γ * V - ∑ i : Fin N, (p.strain i).μ * P i := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      have hc : ∑ i : Fin N,
          ((-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i) +
            ((p.strain i).τ * V * U i - (p.strain i).μ * P i -
              (p.strain i).β * (p.strain i).x ^ 2 * U i)) =
          -(∑ i : Fin N, (p.strain i).μ * P i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [hsum_eq]
    have hVle : ε * V ≤ p.γ * V := mul_le_mul_of_nonneg_right hεγ hV
    have hPle : ε * ∑ i : Fin N, P i ≤ ∑ i : Fin N, (p.strain i).μ * P i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hεμ i) (hP i)
    linarith
  · intro i
    have hβ : (p.strain i).β ≠ 0 := ne_of_gt (p.strain i).hβ
    have hτ : (p.strain i).τ ≠ 0 := ne_of_gt (p.strain i).hτ
    have hμ : (p.strain i).μ ≠ 0 := ne_of_gt (p.strain i).hμ
    have hden2 : 0 < (p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x := by
      nlinarith [(p.strain i).hμ, (p.strain i).hβ, (p.strain i).hx]
    have hden2ne : (p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x ≠ 0 := ne_of_gt hden2
    have hsum_pos : 0 < ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 :=
      sq_pos_of_pos (by nlinarith [(p.strain i).hμ, (p.strain i).hβ, (p.strain i).hx])
    have hV_eq : npRhsV p (strainThreshold (p.strain i))
        (fun j => if j = i then npEndemicU p i else 0) = 0 := by
      unfold npRhsV
      have hsingle : ∑ j : Fin N,
          (-(p.strain j).τ * strainThreshold (p.strain i) * (if j = i then npEndemicU p i else 0) +
            (p.strain j).β * (p.strain j).x ^ 2 * (if j = i then npEndemicU p i else 0)) =
          -(p.strain i).τ * strainThreshold (p.strain i) * npEndemicU p i +
            (p.strain i).β * (p.strain i).x ^ 2 * npEndemicU p i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsingle]
      unfold strainThreshold npEndemicU
      set D := (p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x
      have hD : D ≠ 0 := hden2ne
      have h1 : p.lam - p.γ * (((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 / ((p.strain i).β * (p.strain i).τ)) +
          (-(p.strain i).τ * (((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 / ((p.strain i).β * (p.strain i).τ)) *
              ((p.lam * (p.strain i).β * (p.strain i).τ - p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
                ((p.strain i).μ * (p.strain i).τ * D)) +
            (p.strain i).β * (p.strain i).x ^ 2 *
              ((p.lam * (p.strain i).β * (p.strain i).τ - p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
                ((p.strain i).μ * (p.strain i).τ * D))) =
          ((p.lam * (p.strain i).β * (p.strain i).τ - p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
            ((p.strain i).μ * (p.strain i).β * (p.strain i).τ * D)) *
            ((p.strain i).μ * D - ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 +
              (p.strain i).β ^ 2 * (p.strain i).x ^ 2) := by
        field_simp
        ring
      rw [h1]
      dsimp [D]
      ring
    have hU_eq : npRhsU (p.strain i) (npEndemicU p i) (npEndemicP p i) = 0 := by
      unfold npRhsU npEndemicU npEndemicP
      set D := (p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x
      have hD : D ≠ 0 := hden2ne
      have h1 : (p.strain i).β * ((p.lam * (p.strain i).β * (p.strain i).τ -
            p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
            ((p.strain i).μ * (p.strain i).β * (p.strain i).τ)) -
          (p.strain i).μ * ((p.lam * (p.strain i).β * (p.strain i).τ -
            p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
            ((p.strain i).μ * (p.strain i).τ * D)) -
          2 * (p.strain i).β * (p.strain i).x *
            ((p.lam * (p.strain i).β * (p.strain i).τ -
              p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
              ((p.strain i).μ * (p.strain i).τ * D)) =
          ((p.lam * (p.strain i).β * (p.strain i).τ -
            p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
            ((p.strain i).μ * (p.strain i).τ * D)) * (D - ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x)) := by
        field_simp
        ring
      rw [h1]
      dsimp [D]
      ring
    have hP_eq : npRhsP (p.strain i) (strainThreshold (p.strain i)) (npEndemicU p i) (npEndemicP p i) = 0 := by
      unfold npRhsP strainThreshold npEndemicU npEndemicP
      set D := (p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x
      have hD : D ≠ 0 := hden2ne
      have h1 : (p.strain i).τ * (((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 /
            ((p.strain i).β * (p.strain i).τ)) *
            ((p.lam * (p.strain i).β * (p.strain i).τ -
              p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
              ((p.strain i).μ * (p.strain i).τ * D)) -
          (p.strain i).μ * ((p.lam * (p.strain i).β * (p.strain i).τ -
            p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
            ((p.strain i).μ * (p.strain i).β * (p.strain i).τ)) -
          (p.strain i).β * (p.strain i).x ^ 2 *
            ((p.lam * (p.strain i).β * (p.strain i).τ -
              p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
              ((p.strain i).μ * (p.strain i).τ * D)) =
          ((p.lam * (p.strain i).β * (p.strain i).τ -
            p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
            ((p.strain i).μ * (p.strain i).β * (p.strain i).τ * D)) *
            (((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 -
              (p.strain i).μ * D - (p.strain i).β ^ 2 * (p.strain i).x ^ 2) := by
        field_simp
      rw [h1]
      dsimp [D]
      ring
    have hnum_iff : 0 < p.lam * (p.strain i).β * (p.strain i).τ -
        p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 ↔
        1 < basicReproNumber p i := by
      unfold basicReproNumber
      have hden_pos : 0 < p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2 :=
        mul_pos p.hγ hsum_pos
      rw [lt_div_iff₀ hden_pos]
      constructor <;> intro h <;> linarith
    have hU_pos_iff : 0 < npEndemicU p i ↔ 1 < basicReproNumber p i := by
      unfold npEndemicU
      have hd : 0 < (p.strain i).μ * (p.strain i).τ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) :=
        mul_pos (mul_pos (p.strain i).hμ (p.strain i).hτ) hden2
      rw [div_pos_iff_of_pos_right hd]
      exact hnum_iff
    have hP_pos_iff : 0 < npEndemicP p i ↔ 1 < basicReproNumber p i := by
      unfold npEndemicP
      have hd : 0 < (p.strain i).μ * (p.strain i).β * (p.strain i).τ :=
        mul_pos (mul_pos (p.strain i).hμ (p.strain i).hβ) (p.strain i).hτ
      rw [div_pos_iff_of_pos_right hd]
      exact hnum_iff
    refine ⟨hV_eq, hU_eq, hP_eq, hU_pos_iff, hP_pos_iff, ?_⟩
    intro hR
    have hUpos : 0 < npEndemicU p i := hU_pos_iff.mpr hR
    have hPU : npEndemicP p i =
        ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) / (p.strain i).β * npEndemicU p i := by
      unfold npEndemicP npEndemicU
      set D := (p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x
      have hD : D ≠ 0 := hden2ne
      field_simp
    rw [hPU]
    have hcoeff : (p.strain i).x <
        ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) / (p.strain i).β := by
      rw [lt_div_iff₀ (p.strain i).hβ]
      nlinarith [(p.strain i).hμ, (p.strain i).hβ, (p.strain i).hx]
    exact mul_lt_mul_of_pos_right hcoeff hUpos
  · intro V U P i j hUi hPi hUne hUj hPj hUjne
    have hV_of : ∀ k : Fin N, npRhsU (p.strain k) (U k) (P k) = 0 →
        npRhsP (p.strain k) V (U k) (P k) = 0 → U k ≠ 0 →
        V = strainThreshold (p.strain k) := by
      intro k hUk hPk hUkne
      unfold npRhsU at hUk
      unfold npRhsP at hPk
      have hβ : (p.strain k).β ≠ 0 := ne_of_gt (p.strain k).hβ
      have hτ : (p.strain k).τ ≠ 0 := ne_of_gt (p.strain k).hτ
      have hPk_eq : (p.strain k).β * P k =
          ((p.strain k).μ + 2 * (p.strain k).β * (p.strain k).x) * U k := by linarith
      have hsub : ((p.strain k).β * (p.strain k).τ * V -
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2) * U k = 0 := by
        calc
          ((p.strain k).β * (p.strain k).τ * V -
              ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2) * U k
              = (p.strain k).β * ((p.strain k).τ * V * U k - (p.strain k).μ * P k -
                  (p.strain k).β * (p.strain k).x ^ 2 * U k) +
                (p.strain k).μ * ((p.strain k).β * P k -
                  ((p.strain k).μ + 2 * (p.strain k).β * (p.strain k).x) * U k) := by ring
          _ = 0 := by rw [hPk, hPk_eq]; ring
      have hfac : (p.strain k).β * (p.strain k).τ * V -
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2 = 0 :=
        (mul_eq_zero.mp hsub).resolve_right hUkne
      unfold strainThreshold
      field_simp
      linarith
    have hVi := hV_of i hUi hPi hUne
    have hVj := hV_of j hUj hPj hUjne
    have hVi_eq : V = (p.lam / p.γ) / basicReproNumber p i := by
      rw [hVi, basicReproNumber_eq_ratio]
      have h1 : p.lam / p.γ ≠ 0 := ne_of_gt (div_pos p.hlam p.hγ)
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h1]
    have hRij : basicReproNumber p i = basicReproNumber p j := by
      rw [basicReproNumber_eq_ratio, basicReproNumber_eq_ratio, ← hVi, hVj]
    exact ⟨hVi_eq, hRij⟩
  · intro hRle
    have hA_ge : ∀ i : Fin N, p.lam / p.γ ≤ strainThreshold (p.strain i) := by
      intro i
      have hle := hRle i
      rw [basicReproNumber_eq_ratio, div_le_one (strainThreshold_pos (p.strain i))] at hle
      exact hle
    have hb_pos : ∀ i : Fin N, 0 < dfeLyapWeight p i := by
      intro i
      unfold dfeLyapWeight
      linarith [hA_ge i, strainThreshold_gt_disassembly (p.strain i)]
    refine ⟨hb_pos, ?_⟩
    intro V U P hU hP
    have hL_nonneg : 0 ≤ dfeLyap p V U P := by
      unfold dfeLyap
      have h1 : 0 ≤ (1 / 2 : ℝ) * (V - p.lam / p.γ) ^ 2 := by positivity
      have h2 : 0 ≤ ∑ i : Fin N, dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β * U i + P i) := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hterm : 0 ≤ (p.strain i).μ / (p.strain i).β * U i + P i := by
          have := div_pos (p.strain i).hμ (p.strain i).hβ
          nlinarith [hU i, hP i]
        exact mul_nonneg (le_of_lt (hb_pos i)) hterm
      linarith
    have hL_zero : dfeLyap p V U P = 0 ↔ V = p.lam / p.γ ∧ ∀ i, U i = 0 ∧ P i = 0 := by
      constructor
      · intro h0
        unfold dfeLyap at h0
        have h1 : 0 ≤ (1 / 2 : ℝ) * (V - p.lam / p.γ) ^ 2 := by positivity
        have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            0 ≤ dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β * U i + P i) := by
          intro i _
          have := div_pos (p.strain i).hμ (p.strain i).hβ
          exact mul_nonneg (le_of_lt (hb_pos i)) (by nlinarith [hU i, hP i])
        have h2 : 0 ≤ ∑ i : Fin N, dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β * U i + P i) :=
          Finset.sum_nonneg hterm_nn
        have hVsq0 : (V - p.lam / p.γ) ^ 2 = 0 := by linarith
        have hVeq : V = p.lam / p.γ := sub_eq_zero.mp (sq_eq_zero_iff.mp hVsq0)
        have hsum0 : ∑ i : Fin N, dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β * U i + P i) = 0 := by
          linarith
        have heach := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
        refine ⟨hVeq, fun i => ?_⟩
        have hi0 := heach i (Finset.mem_univ i)
        have hlin0 : (p.strain i).μ / (p.strain i).β * U i + P i = 0 :=
          (mul_eq_zero.mp hi0).resolve_left (ne_of_gt (hb_pos i))
        have hcoef : 0 < (p.strain i).μ / (p.strain i).β := div_pos (p.strain i).hμ (p.strain i).hβ
        exact ⟨by nlinarith [hU i, hP i], by nlinarith [hU i, hP i]⟩
      · rintro ⟨rfl, hUP⟩
        unfold dfeLyap
        have hsum0 : ∑ i : Fin N, dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β * U i + P i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [(hUP i).1, (hUP i).2]
          ring
        rw [hsum0]
        ring
    have hdid := hderiv_gen V U P
    have hderiv_le : dfeLyapDeriv p V U P ≤ 0 := by
      rw [hdid]
      have h1 : 0 ≤ p.γ * (V - p.lam / p.γ) ^ 2 := mul_nonneg (le_of_lt p.hγ) (sq_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin N, (p.strain i).τ * U i *
          ((V - strainThreshold (p.strain i)) ^ 2 +
            (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
              ((p.strain i).β * (p.strain i).τ) *
              (strainThreshold (p.strain i) - p.lam / p.γ)) := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hfac1 : 0 ≤ (p.strain i).τ * U i := mul_nonneg (le_of_lt (p.strain i).hτ) (hU i)
        have hden : 0 < (p.strain i).β * (p.strain i).τ :=
          mul_pos (p.strain i).hβ (p.strain i).hτ
        have hnum : 0 < (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) :=
          mul_pos (p.strain i).hμ (by nlinarith [(p.strain i).hμ, (p.strain i).hβ, (p.strain i).hx])
        have hfac2 : 0 ≤ (V - strainThreshold (p.strain i)) ^ 2 +
            (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
              ((p.strain i).β * (p.strain i).τ) *
              (strainThreshold (p.strain i) - p.lam / p.γ) := by
          have hsq : 0 ≤ (V - strainThreshold (p.strain i)) ^ 2 := sq_nonneg _
          have hdiff : 0 ≤ strainThreshold (p.strain i) - p.lam / p.γ := sub_nonneg.mpr (hA_ge i)
          have hfrac : 0 ≤ (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
              ((p.strain i).β * (p.strain i).τ) := le_of_lt (div_pos hnum hden)
          nlinarith
        exact mul_nonneg hfac1 hfac2
      linarith
    exact ⟨hL_nonneg, hL_zero, hdid, hderiv_le⟩
  · intro V U P
    refine ⟨?_, ?_, ?_⟩
    · rw [hderiv_gen V U P]
      unfold dfeLyapDeriv_verbatimEqu25
      ring
    · unfold dfeLyapDeriv dfeLyapDeriv_verbatimEqu24Line1 npRhsV npRhsU npRhsP
      have hcancel : ∀ i : Fin N,
          dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β *
              ((p.strain i).β * P i - (p.strain i).μ * U i - 2 * (p.strain i).β * (p.strain i).x * U i) +
              ((p.strain i).τ * V * U i - (p.strain i).μ * P i - (p.strain i).β * (p.strain i).x ^ 2 * U i)) =
          -(dfeLyapWeight p i * U i *
              ((p.strain i).μ ^ 2 / (p.strain i).β + 2 * (p.strain i).μ * (p.strain i).x -
                (p.strain i).τ * V + (p.strain i).β * (p.strain i).x ^ 2)) := by
        intro i
        have hβ : (p.strain i).β ≠ 0 := ne_of_gt (p.strain i).hβ
        field_simp
        ring
      have hsum_eq : ∑ i : Fin N, dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β *
            ((p.strain i).β * P i - (p.strain i).μ * U i - 2 * (p.strain i).β * (p.strain i).x * U i) +
            ((p.strain i).τ * V * U i - (p.strain i).μ * P i - (p.strain i).β * (p.strain i).x ^ 2 * U i)) =
          -(∑ i : Fin N, dfeLyapWeight p i * U i *
            ((p.strain i).μ ^ 2 / (p.strain i).β + 2 * (p.strain i).μ * (p.strain i).x -
              (p.strain i).τ * V + (p.strain i).β * (p.strain i).x ^ 2)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hcancel i
      rw [hsum_eq]
      have hsum2 : (∑ i : Fin N, (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i)) +
          (∑ i : Fin N, ((p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i)) =
          2 * ∑ i : Fin N, (p.strain i).β * (p.strain i).x ^ 2 * U i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      linear_combination (V - p.lam / p.γ) * hsum2
    · rw [hderiv_gen (p.lam / p.γ) (fun _ => 0) P]
      simp

/-! ### Suite 2: Endemic Global Lyapunov Singularity-Free Repair & Erratum 3 -/

private lemma endemicLyapDeriv_eq {N : ℕ} (p : MultiStrainNPParams N) (k : Fin N)
    (hRk : 1 < basicReproNumber p k)
    (V : ℝ) (U W : Fin N → ℝ) (hV : 0 < V) (hUk : 0 < U k) (hWk : 0 < W k) :
    endemicLyapDeriv p k V U W =
      -(p.γ + (p.γ + (p.strain k).τ * U k) *
          ((p.strain k).β * (p.strain k).x ^ 2 /
            ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2))) *
          (V - strainThreshold (p.strain k)) ^ 2 / V +
        (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
          (3 - strainThreshold (p.strain k) / V -
            W k / npEndemicW p k * (npEndemicU p k / U k) -
            V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) -
        domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
          (p.strain j).τ * (U j / V) *
            ((strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
                (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
                (strainThreshold (p.strain j)) ^ 2 * V ^ 2 +
              strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
                (1 - V / strainThreshold (p.strain j)) ^ 2) := by
  have hVstar_pos : 0 < strainThreshold (p.strain k) := strainThreshold_pos (p.strain k)
  have hU1_pos : 0 < npEndemicU p k :=
    ((solution_classical_np_competitive_exclusion p).2.2.2.2.1 k).2.2.2.1.mpr hRk
  have hW1_pos : 0 < npEndemicW p k := by
    unfold npEndemicW
    have h1 : 0 < ((p.strain k).μ + (p.strain k).β * (p.strain k).x) / (p.strain k).β :=
      div_pos (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx]) (p.strain k).hβ
    exact mul_pos h1 hU1_pos
  have hVne : V ≠ 0 := ne_of_gt hV
  have hUkne : U k ≠ 0 := ne_of_gt hUk
  have hWkne : W k ≠ 0 := ne_of_gt hWk
  have hVstar_ne : strainThreshold (p.strain k) ≠ 0 := ne_of_gt hVstar_pos
  have hU1ne : npEndemicU p k ≠ 0 := ne_of_gt hU1_pos
  have hW1ne : npEndemicW p k ≠ 0 := ne_of_gt hW1_pos
  have hlam_eq : p.lam = p.γ * strainThreshold (p.strain k) +
      ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2) *
        npEndemicU p k := by
    have hV0 := ((solution_classical_np_competitive_exclusion p).2.2.2.2.1 k).1
    unfold npRhsV at hV0
    have hs : ∑ j : Fin N,
        (-(p.strain j).τ * strainThreshold (p.strain k) * (if j = k then npEndemicU p k else 0) +
          (p.strain j).β * (p.strain j).x ^ 2 * (if j = k then npEndemicU p k else 0)) =
        -((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2) *
          npEndemicU p k := by
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro b _ hbk; simp [hbk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    linarith
  have htauV_sub_pos : 0 < (p.strain k).τ * strainThreshold (p.strain k) -
      (p.strain k).β * (p.strain k).x ^ 2 := by
    rw [tau_mul_threshold_sub]
    exact div_pos (mul_pos (p.strain k).hμ
      (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])) (p.strain k).hβ
  have htauV_sub_ne : (p.strain k).τ * strainThreshold (p.strain k) -
      (p.strain k).β * (p.strain k).x ^ 2 ≠ 0 := ne_of_gt htauV_sub_pos
  have hβ1 : (p.strain k).β ≠ 0 := ne_of_gt (p.strain k).hβ
  have hτ1 : (p.strain k).τ ≠ 0 := ne_of_gt (p.strain k).hτ
  have hsum1 : (p.strain k).μ + (p.strain k).β * (p.strain k).x ≠ 0 :=
    ne_of_gt (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])
  have hVstar_rel : (p.strain k).β * (p.strain k).τ * strainThreshold (p.strain k) =
      ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2 := by
    unfold strainThreshold
    field_simp
  unfold endemicLyapDeriv npRhsV npRhsUW npRhsW
  dsimp only []
  have hsplitV : ∑ i : Fin N,
      (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i) =
      (-(p.strain k).τ * V * U k + (p.strain k).β * (p.strain k).x ^ 2 * U k) +
      ∑ j ∈ Finset.univ.erase k,
        (-(p.strain j).τ * V * U j + (p.strain j).β * (p.strain j).x ^ 2 * U j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsplitV]
  have hcomp_sum :
      domWeight (p.strain k) * ((V - strainThreshold (p.strain k)) / V) *
          (∑ j ∈ Finset.univ.erase k,
            (-(p.strain j).τ * V * U j + (p.strain j).β * (p.strain j).x ^ 2 * U j)) +
        domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
          smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) *
            (((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β *
                ((p.strain j).β * W j - ((p.strain j).μ + (p.strain j).β * (p.strain j).x) * U j) +
              ((p.strain j).τ * V * U j - ((p.strain j).μ + (p.strain j).β * (p.strain j).x) * W j)) =
      -(domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
          (p.strain j).τ * (U j / V) *
            ((strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
                (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
                (strainThreshold (p.strain j)) ^ 2 * V ^ 2 +
              strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
                (1 - V / strainThreshold (p.strain j)) ^ 2)) := by
    rw [mul_assoc, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hβj : (p.strain j).β ≠ 0 := ne_of_gt (p.strain j).hβ
    have hτj : (p.strain j).τ ≠ 0 := ne_of_gt (p.strain j).hτ
    have hAj : strainThreshold (p.strain j) ≠ 0 := ne_of_gt (strainThreshold_pos (p.strain j))
    have hWcancel :
        ((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β *
            ((p.strain j).β * W j - ((p.strain j).μ + (p.strain j).β * (p.strain j).x) * U j) +
          ((p.strain j).τ * V * U j - ((p.strain j).μ + (p.strain j).β * (p.strain j).x) * W j) =
        (p.strain j).τ * U j * (V - strainThreshold (p.strain j)) := by
      unfold strainThreshold
      field_simp
      ring
    rw [hWcancel]
    have hBdef : (p.strain j).β * (p.strain j).x ^ 2 =
        (p.strain j).τ * strainDisassembly (p.strain j) := by
      unfold strainDisassembly
      field_simp
    rw [hBdef]
    unfold smoothStrainWeight
    dsimp only []
    field_simp
    ring
  have hstrain1_clean :
      domWeight (p.strain k) * ((V - strainThreshold (p.strain k)) / V) *
          (p.lam - p.γ * V + (-(p.strain k).τ * V * U k + (p.strain k).β * (p.strain k).x ^ 2 * U k)) +
        ((p.strain k).μ + (p.strain k).β * (p.strain k).x) / (p.strain k).β *
          ((U k - npEndemicU p k) / U k) *
          ((p.strain k).β * W k - ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * U k) +
        (W k - npEndemicW p k) / W k *
          ((p.strain k).τ * V * U k - ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * W k) =
      -(p.γ + (p.γ + (p.strain k).τ * U k) *
          ((p.strain k).β * (p.strain k).x ^ 2 /
            ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2))) *
          (V - strainThreshold (p.strain k)) ^ 2 / V +
        (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
          (3 - strainThreshold (p.strain k) / V -
            W k / npEndemicW p k * (npEndemicU p k / U k) -
            V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) := by
    have hsub1 : ((p.strain k).μ + (p.strain k).β * (p.strain k).x) / (p.strain k).β *
          ((U k - npEndemicU p k) / U k) *
          ((p.strain k).β * W k - ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * U k) =
        ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * W k -
          (p.strain k).τ * strainThreshold (p.strain k) * U k -
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * npEndemicU p k * W k / U k +
          (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k := by
      have hsq : ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2 =
          (p.strain k).β * (p.strain k).τ * strainThreshold (p.strain k) := hVstar_rel.symm
      field_simp
      linear_combination (U k - npEndemicU p k) * U k * (-hsq)
    have hsub2 : (W k - npEndemicW p k) / W k *
          ((p.strain k).τ * V * U k - ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * W k) =
        (p.strain k).τ * V * U k - ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * W k -
          (p.strain k).τ * V * U k * npEndemicW p k / W k +
          (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k := by
      have hsq : ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2 =
          (p.strain k).β * (p.strain k).τ * strainThreshold (p.strain k) := hVstar_rel.symm
      unfold npEndemicW
      field_simp
      linear_combination npEndemicU p k * W k * hsq
    have hW_ratio1 : (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
          (W k / npEndemicW p k * (npEndemicU p k / U k)) =
        ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * npEndemicU p k * W k / U k := by
      unfold npEndemicW
      field_simp
      linear_combination hVstar_rel
    have hW_ratio2 : (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
          (V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) =
        (p.strain k).τ * V * U k * npEndemicW p k / W k := by
      field_simp
    have hRhs_expand : (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
          (3 - strainThreshold (p.strain k) / V -
            W k / npEndemicW p k * (npEndemicU p k / U k) -
            V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) =
        3 * (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k -
          (p.strain k).τ * strainThreshold (p.strain k) ^ 2 * npEndemicU p k / V -
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) * npEndemicU p k * W k / U k -
          (p.strain k).τ * V * U k * npEndemicW p k / W k := by
      linear_combination -hW_ratio1 - hW_ratio2
    rw [hsub1, hsub2, hlam_eq, hRhs_expand]
    unfold domWeight
    field_simp
    ring
  have hdist : domWeight (p.strain k) * ((V - strainThreshold (p.strain k)) / V) *
      (p.lam - p.γ * V + ((-(p.strain k).τ * V * U k + (p.strain k).β * (p.strain k).x ^ 2 * U k) +
        ∑ j ∈ Finset.univ.erase k,
          (-(p.strain j).τ * V * U j + (p.strain j).β * (p.strain j).x ^ 2 * U j))) =
      domWeight (p.strain k) * ((V - strainThreshold (p.strain k)) / V) *
        (p.lam - p.γ * V + (-(p.strain k).τ * V * U k + (p.strain k).β * (p.strain k).x ^ 2 * U k)) +
      domWeight (p.strain k) * ((V - strainThreshold (p.strain k)) / V) *
        ∑ j ∈ Finset.univ.erase k,
          (-(p.strain j).τ * V * U j + (p.strain j).β * (p.strain j).x ^ 2 * U j) := by ring
  rw [hdist]
  linarith

/-- **Suite 2 (`Theorem 1` Endemic Global Stability, Appendix A.2 `Equ26`-`Equ33` & Erratum 3)**:
    Proves the exact `(V, U_i, W_i)` coordinate equivalence (`Equ26`), Volterra positivity
    (`Equ28`), AM-GM bound (`Equ31`), our **globally smooth, singularity-free sum-of-squares
    Lyapunov repair** (`alpha_j^* in (0, 1)`, `dL_end/dt <= 0` for all `N` with `R_0^k > 1`
    and `R_0^k > R_0^j`), and all four sub-parts of **Verbatim Erratum 3** (`Par70` missing
    factor `2`, `Equ27` typo `beta_j x_j` giving `eta_j = 5/722 < 1`, genuine division-by-zero
    singularity `A_2 - B_2 - V^* = 0` at valid distinct-`R_0` parameters with smooth weight `5/8`,
    `Equ32` extra factor `V`, and `dL_end/dt = 0` on the entire ray `(V^*, c U_k^*, c W_k^*, 0)`). -/
theorem solution_classical_np_endemic_lyapunov_repair {N : ℕ} (p : MultiStrainNPParams N) (k : Fin N)
    (hRk : 1 < basicReproNumber p k)
    (hRmax : ∀ j : Fin N, j ≠ k → basicReproNumber p j < basicReproNumber p k) :
    -- (a) Exact (V, U, W) transformation & Erratum 3a (Par70 missing factor 2 in U_1^*)
    (∀ (i : Fin N) (V U W : ℝ),
      npRhsU (p.strain i) U (W + (p.strain i).x * U) = npRhsUW (p.strain i) U W ∧
      npRhsP (p.strain i) V U (W + (p.strain i).x * U) -
        (p.strain i).x * npRhsU (p.strain i) U (W + (p.strain i).x * U) =
        npRhsW (p.strain i) V U W) ∧
    (npRhsUW (p.strain k) (npEndemicU p k) (npEndemicW p k) = 0 ∧
      npRhsW (p.strain k) (strainThreshold (p.strain k)) (npEndemicU p k) (npEndemicW p k) = 0 ∧
      npEndemicU_verbatimPar70 p k ≠ npEndemicU p k ∧
      npRhsV p (strainThreshold (p.strain k))
        (fun j => if j = k then npEndemicU_verbatimPar70 p k else 0) ≠ 0) ∧
    -- (b) Volterra positivity (Equ28) & AM-GM inequality (Equ31)
    (∀ ξ ξs : ℝ, 0 < ξ → 0 < ξs →
      0 ≤ volterraPhi ξ ξs ∧ (volterraPhi ξ ξs = 0 ↔ ξ = ξs)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      3 - x - y - (x * y)⁻¹ ≤ 0 ∧ (3 - x - y - (x * y)⁻¹ = 0 ↔ x = 1 ∧ y = 1)) ∧
    -- (c) Singularity-free global Lyapunov function & exact sum-of-squares derivative (Repaired A.2)
    (∀ j : Fin N, j ≠ k →
      0 < smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) ∧
      smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) < 1) ∧
    (∀ (V : ℝ) (U W : Fin N → ℝ),
      0 < V → 0 < U k → 0 < W k → (∀ j, j ≠ k → 0 ≤ U j ∧ 0 ≤ W j) →
      0 ≤ endemicLyap p k V U W ∧
      (endemicLyap p k V U W = 0 ↔
        V = strainThreshold (p.strain k) ∧ U k = npEndemicU p k ∧ W k = npEndemicW p k ∧
        ∀ j, j ≠ k → U j = 0 ∧ W j = 0) ∧
      endemicLyapDeriv p k V U W =
        -(p.γ + (p.γ + (p.strain k).τ * U k) *
            ((p.strain k).β * (p.strain k).x ^ 2 /
              ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2))) *
            (V - strainThreshold (p.strain k)) ^ 2 / V +
          (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
            (3 - strainThreshold (p.strain k) / V -
              W k / npEndemicW p k * (npEndemicU p k / U k) -
              V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) -
          domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
            (p.strain j).τ * (U j / V) *
              ((strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
                  (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
                  (strainThreshold (p.strain j)) ^ 2 * V ^ 2 +
                strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
                  (1 - V / strainThreshold (p.strain j)) ^ 2) ∧
      endemicLyapDeriv p k V U W ≤ 0) ∧
    -- (d) Verbatim Errata 3b, 3c, 3d witnesses & LaSalle ray vanishing
    (etaVerbatimEqu27 (strainThreshold (appendixA2TypoWitness.strain 0))
        (appendixA2TypoWitness.strain 1) = 5 / 722 ∧
      1 - 1 / etaVerbatimEqu27 (strainThreshold (appendixA2TypoWitness.strain 0))
        (appendixA2TypoWitness.strain 1) < 0 ∧
      etaRepairedDenom (strainThreshold (appendixA2SingularityWitness.strain 0))
        (appendixA2SingularityWitness.strain 1) = 0 ∧
      smoothStrainWeight (strainThreshold (appendixA2SingularityWitness.strain 0))
        (appendixA2SingularityWitness.strain 1) = 5 / 8 ∧
      (∀ sj : StrainNPParams, equ32VerbatimPoly (strainThreshold (p.strain k)) sj 0 = 0) ∧
      (∀ c : ℝ, 0 < c →
        endemicLyapDeriv p k (strainThreshold (p.strain k))
          (fun j => if j = k then c * npEndemicU p k else 0)
          (fun j => if j = k then c * npEndemicW p k else 0) = 0)) := by
  have hVstar_pos : 0 < strainThreshold (p.strain k) := strainThreshold_pos (p.strain k)
  have hU1_pos : 0 < npEndemicU p k :=
    ((solution_classical_np_competitive_exclusion p).2.2.2.2.1 k).2.2.2.1.mpr hRk
  have hW1_pos : 0 < npEndemicW p k := by
    unfold npEndemicW
    have h1 : 0 < ((p.strain k).μ + (p.strain k).β * (p.strain k).x) / (p.strain k).β :=
      div_pos (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx]) (p.strain k).hβ
    exact mul_pos h1 hU1_pos
  have hAj_gt : ∀ j : Fin N, j ≠ k → strainThreshold (p.strain k) < strainThreshold (p.strain j) := by
    intro j hjk
    have hlt := hRmax j hjk
    rw [basicReproNumber_eq_ratio, basicReproNumber_eq_ratio] at hlt
    have hlg : 0 < p.lam / p.γ := div_pos p.hlam p.hγ
    have hAj : 0 < strainThreshold (p.strain j) := strainThreshold_pos (p.strain j)
    rw [div_lt_div_iff₀ hAj hVstar_pos] at hlt
    nlinarith
  have halpha_bounds : ∀ j : Fin N, j ≠ k →
      0 < smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) ∧
      smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) < 1 := by
    intro j hjk
    have hA : 0 < strainThreshold (p.strain j) := strainThreshold_pos (p.strain j)
    have hB : 0 < strainDisassembly (p.strain j) := strainDisassembly_pos (p.strain j)
    have hAB : strainDisassembly (p.strain j) < strainThreshold (p.strain j) :=
      strainThreshold_gt_disassembly (p.strain j)
    have hAV : strainThreshold (p.strain k) < strainThreshold (p.strain j) := hAj_gt j hjk
    unfold smoothStrainWeight
    dsimp only []
    constructor
    · exact div_pos (by nlinarith) (sq_pos_of_pos hA)
    · rw [div_lt_one (sq_pos_of_pos hA)]
      have hdiff : strainThreshold (p.strain j) ^ 2 -
          (strainThreshold (p.strain k) * (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) +
            strainDisassembly (p.strain j) * (strainThreshold (p.strain j) - strainThreshold (p.strain k))) =
          (strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
            (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) +
          strainDisassembly (p.strain j) * strainThreshold (p.strain k) := by ring
      nlinarith
  have hderiv_id : ∀ (V : ℝ) (U W : Fin N → ℝ),
      0 < V → 0 < U k → 0 < W k →
      endemicLyapDeriv p k V U W =
        -(p.γ + (p.γ + (p.strain k).τ * U k) *
            ((p.strain k).β * (p.strain k).x ^ 2 /
              ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2))) *
            (V - strainThreshold (p.strain k)) ^ 2 / V +
          (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
            (3 - strainThreshold (p.strain k) / V -
              W k / npEndemicW p k * (npEndemicU p k / U k) -
              V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) -
          domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
            (p.strain j).τ * (U j / V) *
              ((strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
                  (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
                  (strainThreshold (p.strain j)) ^ 2 * V ^ 2 +
                strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
                  (1 - V / strainThreshold (p.strain j)) ^ 2) :=
    endemicLyapDeriv_eq p k hRk
  refine ⟨?_, ?_, ?_, ?_, halpha_bounds, ?_, ?_⟩
  · intro i V U W
    unfold npRhsU npRhsP npRhsUW npRhsW
    constructor <;> ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold npRhsUW npEndemicW
      have hβ : (p.strain k).β ≠ 0 := ne_of_gt (p.strain k).hβ
      field_simp
      ring
    · unfold npRhsW strainThreshold npEndemicW
      have hβ : (p.strain k).β ≠ 0 := ne_of_gt (p.strain k).hβ
      have hτ : (p.strain k).τ ≠ 0 := ne_of_gt (p.strain k).hτ
      field_simp
      ring
    · unfold npEndemicU_verbatimPar70 npEndemicU
      intro heq
      have hd1 : 0 < (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) :=
        mul_pos (mul_pos (p.strain k).hμ (p.strain k).hτ)
          (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])
      have hd2 : 0 < (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + 2 * (p.strain k).β * (p.strain k).x) :=
        mul_pos (mul_pos (p.strain k).hμ (p.strain k).hτ)
          (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])
      have hnum_pos : 0 < p.lam * (p.strain k).β * (p.strain k).τ -
          p.γ * ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2 :=
        (div_pos_iff_of_pos_right hd2).mp hU1_pos
      rw [div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)] at heq
      have hden_eq : (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + 2 * (p.strain k).β * (p.strain k).x) =
          (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) :=
        mul_left_cancel₀ (ne_of_gt hnum_pos) heq
      have hbx_pos : 0 < (p.strain k).μ * (p.strain k).τ * ((p.strain k).β * (p.strain k).x) :=
        mul_pos (mul_pos (p.strain k).hμ (p.strain k).hτ) (mul_pos (p.strain k).hβ (p.strain k).hx)
      linarith
    · intro hV0
      have hVtrue := ((solution_classical_np_competitive_exclusion p).2.2.2.2.1 k).1
      unfold npRhsV at hV0 hVtrue
      have hs : ∀ val : ℝ,
          ∑ j : Fin N, (-(p.strain j).τ * strainThreshold (p.strain k) * (if j = k then val else 0) +
            (p.strain j).β * (p.strain j).x ^ 2 * (if j = k then val else 0)) =
          -((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2) * val := by
        intro val
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro b _ hbk; simp [hbk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hs] at hV0 hVtrue
      have hsub_pos : 0 < (p.strain k).τ * strainThreshold (p.strain k) -
          (p.strain k).β * (p.strain k).x ^ 2 := by
        rw [tau_mul_threshold_sub]
        exact div_pos (mul_pos (p.strain k).hμ
          (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])) (p.strain k).hβ
      have heqU : npEndemicU_verbatimPar70 p k = npEndemicU p k := by nlinarith
      unfold npEndemicU_verbatimPar70 npEndemicU at heqU
      have hd1 : 0 < (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) :=
        mul_pos (mul_pos (p.strain k).hμ (p.strain k).hτ)
          (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])
      have hd2 : 0 < (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + 2 * (p.strain k).β * (p.strain k).x) :=
        mul_pos (mul_pos (p.strain k).hμ (p.strain k).hτ)
          (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])
      have hnum_pos : 0 < p.lam * (p.strain k).β * (p.strain k).τ -
          p.γ * ((p.strain k).μ + (p.strain k).β * (p.strain k).x) ^ 2 :=
        (div_pos_iff_of_pos_right hd2).mp hU1_pos
      rw [div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)] at heqU
      have hden_eq : (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + 2 * (p.strain k).β * (p.strain k).x) =
          (p.strain k).μ * (p.strain k).τ *
          ((p.strain k).μ + (p.strain k).β * (p.strain k).x) :=
        mul_left_cancel₀ (ne_of_gt hnum_pos) heqU
      have hbx_pos : 0 < (p.strain k).μ * (p.strain k).τ * ((p.strain k).β * (p.strain k).x) :=
        mul_pos (mul_pos (p.strain k).hμ (p.strain k).hτ) (mul_pos (p.strain k).hβ (p.strain k).hx)
      linarith
  · intro ξ ξs hξ hξs
    exact ⟨volterraPhi_nonneg hξ hξs, volterraPhi_eq_zero_iff hξ hξs⟩
  · intro x y hx hy
    exact ⟨amgm3_le_zero hx hy, amgm3_eq_zero_iff hx hy⟩
  · intro V U W hV hUk hWk hrest
    have hc1 : 0 < domWeight (p.strain k) := domWeight_pos (p.strain k)
    have hcoeff_U1 : 0 < ((p.strain k).μ + (p.strain k).β * (p.strain k).x) / (p.strain k).β :=
      div_pos (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx]) (p.strain k).hβ
    have hterm_nn : ∀ j ∈ Finset.univ.erase k,
        0 ≤ smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) *
          (((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β * U j + W j) := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hα := (halpha_bounds j hjk).1
      have hc : 0 < ((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β :=
        div_pos (by nlinarith [(p.strain j).hμ, (p.strain j).hβ, (p.strain j).hx]) (p.strain j).hβ
      exact mul_nonneg (le_of_lt hα) (by nlinarith [(hrest j hjk).1, (hrest j hjk).2])
    have hL_nn : 0 ≤ endemicLyap p k V U W := by
      unfold endemicLyap
      dsimp only []
      have t1 := mul_nonneg (le_of_lt hc1) (volterraPhi_nonneg hV hVstar_pos)
      have t2 := mul_nonneg (le_of_lt hcoeff_U1) (volterraPhi_nonneg hUk hU1_pos)
      have t3 := volterraPhi_nonneg hWk hW1_pos
      have t4 := mul_nonneg (le_of_lt hc1) (Finset.sum_nonneg hterm_nn)
      linarith
    have hL_zero : endemicLyap p k V U W = 0 ↔
        V = strainThreshold (p.strain k) ∧ U k = npEndemicU p k ∧ W k = npEndemicW p k ∧
        ∀ j, j ≠ k → U j = 0 ∧ W j = 0 := by
      constructor
      · intro h0
        unfold endemicLyap at h0
        dsimp only [] at h0
        have t1 := mul_nonneg (le_of_lt hc1) (volterraPhi_nonneg hV hVstar_pos)
        have t2 := mul_nonneg (le_of_lt hcoeff_U1) (volterraPhi_nonneg hUk hU1_pos)
        have t3 := volterraPhi_nonneg hWk hW1_pos
        have t4 := mul_nonneg (le_of_lt hc1) (Finset.sum_nonneg hterm_nn)
        have ht1 : domWeight (p.strain k) * volterraPhi V (strainThreshold (p.strain k)) = 0 := by linarith
        have ht2 : ((p.strain k).μ + (p.strain k).β * (p.strain k).x) / (p.strain k).β *
            volterraPhi (U k) (npEndemicU p k) = 0 := by linarith
        have ht3 : volterraPhi (W k) (npEndemicW p k) = 0 := by linarith
        have ht4 : domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
            smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) *
              (((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β * U j + W j) = 0 := by
          linarith
        have hVeq := (volterraPhi_eq_zero_iff hV hVstar_pos).mp
          ((mul_eq_zero.mp ht1).resolve_left (ne_of_gt hc1))
        have hUeq := (volterraPhi_eq_zero_iff hUk hU1_pos).mp
          ((mul_eq_zero.mp ht2).resolve_left (ne_of_gt hcoeff_U1))
        have hWeq := (volterraPhi_eq_zero_iff hWk hW1_pos).mp ht3
        have hsum0 := (mul_eq_zero.mp ht4).resolve_left (ne_of_gt hc1)
        have heach := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
        refine ⟨hVeq, hUeq, hWeq, fun j hjk => ?_⟩
        have hj0 := heach j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        have hlin0 := (mul_eq_zero.mp hj0).resolve_left (ne_of_gt (halpha_bounds j hjk).1)
        have hc : 0 < ((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β :=
          div_pos (by nlinarith [(p.strain j).hμ, (p.strain j).hβ, (p.strain j).hx]) (p.strain j).hβ
        exact ⟨by nlinarith [(hrest j hjk).1, (hrest j hjk).2],
               by nlinarith [(hrest j hjk).1, (hrest j hjk).2]⟩
      · rintro ⟨hVeq, hUk_eq, hWk_eq, hrest0⟩
        unfold endemicLyap
        dsimp only []
        rw [hVeq, hUk_eq, hWk_eq,
          (volterraPhi_eq_zero_iff hVstar_pos hVstar_pos).mpr rfl,
          (volterraPhi_eq_zero_iff hU1_pos hU1_pos).mpr rfl,
          (volterraPhi_eq_zero_iff hW1_pos hW1_pos).mpr rfl]
        have hs0 : ∑ j ∈ Finset.univ.erase k,
            smoothStrainWeight (strainThreshold (p.strain k)) (p.strain j) *
              (((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β * U j + W j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk := (Finset.mem_erase.mp hj).1
          rw [(hrest0 j hjk).1, (hrest0 j hjk).2]
          ring
        rw [hs0]
        ring
    have hdid := hderiv_id V U W hV hUk hWk
    have hle : endemicLyapDeriv p k V U W ≤ 0 := by
      rw [hdid]
      have htauV_pos : 0 < (p.strain k).τ * strainThreshold (p.strain k) -
          (p.strain k).β * (p.strain k).x ^ 2 := by
        rw [tau_mul_threshold_sub]
        exact div_pos (mul_pos (p.strain k).hμ
          (by nlinarith [(p.strain k).hμ, (p.strain k).hβ, (p.strain k).hx])) (p.strain k).hβ
      have ht1 : 0 ≤ (p.γ + (p.γ + (p.strain k).τ * U k) *
          ((p.strain k).β * (p.strain k).x ^ 2 /
            ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2))) *
          (V - strainThreshold (p.strain k)) ^ 2 / V := by
        have hfac : 0 ≤ p.γ + (p.γ + (p.strain k).τ * U k) *
            ((p.strain k).β * (p.strain k).x ^ 2 /
              ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2)) := by
          have h1 : 0 < p.γ + (p.strain k).τ * U k := by nlinarith [p.hγ, (p.strain k).hτ]
          have h2 : 0 < (p.strain k).β * (p.strain k).x ^ 2 /
              ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2) :=
            div_pos (mul_pos (p.strain k).hβ (sq_pos_of_pos (p.strain k).hx)) htauV_pos
          linarith [p.hγ, mul_pos h1 h2]
        exact div_nonneg (mul_nonneg hfac (sq_nonneg _)) (le_of_lt hV)
      have ht2 : (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k *
          (3 - strainThreshold (p.strain k) / V - W k / npEndemicW p k * (npEndemicU p k / U k) -
            V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k)) ≤ 0 := by
        set x := strainThreshold (p.strain k) / V
        set y := W k / npEndemicW p k * (npEndemicU p k / U k)
        have hx : 0 < x := div_pos hVstar_pos hV
        have hy : 0 < y := mul_pos (div_pos hWk hW1_pos) (div_pos hU1_pos hUk)
        have hinv : (x * y)⁻¹ =
            V / strainThreshold (p.strain k) * (U k / npEndemicU p k) * (npEndemicW p k / W k) := by
          dsimp [x, y]
          have h1 : V ≠ 0 := ne_of_gt hV
          have h2 : strainThreshold (p.strain k) ≠ 0 := ne_of_gt hVstar_pos
          have h3 : U k ≠ 0 := ne_of_gt hUk
          have h4 : npEndemicU p k ≠ 0 := ne_of_gt hU1_pos
          have h5 : W k ≠ 0 := ne_of_gt hWk
          have h6 : npEndemicW p k ≠ 0 := ne_of_gt hW1_pos
          field_simp
        have ham := amgm3_le_zero hx hy
        rw [hinv] at ham
        have hpre : 0 < (p.strain k).τ * strainThreshold (p.strain k) * npEndemicU p k :=
          mul_pos (mul_pos (p.strain k).hτ hVstar_pos) hU1_pos
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpre) ham
      have ht3 : 0 ≤ domWeight (p.strain k) * ∑ j ∈ Finset.univ.erase k,
          (p.strain j).τ * (U j / V) *
            ((strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
                (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
                (strainThreshold (p.strain j)) ^ 2 * V ^ 2 +
              strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
                (1 - V / strainThreshold (p.strain j)) ^ 2) := by
        refine mul_nonneg (le_of_lt hc1) (Finset.sum_nonneg fun j hj => ?_)
        have hjk := (Finset.mem_erase.mp hj).1
        have hA : 0 < strainThreshold (p.strain j) := strainThreshold_pos (p.strain j)
        have hB : 0 < strainDisassembly (p.strain j) := strainDisassembly_pos (p.strain j)
        have hAV : 0 < strainThreshold (p.strain j) - strainThreshold (p.strain k) :=
          sub_pos.mpr (hAj_gt j hjk)
        have hAB : 0 < strainThreshold (p.strain j) - strainDisassembly (p.strain j) :=
          sub_pos.mpr (strainThreshold_gt_disassembly (p.strain j))
        have h1 : 0 ≤ (p.strain j).τ * (U j / V) :=
          mul_nonneg (le_of_lt (p.strain j).hτ) (div_nonneg (hrest j hjk).1 (le_of_lt hV))
        have h2 : 0 ≤ (strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
              (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
              (strainThreshold (p.strain j)) ^ 2 * V ^ 2 +
            strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
              (1 - V / strainThreshold (p.strain j)) ^ 2 := by
          positivity
        exact mul_nonneg h1 h2
      have ht1_neg : -(p.γ + (p.γ + (p.strain k).τ * U k) *
          ((p.strain k).β * (p.strain k).x ^ 2 /
            ((p.strain k).τ * strainThreshold (p.strain k) - (p.strain k).β * (p.strain k).x ^ 2))) *
          (V - strainThreshold (p.strain k)) ^ 2 / V ≤ 0 := by
        rw [neg_mul, neg_div]
        linarith
      linarith
    exact ⟨hL_nn, hL_zero, hdid, hle⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold etaVerbatimEqu27 strainThreshold strainDisassembly appendixA2TypoWitness
      norm_num
    · unfold etaVerbatimEqu27 strainThreshold strainDisassembly appendixA2TypoWitness
      norm_num
    · unfold etaRepairedDenom strainThreshold strainDisassembly appendixA2SingularityWitness
      norm_num
    · unfold smoothStrainWeight strainThreshold strainDisassembly appendixA2SingularityWitness
      norm_num
    · intro sj
      unfold equ32VerbatimPoly
      ring
    · intro c hc
      have hUc : 0 < c * npEndemicU p k := mul_pos hc hU1_pos
      have hWc : 0 < c * npEndemicW p k := mul_pos hc hW1_pos
      have hd := hderiv_id (strainThreshold (p.strain k))
        (fun j => if j = k then c * npEndemicU p k else 0)
        (fun j => if j = k then c * npEndemicW p k else 0)
        hVstar_pos (by simp [hUc]) (by simp [hWc])
      rw [hd]
      have hs0 : ∑ j ∈ Finset.univ.erase k,
          (p.strain j).τ * ((if j = k then c * npEndemicU p k else 0) / strainThreshold (p.strain k)) *
            ((strainThreshold (p.strain j) - strainThreshold (p.strain k)) *
                (strainThreshold (p.strain j) - strainDisassembly (p.strain j)) /
                (strainThreshold (p.strain j)) ^ 2 * strainThreshold (p.strain k) ^ 2 +
              strainDisassembly (p.strain j) * strainThreshold (p.strain k) *
                (1 - strainThreshold (p.strain k) / strainThreshold (p.strain j)) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk := (Finset.mem_erase.mp hj).1
        rw [if_neg hjk, zero_div, mul_zero, zero_mul]
      rw [hs0]
      simp only [ite_true]
      have hVne : strainThreshold (p.strain k) ≠ 0 := ne_of_gt hVstar_pos
      have hUne : npEndemicU p k ≠ 0 := ne_of_gt hU1_pos
      have hWne : npEndemicW p k ≠ 0 := ne_of_gt hW1_pos
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp
      ring

/-! ### Suite 3: Single-Strain Template-Assistance Invariance, DFE & Erratum 5a -/

/-- **Suite 3 (`Sect. 3.1-3.2`, System 9, `Equ10`-`Equ14`, Lemma 1, Proposition 1 & Erratum 5a)**:
    Proves analytical properties of `f(S) = S^2/(K+S)`, inward-pointing positive invariance on
    `X` and total mass dissipation (Lemma 1), exact DFE characteristic polynomial factorization
    and unconditional Hurwitz stability when `f'(0) = 0` (Proposition 1), plus **Verbatim
    Erratum 5a** (`Par31` omitting factor `rho` in the fourth DFE eigenvalue, with an explicit
    stability sign-reversal witness). -/
theorem solution_template_assistance_invariance_and_dfe (p : SingleTAParams) :
    -- (a) Michaelis-Menten cooperative templating properties (Equ10)
    (templatingRate p.s.K 0 = 0 ∧ templatingRateDeriv p.s.K 0 = 0 ∧
      ∀ S : ℝ, 0 < S →
        HasDerivAt (templatingRate p.s.K) (templatingRateDeriv p.s.K S) S ∧
        0 < templatingRate p.s.K S ∧ templatingRate p.s.K S < S ∧
        templatingRateDeriv p.s.K S = 1 - p.s.K ^ 2 / (p.s.K + S) ^ 2 ∧
        0 < templatingRateDeriv p.s.K S ∧ templatingRateDeriv p.s.K S < 1) ∧
    -- (b) Lemma 1: positive invariance on X = {V, S, U >= 0, P >= x_0 U} & total mass dissipation
    (∀ S : ℝ, 0 ≤ S → 0 < taRhsV p 0 S) ∧
    (∀ V U : ℝ, 0 ≤ U → 0 ≤ taRhsS p.s V 0 U) ∧
    (∀ P : ℝ, 0 ≤ P → 0 ≤ taRhsU p.s 0 P) ∧
    (∀ S U : ℝ, 0 ≤ S → 0 ≤ U →
      0 ≤ taRhsP p.s S U (p.s.x * U) - p.s.x * taRhsU p.s U (p.s.x * U)) ∧
    (∀ V S U P : ℝ, 0 ≤ V → 0 ≤ S → 0 ≤ P →
      taRhsV p V S + taRhsS p.s V S U + taRhsP p.s S U P =
        p.lam - p.γ * V - p.s.δ * S - p.s.μ * P ∧
      taRhsV p V S + taRhsS p.s V S U + taRhsP p.s S U P ≤
        p.lam - min p.γ (min p.s.δ p.s.μ) * (V + S + P)) ∧
    -- (c) Proposition 1: exact DFE characteristic polynomial & universal local stability
    (∀ (fp0 : ℝ) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (taJacobianGen p 0 fp0 (p.lam / p.γ) 0 0).map (Complex.ofReal : ℝ → ℂ)) =
        (z + (p.γ : ℂ)) *
        (z + ((p.s.ω + p.s.δ - p.s.ρ * (p.lam / p.γ) * fp0 : ℝ) : ℂ)) *
        (z + ((p.s.μ + p.s.β * p.s.x : ℝ) : ℂ)) ^ 2) ∧
    (∀ fp0 : ℝ,
      IsHurwitz (taJacobianGen p 0 fp0 (p.lam / p.γ) 0 0) ↔
        p.lam / p.γ * fp0 < (p.s.ω + p.s.δ) / p.s.ρ) ∧
    IsHurwitz (taJacobian p (p.lam / p.γ) 0 0) ∧
    -- (d) Verbatim Erratum 5a (Par31 omits rho in 4th eigenvalue, reversing stability sign)
    (∃ (lam γ ρ ω δ fp0 : ℝ), 0 < lam ∧ 0 < γ ∧ 0 < ρ ∧ 0 < ω ∧ 0 < δ ∧ 0 < fp0 ∧
      lam / γ * fp0 - ω - δ < 0 ∧ 0 < ρ * (lam / γ) * fp0 - ω - δ) := by
  have hfact_dfe : ∀ (fp0 : ℝ) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (taJacobianGen p 0 fp0 (p.lam / p.γ) 0 0).map (Complex.ofReal : ℝ → ℂ)) =
        (z + (p.γ : ℂ)) *
        (z + ((p.s.ω + p.s.δ - p.s.ρ * (p.lam / p.γ) * fp0 : ℝ) : ℂ)) *
        (z + ((p.s.μ + p.s.β * p.s.x : ℝ) : ℂ)) ^ 2 := by
    intro fp0 z
    unfold taJacobianGen
    simp only [det_fin_four, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val]
    norm_num
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfact_dfe, ?_, ?_, ?_⟩
  · refine ⟨by unfold templatingRate; simp, by unfold templatingRateDeriv; simp, ?_⟩
    intro S hS
    have hKS : 0 < p.s.K + S := add_pos p.s.hK hS
    have hKSne : p.s.K + S ≠ 0 := ne_of_gt hKS
    have hderiv : HasDerivAt (templatingRate p.s.K) (templatingRateDeriv p.s.K S) S := by
      unfold templatingRate templatingRateDeriv
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * S) S := by
        simpa using hasDerivAt_pow 2 S
      have hden : HasDerivAt (fun x : ℝ => p.s.K + x) 1 S := by
        simpa using (hasDerivAt_id S).const_add p.s.K
      have hq : HasDerivAt (fun x : ℝ => x ^ 2 / (p.s.K + x))
          ((2 * S * (p.s.K + S) - S ^ 2 * 1) / (p.s.K + S) ^ 2) S :=
        hnum.div hden hKSne
      have hdeq : (2 * S * (p.s.K + S) - S ^ 2 * 1) / (p.s.K + S) ^ 2 =
          S * (2 * p.s.K + S) / (p.s.K + S) ^ 2 := by
        congr 1
        ring
      rw [← hdeq]
      exact hq
    have hfpos : 0 < templatingRate p.s.K S := div_pos (sq_pos_of_pos hS) hKS
    have hflt : templatingRate p.s.K S < S := by
      unfold templatingRate
      rw [div_lt_iff₀ hKS]
      nlinarith [p.s.hK]
    have hdf_id : templatingRateDeriv p.s.K S = 1 - p.s.K ^ 2 / (p.s.K + S) ^ 2 := by
      unfold templatingRateDeriv
      field_simp
      ring
    have hdf_pos : 0 < templatingRateDeriv p.s.K S := by
      unfold templatingRateDeriv
      exact div_pos (mul_pos hS (by nlinarith [p.s.hK])) (sq_pos_of_pos hKS)
    have hdf_lt1 : templatingRateDeriv p.s.K S < 1 := by
      rw [hdf_id]
      have hfrac : 0 < p.s.K ^ 2 / (p.s.K + S) ^ 2 := div_pos (sq_pos_of_pos p.s.hK) (sq_pos_of_pos hKS)
      linarith
    exact ⟨hderiv, hfpos, hflt, hdf_id, hdf_pos, hdf_lt1⟩
  · intro S hS
    unfold taRhsV taRhsVGen
    nlinarith [p.hlam, p.s.hω]
  · intro V U hU
    unfold taRhsS taRhsSGen templatingRate
    have h0 : p.s.ρ * V * (0 ^ 2 / (p.s.K + 0)) - p.s.ω * 0 - p.s.δ * 0 - p.s.τ * 0 * U +
        p.s.β * p.s.x ^ 2 * U = p.s.β * p.s.x ^ 2 * U := by ring
    rw [h0]
    exact mul_nonneg (mul_nonneg (le_of_lt p.s.hβ) (sq_nonneg p.s.x)) hU
  · intro P hP
    unfold taRhsU
    nlinarith [p.s.hβ]
  · intro S U hS hU
    unfold taRhsP taRhsU
    have hid : p.s.τ * S * U - p.s.μ * (p.s.x * U) - p.s.β * p.s.x ^ 2 * U -
        p.s.x * (-p.s.μ * U + p.s.β * (p.s.x * U) - 2 * p.s.β * p.s.x * U) =
        p.s.τ * S * U := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (le_of_lt p.s.hτ) hS) hU
  · intro V S U P hV hS hP
    unfold taRhsV taRhsVGen taRhsS taRhsSGen taRhsP
    have hsum : (p.lam - p.γ * V - p.s.ρ * V * templatingRate p.s.K S + p.s.ω * S) +
        (p.s.ρ * V * templatingRate p.s.K S - p.s.ω * S - p.s.δ * S -
          p.s.τ * S * U + p.s.β * p.s.x ^ 2 * U) +
        (p.s.τ * S * U - p.s.μ * P - p.s.β * p.s.x ^ 2 * U) =
        p.lam - p.γ * V - p.s.δ * S - p.s.μ * P := by ring
    refine ⟨hsum, ?_⟩
    rw [hsum]
    set ε := min p.γ (min p.s.δ p.s.μ)
    have hεγ : ε ≤ p.γ := min_le_left _ _
    have hεδ : ε ≤ p.s.δ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hεμ : ε ≤ p.s.μ := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith
  · intro fp0
    constructor
    · intro hH
      set lam4 : ℝ := p.s.ρ * (p.lam / p.γ) * fp0 - p.s.ω - p.s.δ
      by_cases hcond : lam4 < 0
      · rw [lt_div_iff₀ p.s.hρ]
        dsimp [lam4] at hcond
        linarith
      · push Not at hcond
        have hdet0 : Matrix.det ((lam4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (taJacobianGen p 0 fp0 (p.lam / p.γ) 0 0).map (Complex.ofReal : ℝ → ℂ)) = 0 := by
          rw [hfact_dfe]
          have hz2 : (lam4 : ℂ) + ((p.s.ω + p.s.δ - p.s.ρ * (p.lam / p.γ) * fp0 : ℝ) : ℂ) = 0 := by
            dsimp [lam4]; push_cast; ring
          rw [hz2, mul_zero, zero_mul]
        obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have heig : (taJacobianGen p 0 fp0 (p.lam / p.γ) 0 0).map (Complex.ofReal : ℝ → ℂ) *ᵥ v =
            (lam4 : ℂ) • v := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
          exact (sub_eq_zero.mp hvmul).symm
        have hneg := hH (lam4 : ℂ) v hv0 heig
        rw [Complex.ofReal_re] at hneg
        linarith
    · intro hcond lam z hz heig
      have hdet := det_sub_eq_zero_of_eigenpair _ lam z hz heig
      rw [hfact_dfe] at hdet
      rcases mul_eq_zero.mp hdet with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith [p.hγ]
        · have hre := congrArg Complex.re h2
          simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
          rw [lt_div_iff₀ p.s.hρ] at hcond
          linarith
      · have h3' : lam + ((p.s.μ + p.s.β * p.s.x : ℝ) : ℂ) = 0 := sq_eq_zero_iff.mp h3
        have hre := congrArg Complex.re h3'
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        nlinarith [p.s.hμ, p.s.hβ, p.s.hx]
  · have hta_eq : taJacobian p (p.lam / p.γ) 0 0 = taJacobianGen p 0 0 (p.lam / p.γ) 0 0 := by
      unfold taJacobian templatingRate templatingRateDeriv
      simp
    rw [hta_eq]
    intro lam z hz heig
    have hdet := det_sub_eq_zero_of_eigenpair _ lam z hz heig
    rw [hfact_dfe] at hdet
    rcases mul_eq_zero.mp hdet with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hre := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [p.hγ]
      · have hre := congrArg Complex.re h2
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [p.s.hω, p.s.hδ]
    · have h3' := sq_eq_zero_iff.mp h3
      have hre := congrArg Complex.re h3'
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      nlinarith [p.s.hμ, p.s.hβ, p.s.hx]
  · exact ⟨2, 1, 2, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩

/-! ### Suite 4: Subunits-Only Saddle-Node Equilibria, Counterexample & Repair of Proposition 2 -/

private lemma taSub_quad_eq {p : SingleTAParams} {S : ℝ}
    (hquad : S ^ 2 - 2 * taSubHalfSum p * S + taSubProd p = 0) :
    p.s.ρ * taSubV p S * S = (p.s.ω + p.s.δ) * (p.s.K + S) := by
  unfold taSubHalfSum taSubProd at hquad
  unfold taSubV
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ
  have hδ : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
  have hρ : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
  have hscaled : p.γ * p.s.δ * p.s.ρ * (S ^ 2 -
      2 * ((1 / 2 : ℝ) * (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ))) * S +
      (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) = 0 := by rw [hquad]; ring
  have hclean : S * (p.s.δ * p.s.ρ * S - (p.s.ρ * p.lam - p.γ * (p.s.ω + p.s.δ))) +
      p.γ * (p.s.ω + p.s.δ) * p.s.K = 0 := by
    have hmul0 : p.γ * (S * (p.s.δ * p.s.ρ * S - (p.s.ρ * p.lam - p.γ * (p.s.ω + p.s.δ))) +
        p.γ * (p.s.ω + p.s.δ) * p.s.K) = 0 := by
      have heq : p.γ * (S * (p.s.δ * p.s.ρ * S - (p.s.ρ * p.lam - p.γ * (p.s.ω + p.s.δ))) +
          p.γ * (p.s.ω + p.s.δ) * p.s.K) =
          p.γ * p.s.δ * p.s.ρ * (S ^ 2 -
            2 * ((1 / 2 : ℝ) * (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ))) * S +
            (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) := by
        field_simp
      rw [heq, hscaled]
    exact (mul_eq_zero.mp hmul0).resolve_left hγ
  field_simp
  linear_combination -hclean

private lemma taSubBlockA_trace_det {p : SingleTAParams} {S : ℝ} (hS : 0 < S)
    (hquad : S ^ 2 - 2 * taSubHalfSum p * S + taSubProd p = 0) :
    Matrix.trace (taSubBlockA p S) =
      (p.s.K * (p.s.ω + p.s.δ - p.γ) - p.γ * S - p.s.ρ * S ^ 2) / (p.s.K + S) ∧
    Matrix.det (taSubBlockA p S) =
      (p.s.ρ * p.s.δ * S ^ 2 - p.γ * p.s.K * (p.s.ω + p.s.δ)) / (p.s.K + S) := by
  have hrel := taSub_quad_eq hquad
  have hKS : p.s.K + S ≠ 0 := ne_of_gt (add_pos p.s.hK hS)
  have hVdf : p.s.ρ * taSubV p S * templatingRateDeriv p.s.K S =
      (p.s.ω + p.s.δ) * (2 * p.s.K + S) / (p.s.K + S) := by
    unfold templatingRateDeriv
    have : p.s.ρ * taSubV p S * (S * (2 * p.s.K + S) / (p.s.K + S) ^ 2) =
        (p.s.ρ * taSubV p S * S) * (2 * p.s.K + S) / (p.s.K + S) ^ 2 := by ring
    rw [this, hrel]
    field_simp
  unfold taSubBlockA templatingRate
  constructor
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show p.s.ρ * taSubV p S * templatingRateDeriv p.s.K S =
        (p.s.ω + p.s.δ) * (2 * p.s.K + S) / (p.s.K + S) from hVdf]
    field_simp
    ring
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    rw [show p.s.ρ * taSubV p S * templatingRateDeriv p.s.K S =
        (p.s.ω + p.s.δ) * (2 * p.s.K + S) / (p.s.K + S) from hVdf]
    field_simp
    ring

private lemma det_taJacobian_sub_factor (p : SingleTAParams) (S : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (taJacobian p (taSubV p S) S 0).map (Complex.ofReal : ℝ → ℂ)) =
      (z ^ 2 - ((Matrix.trace (taSubBlockA p S) : ℝ) : ℂ) * z +
        ((Matrix.det (taSubBlockA p S) : ℝ) : ℂ)) *
      (z ^ 2 + ((2 * (p.s.μ + p.s.β * p.s.x) : ℝ) : ℂ) * z +
        (((p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * S : ℝ) : ℂ)) := by
  unfold taJacobian taJacobianGen taSubBlockA
  simp only [det_fin_four, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val]
  norm_num
  push_cast
  ring

private lemma quadratic_hurwitz_iff {t d : ℝ} :
    (∀ z : ℂ, z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0 → z.re < 0) ↔ t < 0 ∧ 0 < d := by
  constructor
  · intro h
    by_cases hdisc : 0 ≤ t ^ 2 - 4 * d
    · set s := Real.sqrt (t ^ 2 - 4 * d)
      have hs : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc
      have hr1 : (((t + s) / 2 : ℝ) : ℂ) ^ 2 - (t : ℂ) * (((t + s) / 2 : ℝ) : ℂ) + (d : ℂ) = 0 := by
        norm_cast; nlinarith
      have hr2 : (((t - s) / 2 : ℝ) : ℂ) ^ 2 - (t : ℂ) * (((t - s) / 2 : ℝ) : ℂ) + (d : ℂ) = 0 := by
        norm_cast; nlinarith
      have h1 := h _ hr1
      have h2 := h _ hr2
      simp only [Complex.ofReal_re] at h1 h2
      constructor
      · linarith
      · have hprod : ((t + s) / 2) * ((t - s) / 2) = d := by nlinarith
        nlinarith
    · push Not at hdisc
      set s := Real.sqrt (4 * d - t ^ 2)
      have hs : s ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
      set z0 : ℂ := ⟨t / 2, s / 2⟩
      have hz0 : z0 ^ 2 - (t : ℂ) * z0 + (d : ℂ) = 0 := by
        apply Complex.ext
        · simp only [z0, pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
          nlinarith
        · simp only [z0, pow_two, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
          ring
      have hre := h z0 hz0
      simp only [z0] at hre
      exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨ht, hd⟩ ⟨x, y⟩ hz
    by_contra hge
    push Not at hge
    have hge' : 0 ≤ x := hge
    have hre : x ^ 2 - y ^ 2 - t * x + d = 0 := by
      have := congrArg Complex.re hz
      simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at this
      linarith
    have him : y * (2 * x - t) = 0 := by
      have := congrArg Complex.im hz
      simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at this
      linarith
    have h2x : 0 < 2 * x - t := by linarith
    have hy0 : y = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt h2x)
    rw [hy0] at hre
    nlinarith [sq_nonneg x]

private lemma taJacobian_sub_hurwitz_iff (p : SingleTAParams) (S : ℝ) :
    IsHurwitz (taJacobian p (taSubV p S) S 0) ↔
      Matrix.trace (taSubBlockA p S) < 0 ∧
      0 < Matrix.det (taSubBlockA p S) ∧
      S < taSubunitThreshold p.s := by
  set J := taJacobian p (taSubV p S) S 0
  have hiff_roots : IsHurwitz J ↔
      (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        J.map (Complex.ofReal : ℝ → ℂ)) = 0 → z.re < 0) := by
    constructor
    · intro hH z hdet
      obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have heig : J.map (Complex.ofReal : ℝ → ℂ) *ᵥ v = z • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
        exact (sub_eq_zero.mp hvmul).symm
      exact hH z v hv0 heig
    · intro hall lam z hz heig
      exact hall lam (det_sub_eq_zero_of_eigenpair J lam z hz heig)
  rw [hiff_roots]
  have hsplit_all : (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        J.map (Complex.ofReal : ℝ → ℂ)) = 0 → z.re < 0) ↔
      (∀ z : ℂ, z ^ 2 - ((Matrix.trace (taSubBlockA p S) : ℝ) : ℂ) * z +
          ((Matrix.det (taSubBlockA p S) : ℝ) : ℂ) = 0 → z.re < 0) ∧
      (∀ z : ℂ, z ^ 2 - ((-(2 * (p.s.μ + p.s.β * p.s.x)) : ℝ) : ℂ) * z +
          (((p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * S : ℝ) : ℂ) = 0 → z.re < 0) := by
    constructor
    · intro h
      refine ⟨fun z hz => h z ?_, fun z hz => h z ?_⟩
      · rw [det_taJacobian_sub_factor, hz, zero_mul]
      · rw [det_taJacobian_sub_factor]
        have hz' : z ^ 2 + ((2 * (p.s.μ + p.s.β * p.s.x) : ℝ) : ℂ) * z +
            (((p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * S : ℝ) : ℂ) = 0 := by
          push_cast at hz ⊢; linear_combination hz
        rw [hz', mul_zero]
    · rintro ⟨hA, hB⟩ z hdet
      rw [det_taJacobian_sub_factor] at hdet
      rcases mul_eq_zero.mp hdet with h1 | h2
      · exact hA z h1
      · exact hB z (by push_cast at h2 ⊢; linear_combination h2)
  rw [hsplit_all, quadratic_hurwitz_iff, quadratic_hurwitz_iff]
  have hBtr : -(2 * (p.s.μ + p.s.β * p.s.x)) < 0 := by nlinarith [p.s.hμ, p.s.hβ, p.s.hx]
  have hBdet_iff : 0 < (p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * S ↔
      S < taSubunitThreshold p.s := by
    unfold taSubunitThreshold
    rw [lt_div_iff₀ (mul_pos p.s.hβ p.s.hτ)]
    constructor <;> intro h <;> linarith
  rw [hBdet_iff]
  exact ⟨fun ⟨⟨htr, hdet⟩, _, hS⟩ => ⟨htr, hdet, hS⟩, fun ⟨htr, hdet, hS⟩ => ⟨⟨htr, hdet⟩, hBtr, hS⟩⟩

/-- **Suite 4 (`Sect. 3.2`, Proposition 2 `Equ15`-`Equ18` & Verbatim Erratum 1)**:
    Proves exact saddle-node emergence and positivity of `E_-` and `E_+` under `Equ17`,
    exact trace/det formulas for the `(V, S)` and `(U, P)` blocks, universal instability of `E_-`,
    **Verbatim Erratum 1** constructing the all-integer counterexample `prop2Counterexample`
    (`S_+ = 15 < 25 = S^*` satisfies `Equ18` yet `E_+` is UNSTABLE with `tr(A_sub) = 67/8 > 0`),
    and the **Repaired Proposition 2** (exact trace+det iff criterion, plus sufficiency of
    `delta <= gamma` restoring `Equ18`). -/
theorem solution_subunits_only_bifurcation_and_prop2_erratum (p : SingleTAParams) :
    -- (a) Under Equ17: exact positivity, ordering, equilibrium residuals, and instability of E_-
    ((p.s.ω + p.s.δ) / p.s.ρ + 2 * (p.s.δ / p.γ) * Real.sqrt (taSubProd p) < p.lam / p.γ →
      0 < taSubSMinus p ∧
      taSubSMinus p < Real.sqrt (taSubProd p) ∧
      Real.sqrt (taSubProd p) < taSubSPlus p ∧
      taSubSPlus p < p.lam / p.s.δ ∧
      0 < taSubV p (taSubSMinus p) ∧ 0 < taSubV p (taSubSPlus p) ∧
      taRhsV p (taSubV p (taSubSPlus p)) (taSubSPlus p) = 0 ∧
      taRhsS p.s (taSubV p (taSubSPlus p)) (taSubSPlus p) 0 = 0 ∧
      taRhsV p (taSubV p (taSubSMinus p)) (taSubSMinus p) = 0 ∧
      taRhsS p.s (taSubV p (taSubSMinus p)) (taSubSMinus p) 0 = 0 ∧
      Matrix.det (taSubBlockA p (taSubSMinus p)) < 0 ∧
      0 < Matrix.det (taSubBlockA p (taSubSPlus p)) ∧
      ¬ IsHurwitz (taJacobian p (taSubV p (taSubSMinus p)) (taSubSMinus p) 0) ∧
      -- Repaired Proposition 2: exact Routh-Hurwitz iff criterion for E_+
      (IsHurwitz (taJacobian p (taSubV p (taSubSPlus p)) (taSubSPlus p) 0) ↔
        taSubSPlus p < taSubunitThreshold p.s ∧
        p.s.K * (p.s.ω + p.s.δ) <
          p.s.ρ * (taSubSPlus p) ^ 2 + p.γ * taSubSPlus p + p.γ * p.s.K) ∧
      -- Biological sufficiency: under delta <= gamma, trace < -gamma < 0 holds automatically!
      (p.s.δ ≤ p.γ →
        Matrix.trace (taSubBlockA p (taSubSPlus p)) < -p.γ ∧
        (IsHurwitz (taJacobian p (taSubV p (taSubSPlus p)) (taSubSPlus p) 0) ↔
          taSubSPlus p < taSubunitThreshold p.s))) ∧
    -- (b) Verbatim Erratum 1: exact all-integer counterexample to Proposition 2's iff claim
    (taSubSPlus prop2Counterexample = 15 ∧
      taSubSMinus prop2Counterexample = 10 ∧
      taSubV prop2Counterexample 15 = 64 ∧
      taSubSPlus prop2Counterexample < taSubunitThreshold prop2Counterexample.s ∧
      Matrix.trace (taSubBlockA prop2Counterexample 15) = 67 / 8 ∧
      Matrix.det (taSubBlockA prop2Counterexample 15) = 15 / 2 ∧
      ¬ IsHurwitz (taJacobian prop2Counterexample 64 15 0)) := by
  constructor
  · intro hEqu17
    have hc_pos : 0 < taSubProd p := by
      unfold taSubProd
      have h1 : 0 < p.s.ω + p.s.δ := add_pos p.s.hω p.s.hδ
      exact mul_pos (mul_pos (div_pos h1 p.s.hρ) (div_pos p.hγ p.s.hδ)) p.s.hK
    have hsqrt_c : 0 < Real.sqrt (taSubProd p) := Real.sqrt_pos.mpr hc_pos
    have hb_gt : Real.sqrt (taSubProd p) < taSubHalfSum p := by
      unfold taSubHalfSum
      have hγ : 0 < p.γ := p.hγ
      have hδ : 0 < p.s.δ := p.s.hδ
      have hmul : (p.γ / p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ +
          2 * (p.s.δ / p.γ) * Real.sqrt (taSubProd p)) < (p.γ / p.s.δ) * (p.lam / p.γ) :=
        mul_lt_mul_of_pos_left hEqu17 (div_pos hγ hδ)
      have hγne : p.γ ≠ 0 := ne_of_gt hγ
      have hδne : p.s.δ ≠ 0 := ne_of_gt hδ
      field_simp at hmul ⊢
      linarith
    have hb_pos : 0 < taSubHalfSum p := lt_trans hsqrt_c hb_gt
    have hdisc_pos : 0 < taSubHalfSum p ^ 2 - taSubProd p := by
      have hsq : Real.sqrt (taSubProd p) ^ 2 = taSubProd p := Real.sq_sqrt (le_of_lt hc_pos)
      nlinarith
    set Δ : ℝ := Real.sqrt (taSubHalfSum p ^ 2 - taSubProd p)
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
    have hΔ_sq : Δ ^ 2 = taSubHalfSum p ^ 2 - taSubProd p := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hΔ_lt_b : Δ < taSubHalfSum p := by nlinarith
    have hSm_pos : 0 < taSubSMinus p := by unfold taSubSMinus; linarith
    have hSp_pos : 0 < taSubSPlus p := by unfold taSubSPlus; linarith
    have hprod_eq : taSubSMinus p * taSubSPlus p = taSubProd p := by
      unfold taSubSMinus taSubSPlus
      nlinarith [hΔ_sq]
    have hSm_lt_Sp : taSubSMinus p < taSubSPlus p := by unfold taSubSMinus taSubSPlus; linarith
    have hSm_lt_sqrt : taSubSMinus p < Real.sqrt (taSubProd p) := by
      have hsq : Real.sqrt (taSubProd p) ^ 2 = taSubProd p := Real.sq_sqrt (le_of_lt hc_pos)
      nlinarith [hprod_eq, hSm_lt_Sp, hSm_pos]
    have hsqrt_lt_Sp : Real.sqrt (taSubProd p) < taSubSPlus p := by
      have hsq : Real.sqrt (taSubProd p) ^ 2 = taSubProd p := Real.sq_sqrt (le_of_lt hc_pos)
      nlinarith [hprod_eq, hSm_lt_Sp, hSm_pos]
    have hSp_lt_lamd : taSubSPlus p < p.lam / p.s.δ := by
      have hsum : taSubSPlus p + taSubSMinus p = 2 * taSubHalfSum p := by
        unfold taSubSPlus taSubSMinus; ring
      have h2b : 2 * taSubHalfSum p < p.lam / p.s.δ := by
        unfold taSubHalfSum
        have hpos : 0 < (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) :=
          mul_pos (div_pos (add_pos p.s.hω p.s.hδ) p.s.hρ) (div_pos p.hγ p.s.hδ)
        linarith
      linarith
    have hV_pos : ∀ S : ℝ, S < p.lam / p.s.δ → 0 < taSubV p S := by
      intro S hS
      unfold taSubV
      have hlt : p.s.δ * S < p.lam := (lt_div_iff₀' p.s.hδ).mp hS
      have hγne : p.γ ≠ 0 := ne_of_gt p.hγ
      have : p.lam / p.γ - p.s.δ / p.γ * S = (p.lam - p.s.δ * S) / p.γ := by field_simp
      rw [this]
      exact div_pos (by linarith) p.hγ
    have hquad_p : taSubSPlus p ^ 2 - 2 * taSubHalfSum p * taSubSPlus p + taSubProd p = 0 := by
      unfold taSubSPlus
      nlinarith [hΔ_sq]
    have hquad_m : taSubSMinus p ^ 2 - 2 * taSubHalfSum p * taSubSMinus p + taSubProd p = 0 := by
      unfold taSubSMinus
      nlinarith [hΔ_sq]
    have hres_of_quad : ∀ S : ℝ, 0 < S → S ^ 2 - 2 * taSubHalfSum p * S + taSubProd p = 0 →
        taRhsV p (taSubV p S) S = 0 ∧ taRhsS p.s (taSubV p S) S 0 = 0 := by
      intro S hS hq
      have hrel := taSub_quad_eq hq
      have hKS : p.s.K + S ≠ 0 := ne_of_gt (add_pos p.s.hK hS)
      have hγne : p.γ ≠ 0 := ne_of_gt p.hγ
      have hS0 : taRhsS p.s (taSubV p S) S 0 = 0 := by
        unfold taRhsS taRhsSGen templatingRate
        field_simp
        linear_combination S * hrel
      have hV0 : taRhsV p (taSubV p S) S = 0 := by
        have hsum : taRhsV p (taSubV p S) S + taRhsS p.s (taSubV p S) S 0 =
            p.lam - p.γ * taSubV p S - p.s.δ * S := by
          unfold taRhsV taRhsVGen taRhsS taRhsSGen; ring
        have hzero : p.lam - p.γ * taSubV p S - p.s.δ * S = 0 := by
          unfold taSubV; field_simp; ring
        linarith
      exact ⟨hV0, hS0⟩
    have hresp := hres_of_quad _ hSp_pos hquad_p
    have hresm := hres_of_quad _ hSm_pos hquad_m
    have htd_m := taSubBlockA_trace_det hSm_pos hquad_m
    have htd_p := taSubBlockA_trace_det hSp_pos hquad_p
    have hdet_m_neg : Matrix.det (taSubBlockA p (taSubSMinus p)) < 0 := by
      rw [htd_m.2]
      refine div_neg_of_neg_of_pos ?_ (add_pos p.s.hK hSm_pos)
      have hsq : taSubSMinus p ^ 2 < taSubProd p := by
        have h1 : Real.sqrt (taSubProd p) ^ 2 = taSubProd p := Real.sq_sqrt (le_of_lt hc_pos)
        nlinarith
      unfold taSubProd at hsq
      have hmul : (p.s.ρ * p.s.δ) * taSubSMinus p ^ 2 <
          (p.s.ρ * p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) :=
        mul_lt_mul_of_pos_left hsq (mul_pos p.s.hρ p.s.hδ)
      have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
      have hδne : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
      have hsimp : (p.s.ρ * p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) =
          p.γ * p.s.K * (p.s.ω + p.s.δ) := by field_simp
      linarith
    have hdet_p_pos : 0 < Matrix.det (taSubBlockA p (taSubSPlus p)) := by
      rw [htd_p.2]
      refine div_pos ?_ (add_pos p.s.hK hSp_pos)
      have hsq : taSubProd p < taSubSPlus p ^ 2 := by
        have h1 : Real.sqrt (taSubProd p) ^ 2 = taSubProd p := Real.sq_sqrt (le_of_lt hc_pos)
        nlinarith
      unfold taSubProd at hsq
      have hmul : (p.s.ρ * p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) <
          (p.s.ρ * p.s.δ) * taSubSPlus p ^ 2 :=
        mul_lt_mul_of_pos_left hsq (mul_pos p.s.hρ p.s.hδ)
      have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
      have hδne : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
      have hsimp : (p.s.ρ * p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) =
          p.γ * p.s.K * (p.s.ω + p.s.δ) := by field_simp
      linarith
    have hhurw_sub : ∀ S : ℝ,
        IsHurwitz (taJacobian p (taSubV p S) S 0) ↔
          Matrix.trace (taSubBlockA p S) < 0 ∧
          0 < Matrix.det (taSubBlockA p S) ∧
          S < taSubunitThreshold p.s :=
      taJacobian_sub_hurwitz_iff p
    have hEm_unstab : ¬ IsHurwitz (taJacobian p (taSubV p (taSubSMinus p)) (taSubSMinus p) 0) := by
      rw [hhurw_sub]
      intro h
      linarith [h.2.1]
    have hEp_rep : IsHurwitz (taJacobian p (taSubV p (taSubSPlus p)) (taSubSPlus p) 0) ↔
        taSubSPlus p < taSubunitThreshold p.s ∧
        p.s.K * (p.s.ω + p.s.δ) <
          p.s.ρ * (taSubSPlus p) ^ 2 + p.γ * taSubSPlus p + p.γ * p.s.K := by
      rw [hhurw_sub, htd_p.1]
      have htr_iff : (p.s.K * (p.s.ω + p.s.δ - p.γ) - p.γ * taSubSPlus p -
            p.s.ρ * taSubSPlus p ^ 2) / (p.s.K + taSubSPlus p) < 0 ↔
          p.s.K * (p.s.ω + p.s.δ) <
            p.s.ρ * taSubSPlus p ^ 2 + p.γ * taSubSPlus p + p.γ * p.s.K := by
        have hKS : 0 < p.s.K + taSubSPlus p := add_pos p.s.hK hSp_pos
        rw [div_lt_iff₀ hKS, zero_mul]
        have hexp : p.s.K * (p.s.ω + p.s.δ - p.γ) - p.γ * taSubSPlus p -
            p.s.ρ * taSubSPlus p ^ 2 =
            p.s.K * (p.s.ω + p.s.δ) -
              (p.s.ρ * taSubSPlus p ^ 2 + p.γ * taSubSPlus p + p.γ * p.s.K) := by ring
        rw [hexp]
        exact sub_lt_zero
      rw [htr_iff]
      exact ⟨fun ⟨htr, _, hS⟩ => ⟨hS, htr⟩, fun ⟨hS, htr⟩ => ⟨htr, hdet_p_pos, hS⟩⟩
    have hdelta_le : p.s.δ ≤ p.γ →
        Matrix.trace (taSubBlockA p (taSubSPlus p)) < -p.γ ∧
        (IsHurwitz (taJacobian p (taSubV p (taSubSPlus p)) (taSubSPlus p) 0) ↔
          taSubSPlus p < taSubunitThreshold p.s) := by
      intro hδγ
      have hKS : 0 < p.s.K + taSubSPlus p := add_pos p.s.hK hSp_pos
      have hdet_num : p.γ * p.s.K * (p.s.ω + p.s.δ) < p.s.ρ * p.s.δ * taSubSPlus p ^ 2 := by
        have h0 := hdet_p_pos
        rw [htd_p.2, div_pos_iff_of_pos_right hKS] at h0
        linarith only [h0]
      have hcomp : p.s.δ * (p.s.K * (p.s.ω + p.s.δ)) ≤ p.γ * (p.s.K * (p.s.ω + p.s.δ)) :=
        mul_le_mul_of_nonneg_right hδγ (le_of_lt (mul_pos p.s.hK (add_pos p.s.hω p.s.hδ)))
      have hK_lt : p.s.K * (p.s.ω + p.s.δ) < p.s.ρ * taSubSPlus p ^ 2 := by
        have h1 : p.s.δ * (p.s.K * (p.s.ω + p.s.δ)) < p.s.δ * (p.s.ρ * taSubSPlus p ^ 2) := by
          have ha : p.γ * (p.s.K * (p.s.ω + p.s.δ)) = p.γ * p.s.K * (p.s.ω + p.s.δ) := by ring
          have hb : p.s.ρ * p.s.δ * taSubSPlus p ^ 2 = p.s.δ * (p.s.ρ * taSubSPlus p ^ 2) := by ring
          linarith only [hdet_num, hcomp, ha, hb]
        exact lt_of_mul_lt_mul_left h1 (le_of_lt p.s.hδ)
      have htr_lt : Matrix.trace (taSubBlockA p (taSubSPlus p)) < -p.γ := by
        rw [htd_p.1, div_lt_iff₀ hKS]
        have hexp : p.s.K * (p.s.ω + p.s.δ - p.γ) - p.γ * taSubSPlus p -
            p.s.ρ * taSubSPlus p ^ 2 - (-p.γ * (p.s.K + taSubSPlus p)) =
            p.s.K * (p.s.ω + p.s.δ) - p.s.ρ * taSubSPlus p ^ 2 := by ring
        linarith only [hK_lt, hexp]
      refine ⟨htr_lt, ?_⟩
      rw [hEp_rep]
      have htr_cond : p.s.K * (p.s.ω + p.s.δ) <
          p.s.ρ * taSubSPlus p ^ 2 + p.γ * taSubSPlus p + p.γ * p.s.K := by
        have hpos1 : 0 < p.γ * p.s.K := mul_pos p.hγ p.s.hK
        have hpos2 : 0 < p.γ * taSubSPlus p := mul_pos p.hγ hSp_pos
        linarith only [hK_lt, hpos1, hpos2]
      exact ⟨fun h => h.1, fun h => ⟨h, htr_cond⟩⟩
    exact ⟨hSm_pos, hSm_lt_sqrt, hsqrt_lt_Sp, hSp_lt_lamd,
      hV_pos _ (lt_trans hSm_lt_Sp hSp_lt_lamd), hV_pos _ hSp_lt_lamd,
      hresp.1, hresp.2, hresm.1, hresm.2, hdet_m_neg, hdet_p_pos,
      hEm_unstab, hEp_rep, hdelta_le⟩
  · -- Verbatim Erratum 1 concrete all-integer counterexample
    have hSp : taSubSPlus prop2Counterexample = 15 := by
      unfold taSubSPlus taSubHalfSum taSubProd prop2Counterexample
      norm_num
    have hSm : taSubSMinus prop2Counterexample = 10 := by
      unfold taSubSMinus taSubHalfSum taSubProd prop2Counterexample
      norm_num
    have hVp : taSubV prop2Counterexample 15 = 64 := by
      unfold taSubV prop2Counterexample
      norm_num
    have hlt : taSubSPlus prop2Counterexample < taSubunitThreshold prop2Counterexample.s := by
      rw [hSp]
      unfold taSubunitThreshold prop2Counterexample
      norm_num
    have htr : Matrix.trace (taSubBlockA prop2Counterexample 15) = 67 / 8 := by
      unfold taSubBlockA taSubV templatingRate templatingRateDeriv prop2Counterexample
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      norm_num
    have hdet : Matrix.det (taSubBlockA prop2Counterexample 15) = 15 / 2 := by
      unfold taSubBlockA taSubV templatingRate templatingRateDeriv prop2Counterexample
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      norm_num
    have hunstab : ¬ IsHurwitz (taJacobian prop2Counterexample 64 15 0) := by
      intro hH
      set lam0 : ℝ := (67 + Real.sqrt 2569) / 16
      have hlam0_pos : 0 < lam0 := by
        dsimp [lam0]
        have : 0 ≤ Real.sqrt 2569 := Real.sqrt_nonneg _
        linarith
      have hsq : Real.sqrt 2569 ^ 2 = 2569 := Real.sq_sqrt (by norm_num)
      have hroot : (lam0 : ℂ) ^ 2 -
          ((Matrix.trace (taSubBlockA prop2Counterexample 15) : ℝ) : ℂ) * (lam0 : ℂ) +
          ((Matrix.det (taSubBlockA prop2Counterexample 15) : ℝ) : ℂ) = 0 := by
        rw [htr, hdet]
        norm_cast
        dsimp [lam0]
        nlinarith [hsq]
      have hdet0 : Matrix.det ((lam0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (taJacobian prop2Counterexample 64 15 0).map (Complex.ofReal : ℝ → ℂ)) = 0 := by
        rw [← hVp, det_taJacobian_sub_factor, hroot, zero_mul]
      obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have heig : (taJacobian prop2Counterexample 64 15 0).map (Complex.ofReal : ℝ → ℂ) *ᵥ v =
          (lam0 : ℂ) • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
        exact (sub_eq_zero.mp hvmul).symm
      have hneg := hH (lam0 : ℂ) v hv0 heig
      rw [Complex.ofReal_re] at hneg
      linarith
    exact ⟨hSp, hSm, hVp, hlt, htr, hdet, hunstab⟩

/-! ### Suite 5: Endemic Equilibrium, Remark 1 Trichotomy & Analytic Co-Stability -/

/-- Helper certifying `IsHurwitz (taJacobian p V S U)` via sparse `charPoly4Coeffs_taShape`. -/
private lemma taJacobian_hurwitz_of_rh (p : SingleTAParams) (V S U : ℝ)
    (ha1 : 0 < (charPoly4Coeffs (taJacobian p V S U)).1)
    (ha2 : 0 < (charPoly4Coeffs (taJacobian p V S U)).2.1)
    (ha3 : 0 < (charPoly4Coeffs (taJacobian p V S U)).2.2.1)
    (ha4 : 0 < (charPoly4Coeffs (taJacobian p V S U)).2.2.2)
    (hD3 : 0 < (charPoly4Coeffs (taJacobian p V S U)).1 *
        (charPoly4Coeffs (taJacobian p V S U)).2.1 * (charPoly4Coeffs (taJacobian p V S U)).2.2.1 -
      (charPoly4Coeffs (taJacobian p V S U)).2.2.1 ^ 2 -
      (charPoly4Coeffs (taJacobian p V S U)).1 ^ 2 * (charPoly4Coeffs (taJacobian p V S U)).2.2.2) :
    IsHurwitz (taJacobian p V S U) :=
  isHurwitz_of_routh_hurwitz_4 _ ha1 ha2 ha3 ha4 hD3

private lemma table1_strain1_endemic_hurwitz :
    IsHurwitz (taJacobian table1TwoStrain.toSingle1
      (taEndemicV table1TwoStrain.toSingle1)
      (taSubunitThreshold table1Strain1)
      (taEndemicU table1TwoStrain.toSingle1)) := by
  have hS : taSubunitThreshold table1Strain1 = 43681 / 750 := by
    unfold taSubunitThreshold table1Strain1; norm_num
  have hV : taEndemicV table1TwoStrain.toSingle1 = 489304529761 / 11110202555 := by
    unfold taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle1
      table1TwoStrain table1Strain1
    norm_num
  have hU : taEndemicU table1TwoStrain.toSingle1 = 484673818608067 / 2422024156990 := by
    unfold taEndemicU taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle1
      table1TwoStrain table1Strain1
    norm_num
  have hcp : charPoly4Coeffs (taJacobian table1TwoStrain.toSingle1
      (taEndemicV table1TwoStrain.toSingle1)
      (taSubunitThreshold table1Strain1)
      (taEndemicU table1TwoStrain.toSingle1)) =
      (2837806417071973793597 / 190135405513636910625,
       43143495100283685023030581 / 76054162205454764250000,
       60026025718603309092324597 / 1267569370090912737500000,
       484673818608067 / 392513437500000) := by
    rw [hS, hV, hU]
    unfold taJacobian taJacobianGen
    rw [charPoly4Coeffs_taShape]
    unfold templatingRate templatingRateDeriv TwoStrainTAParams.toSingle1
      table1TwoStrain table1Strain1
    dsimp only []
    refine Prod.ext (by norm_num) (Prod.ext (by norm_num) (Prod.ext (by norm_num) (by norm_num)))
  apply taJacobian_hurwitz_of_rh <;> rw [hcp] <;> norm_num

private lemma table1_strain2_endemic_hurwitz :
    IsHurwitz (taJacobian table1TwoStrain.toSingle2
      (taEndemicV table1TwoStrain.toSingle2)
      (taSubunitThreshold table1Strain2)
      (taEndemicU table1TwoStrain.toSingle2)) := by
  have hS : taSubunitThreshold table1Strain2 = 512 / 25 := by
    unfold taSubunitThreshold table1Strain2; norm_num
  have hV : taEndemicV table1TwoStrain.toSingle2 = 28623036 / 159661 := by
    unfold taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle2
      table1TwoStrain table1Strain2
    norm_num
  have hU : taEndemicU table1TwoStrain.toSingle2 = 5614787840 / 4949491 := by
    unfold taEndemicU taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle2
      table1TwoStrain table1Strain2
    norm_num
  have hcp : charPoly4Coeffs (taJacobian table1TwoStrain.toSingle2
      (taEndemicV table1TwoStrain.toSingle2)
      (taSubunitThreshold table1Strain2)
      (taEndemicU table1TwoStrain.toSingle2)) =
      (5710851056104 / 31058056025,
       4428378652809757 / 2329354201875,
       4997673506155424 / 2329354201875,
       1122957568 / 11765625) := by
    rw [hS, hV, hU]
    unfold taJacobian taJacobianGen
    rw [charPoly4Coeffs_taShape]
    unfold templatingRate templatingRateDeriv TwoStrainTAParams.toSingle2
      table1TwoStrain table1Strain2
    dsimp only []
    refine Prod.ext (by norm_num) (Prod.ext (by norm_num) (Prod.ext (by norm_num) (by norm_num)))
  apply taJacobian_hurwitz_of_rh <;> rw [hcp] <;> norm_num

private lemma table1_strain1_hopf_trace_pos :
    0 < Matrix.trace (taJacobian table1Strain1Hopf
      (taEndemicV table1Strain1Hopf)
      (taSubunitThreshold table1Strain1)
      (taEndemicU table1Strain1Hopf)) := by
  have hS : taSubunitThreshold table1Strain1 = 43681 / 750 := by
    unfold taSubunitThreshold table1Strain1; norm_num
  have hV : taEndemicV table1Strain1Hopf = 960320654761 / 11110202555 := by
    unfold taEndemicV taSubunitThreshold templatingRate table1Strain1Hopf table1Strain1
    norm_num
  have hU : taEndemicU table1Strain1Hopf = 1021307188889317 / 2422024156990 := by
    unfold taEndemicU taEndemicV taSubunitThreshold templatingRate table1Strain1Hopf table1Strain1
    norm_num
  rw [hS, hV, hU]
  unfold taJacobian taJacobianGen templatingRate templatingRateDeriv table1Strain1Hopf table1Strain1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val]
  norm_num

/-- **Suite 5 (`Sect. 3.2-3.3`, Proposition 3 `Equ19`-`Equ20`, Remark 1 `Par39` & Fig. 3-4)**:
    Proves exact equilibrium residuals and feasibility equivalence `Equ20` (and sandwich
    `S_- < S^* < S_+` when `Equ17` holds) for Proposition 3, the complete 3-regime trichotomy
    of Remark 1 ruling out co-stability under linear templating `f(S) = S`, our algebraic
    4th-order Routh-Hurwitz Hurwitz-stability theorem, and the **analytic proof of single-strain
    co-stability** at Table 1 Strain 1 & Strain 2 (`lambda = 1500`) plus Hopf destabilization
    (`trace > 0`) at `lambda = 3000`. -/
theorem solution_endemic_equilibrium_remark1_and_routh_hurwitz (p : SingleTAParams) :
    -- (a) Proposition 3 (Equ19-Equ20): exact residuals, feasibility & sandwich equivalence
    (p.s.τ * taSubunitThreshold p.s - p.s.β * p.s.x ^ 2 =
        p.s.μ * (p.s.μ + 2 * p.s.β * p.s.x) / p.s.β ∧
      0 < taEndemicV p ∧
      taRhsV p (taEndemicV p) (taSubunitThreshold p.s) = 0 ∧
      taRhsS p.s (taEndemicV p) (taSubunitThreshold p.s) (taEndemicU p) = 0 ∧
      taRhsU p.s (taEndemicU p) (taEndemicP p) = 0 ∧
      taRhsP p.s (taSubunitThreshold p.s) (taEndemicU p) (taEndemicP p) = 0 ∧
      (0 < taEndemicU p ↔
        p.s.δ * taSubunitThreshold p.s +
          (p.s.ω + p.s.δ) / p.s.ρ *
            (p.γ * taSubunitThreshold p.s / templatingRate p.s.K (taSubunitThreshold p.s)) <
          p.lam) ∧
      (0 < taEndemicU p → p.s.x * taEndemicU p < taEndemicP p) ∧
      ((p.s.ω + p.s.δ) / p.s.ρ + 2 * (p.s.δ / p.γ) * Real.sqrt (taSubProd p) < p.lam / p.γ →
        (0 < taEndemicU p ↔
          taSubSMinus p < taSubunitThreshold p.s ∧ taSubunitThreshold p.s < taSubSPlus p))) ∧
    -- (b) Remark 1 (Par39): linear templating f(S) = S forbids simultaneous co-stability
    ((linearSubS p < 0 ↔ p.lam / p.γ < (p.s.ω + p.s.δ) / p.s.ρ) ∧
      (0 < linearSubS p →
        (IsHurwitz (taJacobianGen p (linearSubS p) 1 ((p.s.ω + p.s.δ) / p.s.ρ) (linearSubS p) 0) ↔
          linearSubS p < taSubunitThreshold p.s)) ∧
      ((p.s.ω + p.s.δ) / p.s.ρ < linearEndemicV p ↔ taSubunitThreshold p.s < linearSubS p)) ∧
    -- (c) General 4th-order Routh-Hurwitz Hurwitz-stability theorem
    (∀ J : Matrix (Fin 4) (Fin 4) ℝ,
      0 < (charPoly4Coeffs J).1 → 0 < (charPoly4Coeffs J).2.1 →
      0 < (charPoly4Coeffs J).2.2.1 → 0 < (charPoly4Coeffs J).2.2.2 →
      0 < (charPoly4Coeffs J).1 * (charPoly4Coeffs J).2.1 * (charPoly4Coeffs J).2.2.1 -
        (charPoly4Coeffs J).2.2.1 ^ 2 - (charPoly4Coeffs J).1 ^ 2 * (charPoly4Coeffs J).2.2.2 →
      IsHurwitz J) ∧
    -- (d) Analytic single-strain co-stability on Table 1 (Strain 1 & Strain 2) & Hopf at lam=3000
    (IsHurwitz (taJacobian table1TwoStrain.toSingle1 (table1TwoStrain.lam / table1TwoStrain.γ) 0 0) ∧
      IsHurwitz (taJacobian table1TwoStrain.toSingle1
        (taEndemicV table1TwoStrain.toSingle1)
        (taSubunitThreshold table1Strain1)
        (taEndemicU table1TwoStrain.toSingle1)) ∧
      IsHurwitz (taJacobian table1TwoStrain.toSingle2
        (taEndemicV table1TwoStrain.toSingle2)
        (taSubunitThreshold table1Strain2)
        (taEndemicU table1TwoStrain.toSingle2)) ∧
      0 < Matrix.trace (taJacobian table1Strain1Hopf
        (taEndemicV table1Strain1Hopf)
        (taSubunitThreshold table1Strain1)
        (taEndemicU table1Strain1Hopf)) ∧
      ¬ IsHurwitz (taJacobian table1Strain1Hopf
        (taEndemicV table1Strain1Hopf)
        (taSubunitThreshold table1Strain1)
        (taEndemicU table1Strain1Hopf))) := by
  have hSs_pos : 0 < taSubunitThreshold p.s := by
    unfold taSubunitThreshold
    exact div_pos (sq_pos_of_pos (by nlinarith [p.s.hμ, p.s.hβ, p.s.hx])) (mul_pos p.s.hβ p.s.hτ)
  have hfSs_pos : 0 < templatingRate p.s.K (taSubunitThreshold p.s) :=
    div_pos (sq_pos_of_pos hSs_pos) (add_pos p.s.hK hSs_pos)
  have hdenV_pos : 0 < p.γ + p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s) :=
    add_pos p.hγ (mul_pos p.s.hρ hfSs_pos)
  have htauSs : p.s.τ * taSubunitThreshold p.s - p.s.β * p.s.x ^ 2 =
      p.s.μ * (p.s.μ + 2 * p.s.β * p.s.x) / p.s.β := by
    unfold taSubunitThreshold
    have hβ : p.s.β ≠ 0 := ne_of_gt p.s.hβ
    have hτ : p.s.τ ≠ 0 := ne_of_gt p.s.hτ
    field_simp
    ring
  have htauSs_pos : 0 < p.s.τ * taSubunitThreshold p.s - p.s.β * p.s.x ^ 2 := by
    rw [htauSs]
    exact div_pos (mul_pos p.s.hμ (by nlinarith [p.s.hμ, p.s.hβ, p.s.hx])) p.s.hβ
  have hV_pos : 0 < taEndemicV p := by
    unfold taEndemicV
    exact div_pos (add_pos p.hlam (mul_pos p.s.hω hSs_pos)) hdenV_pos
  have hU_iff : 0 < taEndemicU p ↔
      p.s.δ * taSubunitThreshold p.s +
        (p.s.ω + p.s.δ) / p.s.ρ *
          (p.γ * taSubunitThreshold p.s / templatingRate p.s.K (taSubunitThreshold p.s)) < p.lam := by
    unfold taEndemicU taEndemicV
    dsimp only []
    rw [div_pos_iff_of_pos_right htauSs_pos]
    have hden_ne : p.γ + p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s) ≠ 0 := ne_of_gt hdenV_pos
    have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
    have hfne : templatingRate p.s.K (taSubunitThreshold p.s) ≠ 0 := ne_of_gt hfSs_pos
    have hnum_id : p.s.ρ * ((p.lam + p.s.ω * taSubunitThreshold p.s) /
          (p.γ + p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s))) *
          templatingRate p.s.K (taSubunitThreshold p.s) -
          (p.s.ω + p.s.δ) * taSubunitThreshold p.s =
        p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s) /
          (p.γ + p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s)) *
          (p.lam - (p.s.δ * taSubunitThreshold p.s + (p.s.ω + p.s.δ) / p.s.ρ *
            (p.γ * taSubunitThreshold p.s / templatingRate p.s.K (taSubunitThreshold p.s)))) := by
      field_simp
      ring
    rw [hnum_id]
    have hpre : 0 < p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s) /
        (p.γ + p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s)) :=
      div_pos (mul_pos p.s.hρ hfSs_pos) hdenV_pos
    rw [mul_pos_iff_of_pos_left hpre]
    constructor <;> intro h <;> linarith
  refine ⟨⟨htauSs, hV_pos, ?_, ?_, ?_, ?_, hU_iff, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold taRhsV taRhsVGen taEndemicV
    dsimp only []
    have hd : p.γ + p.s.ρ * templatingRate p.s.K (taSubunitThreshold p.s) ≠ 0 := ne_of_gt hdenV_pos
    field_simp
    ring
  · unfold taRhsS taRhsSGen taEndemicU
    dsimp only []
    set D : ℝ := p.s.τ * taSubunitThreshold p.s - p.s.β * p.s.x ^ 2
    have hD : D ≠ 0 := ne_of_gt htauSs_pos
    set N : ℝ := p.s.ρ * taEndemicV p * templatingRate p.s.K (taSubunitThreshold p.s) -
        (p.s.ω + p.s.δ) * taSubunitThreshold p.s
    have hstep : p.s.ρ * taEndemicV p * templatingRate p.s.K (taSubunitThreshold p.s) -
        p.s.ω * taSubunitThreshold p.s - p.s.δ * taSubunitThreshold p.s -
        p.s.τ * taSubunitThreshold p.s * (N / D) + p.s.β * p.s.x ^ 2 * (N / D) =
        N - D * (N / D) := by dsimp [N, D]; ring
    rw [hstep, mul_div_cancel₀ _ hD, sub_self]
  · unfold taRhsU taEndemicP
    have hβ : p.s.β ≠ 0 := ne_of_gt p.s.hβ
    field_simp
    ring
  · unfold taRhsP taEndemicP
    calc
      p.s.τ * taSubunitThreshold p.s * taEndemicU p -
          p.s.μ * ((p.s.μ + 2 * p.s.β * p.s.x) / p.s.β * taEndemicU p) -
          p.s.β * p.s.x ^ 2 * taEndemicU p
          = ((p.s.τ * taSubunitThreshold p.s - p.s.β * p.s.x ^ 2) -
              p.s.μ * (p.s.μ + 2 * p.s.β * p.s.x) / p.s.β) * taEndemicU p := by ring
      _ = 0 := by rw [htauSs]; ring
  · intro hU
    unfold taEndemicP
    have hcoeff : p.s.x < (p.s.μ + 2 * p.s.β * p.s.x) / p.s.β := by
      rw [lt_div_iff₀ p.s.hβ]
      nlinarith [p.s.hμ, p.s.hβ, p.s.hx]
    exact mul_lt_mul_of_pos_right hcoeff hU
  · intro hEqu17
    rw [hU_iff]
    have hsol4 := (solution_subunits_only_bifurcation_and_prop2_erratum p).1 hEqu17
    have hSm_lt_Sp : taSubSMinus p < taSubSPlus p := lt_trans hsol4.2.1 hsol4.2.2.1
    have hsum : taSubSMinus p + taSubSPlus p = 2 * taSubHalfSum p := by
      unfold taSubSMinus taSubSPlus; ring
    have hprod : taSubSMinus p * taSubSPlus p = taSubProd p := by
      have hc_pos : 0 < taSubProd p := by
        unfold taSubProd
        exact mul_pos (mul_pos (div_pos (add_pos p.s.hω p.s.hδ) p.s.hρ) (div_pos p.hγ p.s.hδ)) p.s.hK
      have hdisc_nn : 0 ≤ taSubHalfSum p ^ 2 - taSubProd p := by
        have h1 : Real.sqrt (taSubProd p) < taSubHalfSum p := by
          unfold taSubHalfSum
          have hmul : (p.γ / p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ +
              2 * (p.s.δ / p.γ) * Real.sqrt (taSubProd p)) < (p.γ / p.s.δ) * (p.lam / p.γ) :=
            mul_lt_mul_of_pos_left hEqu17 (div_pos p.hγ p.s.hδ)
          have hγne : p.γ ≠ 0 := ne_of_gt p.hγ
          have hδne : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
          have hlhs : (p.γ / p.s.δ) * ((p.s.ω + p.s.δ) / p.s.ρ +
              2 * (p.s.δ / p.γ) * Real.sqrt (taSubProd p)) =
              (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) + 2 * Real.sqrt (taSubProd p) := by
            field_simp
          have hrhs : (p.γ / p.s.δ) * (p.lam / p.γ) = p.lam / p.s.δ := by
            field_simp
          linarith only [hmul, hlhs, hrhs]
        have hsq : Real.sqrt (taSubProd p) ^ 2 = taSubProd p := Real.sq_sqrt (le_of_lt hc_pos)
        nlinarith [Real.sqrt_nonneg (taSubProd p)]
      unfold taSubSMinus taSubSPlus
      nlinarith [Real.sq_sqrt hdisc_nn]
    have hquad_neg_iff : taSubunitThreshold p.s ^ 2 - 2 * taSubHalfSum p * taSubunitThreshold p.s +
        taSubProd p < 0 ↔
        taSubSMinus p < taSubunitThreshold p.s ∧ taSubunitThreshold p.s < taSubSPlus p := by
      have hfac : taSubunitThreshold p.s ^ 2 - 2 * taSubHalfSum p * taSubunitThreshold p.s +
          taSubProd p =
          (taSubunitThreshold p.s - taSubSMinus p) * (taSubunitThreshold p.s - taSubSPlus p) := by
        nlinarith [hsum, hprod]
      rw [hfac, mul_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
      · rintro ⟨h1, h2⟩
        left
        exact ⟨by linarith, by linarith⟩
    rw [← hquad_neg_iff]
    unfold taSubHalfSum taSubProd templatingRate
    have hSs_ne : taSubunitThreshold p.s ≠ 0 := ne_of_gt hSs_pos
    have hKS : p.s.K + taSubunitThreshold p.s ≠ 0 := ne_of_gt (add_pos p.s.hK hSs_pos)
    have hδne : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
    have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
    have hid : p.s.δ * (taSubunitThreshold p.s ^ 2 - 2 * ((1 / 2 : ℝ) * (p.lam / p.s.δ -
          (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ))) * taSubunitThreshold p.s +
        (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) =
        taSubunitThreshold p.s * (p.s.δ * taSubunitThreshold p.s +
          (p.s.ω + p.s.δ) / p.s.ρ *
            (p.γ * taSubunitThreshold p.s / (taSubunitThreshold p.s ^ 2 / (p.s.K + taSubunitThreshold p.s))) -
          p.lam) := by
      field_simp
      ring
    constructor
    · intro hlt
      have hneg : p.s.δ * (taSubunitThreshold p.s ^ 2 - 2 * ((1 / 2 : ℝ) * (p.lam / p.s.δ -
            (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ))) * taSubunitThreshold p.s +
          (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K) < 0 := by
        rw [hid]
        exact mul_neg_of_pos_of_neg hSs_pos (by linarith)
      by_contra hge
      push Not at hge
      have hnn := mul_nonneg (le_of_lt p.s.hδ) hge
      linarith only [hneg, hnn]
    · intro hneg
      have h1 : taSubunitThreshold p.s * (p.s.δ * taSubunitThreshold p.s +
          (p.s.ω + p.s.δ) / p.s.ρ *
            (p.γ * taSubunitThreshold p.s / (taSubunitThreshold p.s ^ 2 / (p.s.K + taSubunitThreshold p.s))) -
          p.lam) < 0 := by
        rw [← hid]
        exact mul_neg_of_pos_of_neg p.s.hδ hneg
      by_contra hge
      push Not at hge
      have hge' : 0 ≤ p.s.δ * taSubunitThreshold p.s +
          (p.s.ω + p.s.δ) / p.s.ρ *
            (p.γ * taSubunitThreshold p.s / (taSubunitThreshold p.s ^ 2 / (p.s.K + taSubunitThreshold p.s))) -
          p.lam := by linarith only [hge]
      have hnn := mul_nonneg (le_of_lt hSs_pos) hge'
      linarith only [h1, hnn]
  · -- (b) Remark 1 (linear templating f(S) = S)
    refine ⟨?_, ?_, ?_⟩
    · unfold linearSubS
      have hδne : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
      have hγne : p.γ ≠ 0 := ne_of_gt p.hγ
      have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
      constructor
      · intro h
        have hmul : p.s.δ / p.γ * (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ)) < 0 :=
          mul_neg_of_pos_of_neg (div_pos p.s.hδ p.hγ) h
        have hid : p.s.δ / p.γ * (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ)) =
            p.lam / p.γ - (p.s.ω + p.s.δ) / p.s.ρ := by
          field_simp
        linarith only [hmul, hid]
      · intro h
        have hmul : p.γ / p.s.δ * (p.lam / p.γ - (p.s.ω + p.s.δ) / p.s.ρ) < 0 :=
          mul_neg_of_pos_of_neg (div_pos p.hγ p.s.hδ) (by linarith only [h])
        have hid : p.γ / p.s.δ * (p.lam / p.γ - (p.s.ω + p.s.δ) / p.s.ρ) =
            p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) := by
          field_simp
        linarith only [hmul, hid]
    · intro hShat_pos
      set J := taJacobianGen p (linearSubS p) 1 ((p.s.ω + p.s.δ) / p.s.ρ) (linearSubS p) 0
      have hfact : ∀ z : ℂ,
          Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map (Complex.ofReal : ℝ → ℂ)) =
            (z ^ 2 - ((-(p.γ + p.s.ρ * linearSubS p) : ℝ) : ℂ) * z +
              ((p.s.ρ * p.s.δ * linearSubS p : ℝ) : ℂ)) *
            (z ^ 2 - ((-(2 * (p.s.μ + p.s.β * p.s.x)) : ℝ) : ℂ) * z +
              (((p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * linearSubS p : ℝ) : ℂ)) := by
        intro z
        have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
        dsimp [J]
        unfold taJacobianGen
        simp only [det_fin_four, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.map_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.isValue, Matrix.cons_val]
        norm_num
        push_cast
        have hρC : (p.s.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρne
        field_simp [hρC]
        ring
      have hiff_roots : IsHurwitz J ↔
          (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            J.map (Complex.ofReal : ℝ → ℂ)) = 0 → z.re < 0) := by
        constructor
        · intro hH z hdet
          obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          have heig : J.map (Complex.ofReal : ℝ → ℂ) *ᵥ v = z • v := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
            exact (sub_eq_zero.mp hvmul).symm
          exact hH z v hv0 heig
        · intro hall lam z hz heig
          exact hall lam (det_sub_eq_zero_of_eigenpair J lam z hz heig)
      rw [hiff_roots]
      have hsplit : (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            J.map (Complex.ofReal : ℝ → ℂ)) = 0 → z.re < 0) ↔
          (∀ z : ℂ, z ^ 2 - ((-(p.γ + p.s.ρ * linearSubS p) : ℝ) : ℂ) * z +
              ((p.s.ρ * p.s.δ * linearSubS p : ℝ) : ℂ) = 0 → z.re < 0) ∧
          (∀ z : ℂ, z ^ 2 - ((-(2 * (p.s.μ + p.s.β * p.s.x)) : ℝ) : ℂ) * z +
              (((p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * linearSubS p : ℝ) : ℂ) = 0 → z.re < 0) := by
        constructor
        · intro h
          refine ⟨fun z hz => h z ?_, fun z hz => h z ?_⟩
          · rw [hfact, hz, zero_mul]
          · rw [hfact, hz, mul_zero]
        · rintro ⟨hA, hB⟩ z hdet
          rw [hfact] at hdet
          rcases mul_eq_zero.mp hdet with h1 | h2
          · exact hA z h1
          · exact hB z h2
      rw [hsplit, quadratic_hurwitz_iff, quadratic_hurwitz_iff]
      have h1 : -(p.γ + p.s.ρ * linearSubS p) < 0 := by nlinarith [p.hγ, p.s.hρ]
      have h2 : 0 < p.s.ρ * p.s.δ * linearSubS p := mul_pos (mul_pos p.s.hρ p.s.hδ) hShat_pos
      have h3 : -(2 * (p.s.μ + p.s.β * p.s.x)) < 0 := by nlinarith [p.s.hμ, p.s.hβ, p.s.hx]
      have h4 : 0 < (p.s.μ + p.s.β * p.s.x) ^ 2 - p.s.β * p.s.τ * linearSubS p ↔
          linearSubS p < taSubunitThreshold p.s := by
        unfold taSubunitThreshold
        rw [lt_div_iff₀ (mul_pos p.s.hβ p.s.hτ)]
        constructor <;> intro h <;> linarith
      rw [h4]
      tauto
    · unfold linearEndemicV linearSubS
      dsimp only []
      have hd1 : 0 < p.γ + p.s.ρ * taSubunitThreshold p.s := add_pos p.hγ (mul_pos p.s.hρ hSs_pos)
      have hρne : p.s.ρ ≠ 0 := ne_of_gt p.s.hρ
      have hδne : p.s.δ ≠ 0 := ne_of_gt p.s.hδ
      have hd1ne : p.γ + p.s.ρ * taSubunitThreshold p.s ≠ 0 := ne_of_gt hd1
      have hdiff : (p.lam + p.s.ω * taSubunitThreshold p.s) / (p.γ + p.s.ρ * taSubunitThreshold p.s) -
            (p.s.ω + p.s.δ) / p.s.ρ =
          p.s.δ / (p.γ + p.s.ρ * taSubunitThreshold p.s) *
            (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) - taSubunitThreshold p.s) := by
        set D : ℝ := p.γ + p.s.ρ * taSubunitThreshold p.s
        have hD : D ≠ 0 := hd1ne
        have heq : (p.lam + p.s.ω * taSubunitThreshold p.s) / D - (p.s.ω + p.s.δ) / p.s.ρ =
            p.s.δ / D * (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) - taSubunitThreshold p.s) := by
          field_simp [hρne, hδne, hD]
          dsimp [D]
          ring
        exact heq
      have hpre : 0 < p.s.δ / (p.γ + p.s.ρ * taSubunitThreshold p.s) := div_pos p.s.hδ hd1
      constructor
      · intro h
        have hpos : 0 < (p.lam + p.s.ω * taSubunitThreshold p.s) /
            (p.γ + p.s.ρ * taSubunitThreshold p.s) - (p.s.ω + p.s.δ) / p.s.ρ := by linarith
        rw [hdiff, mul_pos_iff_of_pos_left hpre] at hpos
        linarith
      · intro h
        have hpos : 0 < p.s.δ / (p.γ + p.s.ρ * taSubunitThreshold p.s) *
            (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) - taSubunitThreshold p.s) :=
          mul_pos hpre (by linarith)
        rw [← hdiff] at hpos
        linarith
  · -- (c) General 4D Routh-Hurwitz
    intro J ha1 ha2 ha3 ha4 hD3
    exact isHurwitz_of_routh_hurwitz_4 J ha1 ha2 ha3 ha4 hD3
  · -- (d) Analytic Table 1 single-strain co-stability & Hopf destabilization at lam = 3000
    refine ⟨?_, table1_strain1_endemic_hurwitz, table1_strain2_endemic_hurwitz,
      table1_strain1_hopf_trace_pos, not_isHurwitz_of_trace_pos_4 _ table1_strain1_hopf_trace_pos⟩
    exact (solution_template_assistance_invariance_and_dfe table1TwoStrain.toSingle1).2.2.2.2.2.2.2.2.1

/-! ### Suite 6: Two-Strain Coexistence, Erratum 5b & Subunits-Only Erratum 2 + Interlacing Repair -/

/-- **Suite 6 (`Sect. 3.4`, System 10, `Equ21`-`Equ22`, `Par43`-`Par44`, Errata 2 & 5b)**:
    Proves positive invariance and mass dissipation of the 7-ODE System (10), universal
    coexistence existence for arbitrary distinct strains (`S_1^* != S_2^*`) once `lambda`
    exceeds an explicit threshold `Lambda_coex`, **Verbatim Erratum 5b** (`Par44` omitting
    `- beta_i x_i^2`), and **Verbatim Erratum 2** refuting `Par43`'s non-existence claim for
    subunits-only coexistence via an exact double-integer witness and Table 1 IVT bracket,
    paired with our **universal spectral-interlacing repair** proving every subunits-only
    coexistence equilibrium has a strictly positive real eigenvalue in `[min(b1, b2), max(b1, b2)]`. -/
theorem solution_twostrain_coexistence_and_subunits_erratum (p : TwoStrainTAParams) :
    -- (a) Positive invariance & total mass dissipation of System (10)
    (∀ S1 S2 : ℝ, 0 ≤ S1 → 0 ≤ S2 → 0 < twoRhsV p 0 S1 S2) ∧
    (∀ V S1 U1 P1 S2 U2 P2 : ℝ, 0 ≤ V → 0 ≤ S1 → 0 ≤ P1 → 0 ≤ S2 → 0 ≤ P2 →
      twoRhsV p V S1 S2 + taRhsS p.s1 V S1 U1 + taRhsP p.s1 S1 U1 P1 +
          taRhsS p.s2 V S2 U2 + taRhsP p.s2 S2 U2 P2 =
        p.lam - p.γ * V - p.s1.δ * S1 - p.s1.μ * P1 - p.s2.δ * S2 - p.s2.μ * P2 ∧
      twoRhsV p V S1 S2 + taRhsS p.s1 V S1 U1 + taRhsP p.s1 S1 U1 P1 +
          taRhsS p.s2 V S2 U2 + taRhsP p.s2 S2 U2 P2 ≤
        p.lam - min p.γ (min p.s1.δ (min p.s1.μ (min p.s2.δ p.s2.μ))) *
          (V + S1 + P1 + S2 + P2)) ∧
    -- (b) Exact two-strain coexistence equilibrium (Equ21) & feasibility (Equ22)
    (0 < twoCoexV p ∧
      twoRhsV p (twoCoexV p) (taSubunitThreshold p.s1) (taSubunitThreshold p.s2) = 0 ∧
      taRhsS p.s1 (twoCoexV p) (taSubunitThreshold p.s1) (twoCoexU1 p) = 0 ∧
      taRhsU p.s1 (twoCoexU1 p) (twoCoexP1 p) = 0 ∧
      taRhsP p.s1 (taSubunitThreshold p.s1) (twoCoexU1 p) (twoCoexP1 p) = 0 ∧
      taRhsS p.s2 (twoCoexV p) (taSubunitThreshold p.s2) (twoCoexU2 p) = 0 ∧
      taRhsU p.s2 (twoCoexU2 p) (twoCoexP2 p) = 0 ∧
      taRhsP p.s2 (taSubunitThreshold p.s2) (twoCoexU2 p) (twoCoexP2 p) = 0 ∧
      (0 < twoCoexU1 p ↔
        (p.s1.ω + p.s1.δ) / p.s1.ρ * (taSubunitThreshold p.s1 / twoCoexV p) <
          templatingRate p.s1.K (taSubunitThreshold p.s1)) ∧
      (0 < twoCoexU2 p ↔
        (p.s2.ω + p.s2.δ) / p.s2.ρ * (taSubunitThreshold p.s2 / twoCoexV p) <
          templatingRate p.s2.K (taSubunitThreshold p.s2))) ∧
    -- (c) Universal coexistence existence for ANY two strains once lambda > Lambda_coex (Par44)
    (∃ Λcoex : ℝ, 0 < Λcoex ∧ ∀ (lam : ℝ) (hlam : 0 < lam), Λcoex < lam →
      let q : TwoStrainTAParams := ⟨lam, p.γ, hlam, p.hγ, p.s1, p.s2⟩
      0 < twoCoexV q ∧ 0 < twoCoexU1 q ∧ 0 < twoCoexU2 q ∧
      p.s1.x * twoCoexU1 q < twoCoexP1 q ∧ p.s2.x * twoCoexU2 q < twoCoexP2 q) ∧
    -- (d) Verbatim Erratum 5b (Par44 omits -beta_i x_i^2 in tau_i S_i^*)
    (∀ s : StrainTAParams,
      s.τ * taSubunitThreshold s - s.β * s.x ^ 2 = s.μ * (s.μ + 2 * s.β * s.x) / s.β ∧
      s.τ * taSubunitThreshold s = s.μ * (s.μ + 2 * s.β * s.x) / s.β + s.β * s.x ^ 2 ∧
      s.τ * taSubunitThreshold s ≠ s.μ * (s.μ + 2 * s.β * s.x) / s.β) ∧
    -- (e) Verbatim Erratum 2 (Par43 refutation: double integer witness + Table 1 IVT two roots)
    (twoRhsV subCoexWitness 3 5 4 = 0 ∧ taRhsS subCoexWitness.s1 3 5 0 = 0 ∧
      taRhsS subCoexWitness.s2 3 4 0 = 0 ∧
      twoRhsV subCoexWitness 6 2 1 = 0 ∧ taRhsS subCoexWitness.s1 6 2 0 = 0 ∧
      taRhsS subCoexWitness.s2 6 1 0 = 0 ∧
      (∃ Vlow Vhigh : ℝ, 31 / 10 < Vlow ∧ Vlow < 20 ∧ 20 < Vhigh ∧ Vhigh < 599 / 2 ∧
        twoSubCoexCurve table1TwoStrain Vlow = 1500 ∧
        twoSubCoexCurve table1TwoStrain Vhigh = 1500)) ∧
    -- (f) Repaired Theorem for Par43 (Universal Spectral-Interlacing Instability):
    --     EVERY positive subunits-only coexistence equilibrium has a real eigenvalue > 0!
    (∀ g d1 d2 a1 a2 b1 b2 : ℝ,
      0 < g → 0 < d1 → 0 < d2 → 0 < a1 → 0 < a2 → 0 < b1 → 0 < b2 →
      (∃ Λ : ℝ, 0 < Λ ∧ min b1 b2 ≤ Λ ∧ Λ ≤ max b1 b2 ∧
        Matrix.det (subCoexBlock3 g d1 d2 a1 a2 b1 b2 - Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0) ∧
      ¬ IsHurwitz (subCoexBlock3 g d1 d2 a1 a2 b1 b2)) := by
  have hS1s : 0 < taSubunitThreshold p.s1 :=
    div_pos (sq_pos_of_pos (by nlinarith [p.s1.hμ, p.s1.hβ, p.s1.hx])) (mul_pos p.s1.hβ p.s1.hτ)
  have hS2s : 0 < taSubunitThreshold p.s2 :=
    div_pos (sq_pos_of_pos (by nlinarith [p.s2.hμ, p.s2.hβ, p.s2.hx])) (mul_pos p.s2.hβ p.s2.hτ)
  have hf1 : 0 < templatingRate p.s1.K (taSubunitThreshold p.s1) :=
    div_pos (sq_pos_of_pos hS1s) (add_pos p.s1.hK hS1s)
  have hf2 : 0 < templatingRate p.s2.K (taSubunitThreshold p.s2) :=
    div_pos (sq_pos_of_pos hS2s) (add_pos p.s2.hK hS2s)
  have hdenV : 0 < p.γ + p.s1.ρ * templatingRate p.s1.K (taSubunitThreshold p.s1) +
      p.s2.ρ * templatingRate p.s2.K (taSubunitThreshold p.s2) := by
    linarith [p.hγ, mul_pos p.s1.hρ hf1, mul_pos p.s2.hρ hf2]
  have htau_sub : ∀ s : StrainTAParams,
      s.τ * taSubunitThreshold s - s.β * s.x ^ 2 = s.μ * (s.μ + 2 * s.β * s.x) / s.β := by
    intro s
    unfold taSubunitThreshold
    have hβ : s.β ≠ 0 := ne_of_gt s.hβ
    have hτ : s.τ ≠ 0 := ne_of_gt s.hτ
    field_simp
    ring
  have htau1_pos : 0 < p.s1.τ * taSubunitThreshold p.s1 - p.s1.β * p.s1.x ^ 2 := by
    rw [htau_sub p.s1]
    exact div_pos (mul_pos p.s1.hμ (by nlinarith [p.s1.hμ, p.s1.hβ, p.s1.hx])) p.s1.hβ
  have htau2_pos : 0 < p.s2.τ * taSubunitThreshold p.s2 - p.s2.β * p.s2.x ^ 2 := by
    rw [htau_sub p.s2]
    exact div_pos (mul_pos p.s2.hμ (by nlinarith [p.s2.hμ, p.s2.hβ, p.s2.hx])) p.s2.hβ
  have hV_pos : 0 < twoCoexV p := by
    unfold twoCoexV
    dsimp only []
    exact div_pos (by linarith [p.hlam, mul_pos p.s1.hω hS1s, mul_pos p.s2.hω hS2s]) hdenV
  refine ⟨?_, ?_, ⟨hV_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro S1 S2 hS1 hS2
    unfold twoRhsV
    nlinarith [p.hlam, p.s1.hω, p.s2.hω]
  · intro V S1 U1 P1 S2 U2 P2 hV hS1 hP1 hS2 hP2
    unfold twoRhsV taRhsS taRhsSGen taRhsP
    have hsum : (p.lam - p.γ * V - p.s1.ρ * V * templatingRate p.s1.K S1 + p.s1.ω * S1 -
          p.s2.ρ * V * templatingRate p.s2.K S2 + p.s2.ω * S2) +
        (p.s1.ρ * V * templatingRate p.s1.K S1 - p.s1.ω * S1 - p.s1.δ * S1 -
          p.s1.τ * S1 * U1 + p.s1.β * p.s1.x ^ 2 * U1) +
        (p.s1.τ * S1 * U1 - p.s1.μ * P1 - p.s1.β * p.s1.x ^ 2 * U1) +
        (p.s2.ρ * V * templatingRate p.s2.K S2 - p.s2.ω * S2 - p.s2.δ * S2 -
          p.s2.τ * S2 * U2 + p.s2.β * p.s2.x ^ 2 * U2) +
        (p.s2.τ * S2 * U2 - p.s2.μ * P2 - p.s2.β * p.s2.x ^ 2 * U2) =
        p.lam - p.γ * V - p.s1.δ * S1 - p.s1.μ * P1 - p.s2.δ * S2 - p.s2.μ * P2 := by ring
    refine ⟨hsum, ?_⟩
    rw [hsum]
    set ε := min p.γ (min p.s1.δ (min p.s1.μ (min p.s2.δ p.s2.μ)))
    have h1 : ε ≤ p.γ := min_le_left _ _
    have h2 : ε ≤ p.s1.δ := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : ε ≤ p.s1.μ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h4 : ε ≤ p.s2.δ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h5 : ε ≤ p.s2.μ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    nlinarith
  · unfold twoRhsV twoCoexV
    dsimp only []
    have hd : p.γ + p.s1.ρ * templatingRate p.s1.K (taSubunitThreshold p.s1) +
        p.s2.ρ * templatingRate p.s2.K (taSubunitThreshold p.s2) ≠ 0 := ne_of_gt hdenV
    field_simp
    ring
  · unfold taRhsS taRhsSGen twoCoexU1
    dsimp only []
    set D : ℝ := p.s1.τ * taSubunitThreshold p.s1 - p.s1.β * p.s1.x ^ 2
    have hD : D ≠ 0 := ne_of_gt htau1_pos
    set N : ℝ := p.s1.ρ * twoCoexV p * templatingRate p.s1.K (taSubunitThreshold p.s1) -
        (p.s1.ω + p.s1.δ) * taSubunitThreshold p.s1
    have hstep : p.s1.ρ * twoCoexV p * templatingRate p.s1.K (taSubunitThreshold p.s1) -
        p.s1.ω * taSubunitThreshold p.s1 - p.s1.δ * taSubunitThreshold p.s1 -
        p.s1.τ * taSubunitThreshold p.s1 * (N / D) + p.s1.β * p.s1.x ^ 2 * (N / D) =
        N - D * (N / D) := by dsimp [N, D]; ring
    rw [hstep, mul_div_cancel₀ _ hD, sub_self]
  · unfold taRhsU twoCoexP1
    have hβ : p.s1.β ≠ 0 := ne_of_gt p.s1.hβ
    field_simp
    ring
  · unfold taRhsP twoCoexP1
    have h1 := htau_sub p.s1
    calc
      p.s1.τ * taSubunitThreshold p.s1 * twoCoexU1 p -
          p.s1.μ * ((p.s1.μ + 2 * p.s1.β * p.s1.x) / p.s1.β * twoCoexU1 p) -
          p.s1.β * p.s1.x ^ 2 * twoCoexU1 p
          = ((p.s1.τ * taSubunitThreshold p.s1 - p.s1.β * p.s1.x ^ 2) -
              p.s1.μ * (p.s1.μ + 2 * p.s1.β * p.s1.x) / p.s1.β) * twoCoexU1 p := by ring
      _ = 0 := by rw [h1]; ring
  · unfold taRhsS taRhsSGen twoCoexU2
    dsimp only []
    set D : ℝ := p.s2.τ * taSubunitThreshold p.s2 - p.s2.β * p.s2.x ^ 2
    have hD : D ≠ 0 := ne_of_gt htau2_pos
    set N : ℝ := p.s2.ρ * twoCoexV p * templatingRate p.s2.K (taSubunitThreshold p.s2) -
        (p.s2.ω + p.s2.δ) * taSubunitThreshold p.s2
    have hstep : p.s2.ρ * twoCoexV p * templatingRate p.s2.K (taSubunitThreshold p.s2) -
        p.s2.ω * taSubunitThreshold p.s2 - p.s2.δ * taSubunitThreshold p.s2 -
        p.s2.τ * taSubunitThreshold p.s2 * (N / D) + p.s2.β * p.s2.x ^ 2 * (N / D) =
        N - D * (N / D) := by dsimp [N, D]; ring
    rw [hstep, mul_div_cancel₀ _ hD, sub_self]
  · unfold taRhsU twoCoexP2
    have hβ : p.s2.β ≠ 0 := ne_of_gt p.s2.hβ
    field_simp
    ring
  · unfold taRhsP twoCoexP2
    have h2 := htau_sub p.s2
    calc
      p.s2.τ * taSubunitThreshold p.s2 * twoCoexU2 p -
          p.s2.μ * ((p.s2.μ + 2 * p.s2.β * p.s2.x) / p.s2.β * twoCoexU2 p) -
          p.s2.β * p.s2.x ^ 2 * twoCoexU2 p
          = ((p.s2.τ * taSubunitThreshold p.s2 - p.s2.β * p.s2.x ^ 2) -
              p.s2.μ * (p.s2.μ + 2 * p.s2.β * p.s2.x) / p.s2.β) * twoCoexU2 p := by ring
      _ = 0 := by rw [h2]; ring
  · unfold twoCoexU1
    dsimp only []
    rw [div_pos_iff_of_pos_right htau1_pos]
    have hρV : 0 < p.s1.ρ * twoCoexV p := mul_pos p.s1.hρ hV_pos
    have hρne : p.s1.ρ ≠ 0 := ne_of_gt p.s1.hρ
    have hVne : twoCoexV p ≠ 0 := ne_of_gt hV_pos
    constructor
    · intro h
      have hmul : (p.s1.ρ * twoCoexV p) *
            ((p.s1.ω + p.s1.δ) / p.s1.ρ * (taSubunitThreshold p.s1 / twoCoexV p)) <
          (p.s1.ρ * twoCoexV p) * templatingRate p.s1.K (taSubunitThreshold p.s1) := by
        have hid : (p.s1.ρ * twoCoexV p) *
            ((p.s1.ω + p.s1.δ) / p.s1.ρ * (taSubunitThreshold p.s1 / twoCoexV p)) =
            (p.s1.ω + p.s1.δ) * taSubunitThreshold p.s1 := by field_simp
        rw [hid]; linarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt hρV)
    · intro h
      have hmul := mul_lt_mul_of_pos_left h hρV
      have hid : (p.s1.ρ * twoCoexV p) *
          ((p.s1.ω + p.s1.δ) / p.s1.ρ * (taSubunitThreshold p.s1 / twoCoexV p)) =
          (p.s1.ω + p.s1.δ) * taSubunitThreshold p.s1 := by field_simp
      rw [hid] at hmul
      linarith
  · unfold twoCoexU2
    dsimp only []
    rw [div_pos_iff_of_pos_right htau2_pos]
    have hρV : 0 < p.s2.ρ * twoCoexV p := mul_pos p.s2.hρ hV_pos
    have hρne : p.s2.ρ ≠ 0 := ne_of_gt p.s2.hρ
    have hVne : twoCoexV p ≠ 0 := ne_of_gt hV_pos
    constructor
    · intro h
      have hmul : (p.s2.ρ * twoCoexV p) *
            ((p.s2.ω + p.s2.δ) / p.s2.ρ * (taSubunitThreshold p.s2 / twoCoexV p)) <
          (p.s2.ρ * twoCoexV p) * templatingRate p.s2.K (taSubunitThreshold p.s2) := by
        have hid : (p.s2.ρ * twoCoexV p) *
            ((p.s2.ω + p.s2.δ) / p.s2.ρ * (taSubunitThreshold p.s2 / twoCoexV p)) =
            (p.s2.ω + p.s2.δ) * taSubunitThreshold p.s2 := by field_simp
        rw [hid]; linarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt hρV)
    · intro h
      have hmul := mul_lt_mul_of_pos_left h hρV
      have hid : (p.s2.ρ * twoCoexV p) *
          ((p.s2.ω + p.s2.δ) / p.s2.ρ * (taSubunitThreshold p.s2 / twoCoexV p)) =
          (p.s2.ω + p.s2.δ) * taSubunitThreshold p.s2 := by field_simp
      rw [hid] at hmul
      linarith
  · -- (c) Universal coexistence existence for lam > Lambda_coex
    set Vreq1 : ℝ := (p.s1.ω + p.s1.δ) * taSubunitThreshold p.s1 /
      (p.s1.ρ * templatingRate p.s1.K (taSubunitThreshold p.s1))
    set Vreq2 : ℝ := (p.s2.ω + p.s2.δ) * taSubunitThreshold p.s2 /
      (p.s2.ρ * templatingRate p.s2.K (taSubunitThreshold p.s2))
    set D : ℝ := p.γ + p.s1.ρ * templatingRate p.s1.K (taSubunitThreshold p.s1) +
      p.s2.ρ * templatingRate p.s2.K (taSubunitThreshold p.s2)
    have hVr1 : 0 < Vreq1 := div_pos (mul_pos (add_pos p.s1.hω p.s1.hδ) hS1s) (mul_pos p.s1.hρ hf1)
    refine ⟨max Vreq1 Vreq2 * D, mul_pos (lt_of_lt_of_le hVr1 (le_max_left _ _)) hdenV, ?_⟩
    intro lam hlam hgt
    dsimp only []
    set q : TwoStrainTAParams := ⟨lam, p.γ, hlam, p.hγ, p.s1, p.s2⟩
    have hVq_pos : 0 < twoCoexV q := by
      unfold twoCoexV
      dsimp only [q]
      exact div_pos (by linarith [hlam, mul_pos p.s1.hω hS1s, mul_pos p.s2.hω hS2s]) hdenV
    have hVq_gt1 : Vreq1 < twoCoexV q := by
      unfold twoCoexV
      dsimp only [q]
      rw [lt_div_iff₀ hdenV]
      have h1 : Vreq1 * D ≤ max Vreq1 Vreq2 * D :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hdenV)
      linarith [mul_pos p.s1.hω hS1s, mul_pos p.s2.hω hS2s]
    have hVq_gt2 : Vreq2 < twoCoexV q := by
      unfold twoCoexV
      dsimp only [q]
      rw [lt_div_iff₀ hdenV]
      have h2 : Vreq2 * D ≤ max Vreq1 Vreq2 * D :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hdenV)
      linarith [mul_pos p.s1.hω hS1s, mul_pos p.s2.hω hS2s]
    have hU1q : 0 < twoCoexU1 q := by
      unfold twoCoexU1
      dsimp only [q]
      rw [div_pos_iff_of_pos_right htau1_pos]
      have hmul := (div_lt_iff₀ (mul_pos p.s1.hρ hf1)).mp hVq_gt1
      linarith
    have hU2q : 0 < twoCoexU2 q := by
      unfold twoCoexU2
      dsimp only [q]
      rw [div_pos_iff_of_pos_right htau2_pos]
      have hmul := (div_lt_iff₀ (mul_pos p.s2.hρ hf2)).mp hVq_gt2
      linarith
    have hP1q : p.s1.x * twoCoexU1 q < twoCoexP1 q := by
      unfold twoCoexP1
      dsimp only [q]
      have hcoeff : p.s1.x < (p.s1.μ + 2 * p.s1.β * p.s1.x) / p.s1.β := by
        rw [lt_div_iff₀ p.s1.hβ]
        nlinarith [p.s1.hμ, p.s1.hβ, p.s1.hx]
      exact mul_lt_mul_of_pos_right hcoeff hU1q
    have hP2q : p.s2.x * twoCoexU2 q < twoCoexP2 q := by
      unfold twoCoexP2
      dsimp only [q]
      have hcoeff : p.s2.x < (p.s2.μ + 2 * p.s2.β * p.s2.x) / p.s2.β := by
        rw [lt_div_iff₀ p.s2.hβ]
        nlinarith [p.s2.hμ, p.s2.hβ, p.s2.hx]
      exact mul_lt_mul_of_pos_right hcoeff hU2q
    exact ⟨hVq_pos, hU1q, hU2q, hP1q, hP2q⟩
  · -- (d) Verbatim Erratum 5b
    intro s
    have h1 := htau_sub s
    have h2 : s.τ * taSubunitThreshold s = s.μ * (s.μ + 2 * s.β * s.x) / s.β + s.β * s.x ^ 2 := by
      linarith
    have hbx : 0 < s.β * s.x ^ 2 := mul_pos s.hβ (sq_pos_of_pos s.hx)
    exact ⟨h1, h2, by linarith⟩
  · -- (e) Verbatim Erratum 2 (double integer witness + Table 1 IVT two roots)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold twoRhsV templatingRate subCoexWitness; norm_num
    · unfold taRhsS taRhsSGen templatingRate subCoexWitness; norm_num
    · unfold taRhsS taRhsSGen templatingRate subCoexWitness; norm_num
    · unfold twoRhsV templatingRate subCoexWitness; norm_num
    · unfold taRhsS taRhsSGen templatingRate subCoexWitness; norm_num
    · unfold taRhsS taRhsSGen templatingRate subCoexWitness; norm_num
    · have hcont : ContinuousOn (twoSubCoexCurve table1TwoStrain) (Set.Icc (31 / 10 : ℝ) (599 / 2)) := by
        unfold twoSubCoexCurve table1TwoStrain table1Strain1 table1Strain2
        refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
        · exact continuousOn_const.mul continuousOn_id
        · refine continuousOn_const.mul (continuousOn_const.div ?_ fun x hx => ?_)
          · exact (continuousOn_const.mul continuousOn_id).sub continuousOn_const
          · have : (31 / 10 : ℝ) ≤ x := hx.1
            norm_num at this ⊢
            linarith
        · refine continuousOn_const.mul (continuousOn_const.div ?_ fun x hx => ?_)
          · exact (continuousOn_const.mul continuousOn_id).sub continuousOn_const
          · have : (31 / 10 : ℝ) ≤ x := hx.1
            norm_num at this ⊢
            linarith
      have hg31 : (1500 : ℝ) < twoSubCoexCurve table1TwoStrain (31 / 10) := by
        unfold twoSubCoexCurve table1TwoStrain table1Strain1 table1Strain2
        norm_num
      have hg20 : twoSubCoexCurve table1TwoStrain 20 < 1500 := by
        unfold twoSubCoexCurve table1TwoStrain table1Strain1 table1Strain2
        norm_num
      have hg299 : (1500 : ℝ) < twoSubCoexCurve table1TwoStrain (599 / 2) := by
        unfold twoSubCoexCurve table1TwoStrain table1Strain1 table1Strain2
        norm_num
      have hcont1 : ContinuousOn (twoSubCoexCurve table1TwoStrain) (Set.Icc (31 / 10 : ℝ) 20) :=
        hcont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
      have hcont2 : ContinuousOn (twoSubCoexCurve table1TwoStrain) (Set.Icc (20 : ℝ) (599 / 2)) :=
        hcont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
      have hmem1 : (1500 : ℝ) ∈ Set.Icc (twoSubCoexCurve table1TwoStrain 20)
          (twoSubCoexCurve table1TwoStrain (31 / 10)) := ⟨le_of_lt hg20, le_of_lt hg31⟩
      have hmem2 : (1500 : ℝ) ∈ Set.Icc (twoSubCoexCurve table1TwoStrain 20)
          (twoSubCoexCurve table1TwoStrain (599 / 2)) := ⟨le_of_lt hg20, le_of_lt hg299⟩
      obtain ⟨Vlow, hVlow_mem, hVlow_eq⟩ :=
        intermediate_value_Icc' (by norm_num : (31 / 10 : ℝ) ≤ 20) hcont1 hmem1
      obtain ⟨Vhigh, hVhigh_mem, hVhigh_eq⟩ :=
        intermediate_value_Icc (by norm_num : (20 : ℝ) ≤ 599 / 2) hcont2 hmem2
      have hVlow_gt : 31 / 10 < Vlow := lt_of_le_of_ne hVlow_mem.1 (by
        intro heq; rw [← heq] at hVlow_eq; linarith)
      have hVlow_lt : Vlow < 20 := lt_of_le_of_ne hVlow_mem.2 (by
        intro heq; rw [heq] at hVlow_eq; linarith)
      have hVhigh_gt : 20 < Vhigh := lt_of_le_of_ne hVhigh_mem.1 (by
        intro heq; rw [← heq] at hVhigh_eq; linarith)
      have hVhigh_lt : Vhigh < 599 / 2 := lt_of_le_of_ne hVhigh_mem.2 (by
        intro heq; rw [heq] at hVhigh_eq; linarith)
      exact ⟨Vlow, Vhigh, hVlow_gt, hVlow_lt, hVhigh_gt, hVhigh_lt, hVlow_eq, hVhigh_eq⟩
  · -- (f) Universal spectral-interlacing instability of every subunits-only coexistence equilibrium
    intro g d1 d2 a1 a2 b1 b2 hg hd1 hd2 ha1 ha2 hb1 hb2
    set M := subCoexBlock3 g d1 d2 a1 a2 b1 b2
    set poly : ℝ → ℝ := fun Λ => Matrix.det (M - Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    have hpoly_formula : ∀ Λ : ℝ,
        poly Λ = (-g - a1 - a2 - Λ) * (b1 - Λ) * (b2 - Λ) +
          a1 * (d1 + b1) * (b2 - Λ) + a2 * (d2 + b2) * (b1 - Λ) := by
      intro Λ
      dsimp [poly, M]
      simp [Matrix.det_fin_three, subCoexBlock3]
      ring
    have hpb1 : poly b1 = a1 * (d1 + b1) * (b2 - b1) := by
      rw [hpoly_formula]; ring
    have hpb2 : poly b2 = a2 * (d2 + b2) * (b1 - b2) := by
      rw [hpoly_formula]; ring
    have hex_eig : ∃ Λ : ℝ, 0 < Λ ∧ min b1 b2 ≤ Λ ∧ Λ ≤ max b1 b2 ∧ poly Λ = 0 := by
      have hcont : Continuous poly := by
        have heq : poly = fun Λ => (-g - a1 - a2 - Λ) * (b1 - Λ) * (b2 - Λ) +
            a1 * (d1 + b1) * (b2 - Λ) + a2 * (d2 + b2) * (b1 - Λ) := funext hpoly_formula
        rw [heq]
        continuity
      rcases lt_trichotomy b1 b2 with hlt | heq | hgt
      · have hp1 : 0 < poly b1 := by rw [hpb1]; nlinarith [mul_pos ha1 (add_pos hd1 hb1)]
        have hp2 : poly b2 < 0 := by rw [hpb2]; nlinarith [mul_pos ha2 (add_pos hd2 hb2)]
        have hmem : (0 : ℝ) ∈ Set.Icc (poly b2) (poly b1) := ⟨le_of_lt hp2, le_of_lt hp1⟩
        obtain ⟨Λ, hΛmem, hΛ0⟩ := intermediate_value_Icc' (le_of_lt hlt) hcont.continuousOn hmem
        refine ⟨Λ, lt_of_lt_of_le hb1 hΛmem.1, ?_, ?_, hΛ0⟩
        · rw [min_eq_left (le_of_lt hlt)]; exact hΛmem.1
        · rw [max_eq_right (le_of_lt hlt)]; exact hΛmem.2
      · refine ⟨b1, hb1, by rw [heq, min_self], by rw [heq, max_self], ?_⟩
        rw [hpb1, heq]; ring
      · have hp2 : 0 < poly b2 := by rw [hpb2]; nlinarith [mul_pos ha2 (add_pos hd2 hb2)]
        have hp1 : poly b1 < 0 := by rw [hpb1]; nlinarith [mul_pos ha1 (add_pos hd1 hb1)]
        have hmem : (0 : ℝ) ∈ Set.Icc (poly b1) (poly b2) := ⟨le_of_lt hp1, le_of_lt hp2⟩
        obtain ⟨Λ, hΛmem, hΛ0⟩ := intermediate_value_Icc' (le_of_lt hgt) hcont.continuousOn hmem
        refine ⟨Λ, lt_of_lt_of_le hb2 hΛmem.1, ?_, ?_, hΛ0⟩
        · rw [min_eq_right (le_of_lt hgt)]; exact hΛmem.1
        · rw [max_eq_left (le_of_lt hgt)]; exact hΛmem.2
    refine ⟨hex_eig, ?_⟩
    intro hH
    rcases hex_eig with ⟨Λ, hΛpos, _, _, hΛ0⟩
    have hdetC : Matrix.det ((Λ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        M.map (Complex.ofReal : ℝ → ℂ)) = 0 := by
      have hneg : Matrix.det (Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M) = 0 := by
        have h1 : Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M = -(M - Λ • 1) := by abel
        change (M - Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 at hΛ0
        rw [h1, Matrix.det_neg, hΛ0, mul_zero]
      have hmap : (Λ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M.map (Complex.ofReal : ℝ → ℂ) =
          Complex.ofRealHom.mapMatrix (Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          RingHom.mapMatrix_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
        split_ifs <;> simp
      rw [hmap, ← RingHom.map_det Complex.ofRealHom, hneg, map_zero]
    obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
    have heig : M.map (Complex.ofReal : ℝ → ℂ) *ᵥ v = (Λ : ℂ) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
      exact (sub_eq_zero.mp hvmul).symm
    have hre := hH (Λ : ℂ) v hv0 heig
    rw [Complex.ofReal_re] at hre
    linarith

/-! ### Suite 7: Complete Analytic Proof of 4-Way Co-Stability & Table 1 Verification -/

/-- Exact block-triangular factorization of the `7 x 7` Jacobian of System (10) when Strain 2
    is absent (`S_2 = U_2 = 0`): `IsHurwitz J_4(Strain 1) -> IsHurwitz J_7`. -/
private lemma twoJacobian_strain1Only_hurwitz (p : TwoStrainTAParams) (V S1 U1 : ℝ)
    (h4 : IsHurwitz (taJacobian p.toSingle1 V S1 U1)) :
    IsHurwitz (twoJacobian p V S1 U1 0 0) := by
  intro lam z hz heig
  set z2 : Fin 3 → ℂ := ![z 4, z 5, z 6]
  by_cases hz2 : z2 = 0
  · have h4z : z 4 = 0 := by simpa [z2] using congr_fun hz2 0
    have h5z : z 5 = 0 := by simpa [z2] using congr_fun hz2 1
    have h6z : z 6 = 0 := by simpa [z2] using congr_fun hz2 2
    set z1 : Fin 4 → ℂ := ![z 0, z 1, z 2, z 3]
    have hz1_ne : z1 ≠ 0 := by
      intro h0
      apply hz
      ext i
      fin_cases i
      · simpa [z1] using congr_fun h0 0
      · simpa [z1] using congr_fun h0 1
      · simpa [z1] using congr_fun h0 2
      · simpa [z1] using congr_fun h0 3
      · exact h4z
      · exact h5z
      · exact h6z
    have heig1 : (taJacobian p.toSingle1 V S1 U1).map (Complex.ofReal : ℝ → ℂ) *ᵥ z1 = lam • z1 := by
      ext i
      fin_cases i
      · have h := congr_fun heig 0
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle1,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z1,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h4z, h5z, h6z] at h
        simpa using h
      · have h := congr_fun heig 1
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle1,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z1,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h4z, h5z, h6z] at h
        simpa using h
      · have h := congr_fun heig 2
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle1,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z1,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h4z, h5z, h6z] at h
        simpa using h
      · have h := congr_fun heig 3
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle1,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z1,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h4z, h5z, h6z] at h
        simpa using h
    exact h4 lam z1 hz1_ne heig1
  · have hr4 := congr_fun heig 4
    have hr5 := congr_fun heig 5
    have hr6 := congr_fun heig 6
    simp only [twoJacobian, templatingRate, templatingRateDeriv, mulVec, dotProduct,
      Fin.sum_univ_seven, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue,
      Matrix.cons_val] at hr4 hr5 hr6
    norm_num at hr4 hr5 hr6
    by_cases h56 : z 5 = 0 ∧ z 6 = 0
    · have h4ne : z 4 ≠ 0 := by
        intro h40
        apply hz2
        ext i; fin_cases i <;> simp [z2, h40, h56.1, h56.2]
      rw [h56.1] at hr4
      have hlam : lam = -((p.s2.ω + p.s2.δ : ℝ) : ℂ) := by
        have hmul : (lam + ((p.s2.ω + p.s2.δ : ℝ) : ℂ)) * z 4 = 0 := by
          push_cast at hr4 ⊢
          linear_combination -hr4
        have := (mul_eq_zero.mp hmul).resolve_right h4ne
        linear_combination this
      rw [hlam]
      simp only [Complex.neg_re, Complex.ofReal_re]
      linarith [p.s2.hω, p.s2.hδ]
    · have hsq5 : (lam + ((p.s2.μ + p.s2.β * p.s2.x : ℝ) : ℂ)) ^ 2 * z 5 = 0 := by
        push_cast at hr5 hr6 ⊢
        linear_combination (lam + (p.s2.μ : ℂ)) * (-hr5) + (p.s2.β : ℂ) * (-hr6)
      have hsq6 : (lam + ((p.s2.μ + p.s2.β * p.s2.x : ℝ) : ℂ)) ^ 2 * z 6 = 0 := by
        push_cast at hr5 hr6 ⊢
        linear_combination (lam + (p.s2.μ : ℂ) + 2 * (p.s2.β : ℂ) * (p.s2.x : ℂ)) * (-hr6) -
          ((p.s2.β : ℂ) * (p.s2.x : ℂ) ^ 2) * (-hr5)
      have hroot : (lam + ((p.s2.μ + p.s2.β * p.s2.x : ℝ) : ℂ)) ^ 2 = 0 := by
        by_cases h5 : z 5 = 0
        · have h6 : z 6 ≠ 0 := fun h6 => h56 ⟨h5, h6⟩
          exact (mul_eq_zero.mp hsq6).resolve_right h6
        · exact (mul_eq_zero.mp hsq5).resolve_right h5
      have hlin := sq_eq_zero_iff.mp hroot
      have hre := congrArg Complex.re hlin
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      nlinarith [p.s2.hμ, p.s2.hβ, p.s2.hx]

/-- Symmetric block-triangular factorization of the `7 x 7` Jacobian of System (10) when
    Strain 1 is absent (`S_1 = U_1 = 0`): `IsHurwitz J_4(Strain 2) -> IsHurwitz J_7`. -/
private lemma twoJacobian_strain2Only_hurwitz (p : TwoStrainTAParams) (V S2 U2 : ℝ)
    (h4 : IsHurwitz (taJacobian p.toSingle2 V S2 U2)) :
    IsHurwitz (twoJacobian p V 0 0 S2 U2) := by
  intro lam z hz heig
  set z1 : Fin 3 → ℂ := ![z 1, z 2, z 3]
  by_cases hz1 : z1 = 0
  · have h1z : z 1 = 0 := by simpa [z1] using congr_fun hz1 0
    have h2z : z 2 = 0 := by simpa [z1] using congr_fun hz1 1
    have h3z : z 3 = 0 := by simpa [z1] using congr_fun hz1 2
    set z2 : Fin 4 → ℂ := ![z 0, z 4, z 5, z 6]
    have hz2_ne : z2 ≠ 0 := by
      intro h0
      apply hz
      ext i
      fin_cases i
      · simpa [z2] using congr_fun h0 0
      · exact h1z
      · exact h2z
      · exact h3z
      · simpa [z2] using congr_fun h0 1
      · simpa [z2] using congr_fun h0 2
      · simpa [z2] using congr_fun h0 3
    have heig2 : (taJacobian p.toSingle2 V S2 U2).map (Complex.ofReal : ℝ → ℂ) *ᵥ z2 = lam • z2 := by
      ext i
      fin_cases i
      · have h := congr_fun heig 0
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle2,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h1z, h2z, h3z] at h
        simpa using h
      · have h := congr_fun heig 4
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle2,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h1z, h2z, h3z] at h
        simpa using h
      · have h := congr_fun heig 5
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle2,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h1z, h2z, h3z] at h
        simpa using h
      · have h := congr_fun heig 6
        simp only [twoJacobian, taJacobian, taJacobianGen, TwoStrainTAParams.toSingle2,
          templatingRate, templatingRateDeriv, mulVec, dotProduct, Fin.sum_univ_seven,
          Fin.sum_univ_four, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue,
          Matrix.cons_val] at h ⊢
        rw [h1z, h2z, h3z] at h
        simpa using h
    exact h4 lam z2 hz2_ne heig2
  · have hr1 := congr_fun heig 1
    have hr2 := congr_fun heig 2
    have hr3 := congr_fun heig 3
    simp only [twoJacobian, templatingRate, templatingRateDeriv, mulVec, dotProduct,
      Fin.sum_univ_seven, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue,
      Matrix.cons_val] at hr1 hr2 hr3
    norm_num at hr1 hr2 hr3
    by_cases h23 : z 2 = 0 ∧ z 3 = 0
    · have h1ne : z 1 ≠ 0 := by
        intro h10
        apply hz1
        ext i; fin_cases i <;> simp [z1, h10, h23.1, h23.2]
      rw [h23.1] at hr1
      have hlam : lam = -((p.s1.ω + p.s1.δ : ℝ) : ℂ) := by
        have hmul : (lam + ((p.s1.ω + p.s1.δ : ℝ) : ℂ)) * z 1 = 0 := by
          push_cast at hr1 ⊢
          linear_combination -hr1
        have := (mul_eq_zero.mp hmul).resolve_right h1ne
        linear_combination this
      rw [hlam]
      simp only [Complex.neg_re, Complex.ofReal_re]
      linarith [p.s1.hω, p.s1.hδ]
    · have hsq2 : (lam + ((p.s1.μ + p.s1.β * p.s1.x : ℝ) : ℂ)) ^ 2 * z 2 = 0 := by
        push_cast at hr2 hr3 ⊢
        linear_combination (lam + (p.s1.μ : ℂ)) * (-hr2) + (p.s1.β : ℂ) * (-hr3)
      have hsq3 : (lam + ((p.s1.μ + p.s1.β * p.s1.x : ℝ) : ℂ)) ^ 2 * z 3 = 0 := by
        push_cast at hr2 hr3 ⊢
        linear_combination (lam + (p.s1.μ : ℂ) + 2 * (p.s1.β : ℂ) * (p.s1.x : ℂ)) * (-hr3) -
          ((p.s1.β : ℂ) * (p.s1.x : ℂ) ^ 2) * (-hr2)
      have hroot : (lam + ((p.s1.μ + p.s1.β * p.s1.x : ℝ) : ℂ)) ^ 2 = 0 := by
        by_cases h2 : z 2 = 0
        · have h3 : z 3 ≠ 0 := fun h3 => h23 ⟨h2, h3⟩
          exact (mul_eq_zero.mp hsq3).resolve_right h3
        · exact (mul_eq_zero.mp hsq2).resolve_right h2
      have hlin := sq_eq_zero_iff.mp hroot
      have hre := congrArg Complex.re hlin
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      nlinarith [p.s1.hμ, p.s1.hβ, p.s1.hx]

private lemma isStrictlyDiagDominant_map_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    IsStrictlyDiagDominant ((Int.castRingHom ℝ).mapMatrix M) := by
  intro i
  have hi : ((∑ j ∈ Finset.univ.erase i, |M i j| : ℤ) : ℝ) < (M i i : ℝ) :=
    Int.cast_lt.mpr (h i)
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using hi

private lemma isStrictlyDiagDominant_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsStrictlyDiagDominant M) :
    IsStrictlyDiagDominant (c • M) := by
  intro i
  have h1 : ∑ j ∈ Finset.univ.erase i, |(c • M) i j| =
      c * ∑ j ∈ Finset.univ.erase i, |M i j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, abs_mul, abs_of_pos hc]
  rw [h1, Matrix.smul_apply, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hM i) hc

private def lyapCertP_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![4, -1, 1, 1, 6, -2, 2;
    -1, 15, -7, 4, -15, 6, -2;
     1, -7, 9, 0, 10, -7, 1;
     1, 4, 0, 3, -2, 0, 0;
     6, -15, 10, -2, 38, -10, 8;
    -2, 6, -7, 0, -10, 16, 1;
     2, -2, 1, 0, 8, 1, 4]

private def lyapCongCP_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![5, 0, 0, 0, 0, 0, 0;
     1, 3, 0, 0, 0, 0, 0;
    -1, 2, 4, 0, 0, 0, 0;
    -3, -4, -3, 10, 0, 0, 0;
    -3, 2, -1, 1, 3, 0, 0;
     1, 0, 2, 0, 0, 3, 0;
    -2, 0, 0, 0, -2, -2, 9]

private def lyapCongCQ_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, 2, 0, 0, 0, 0, 0;
     0, 0, 2, 0, 0, 0, 0;
     0, -1, 0, 4, 0, 0, 0;
     0, 0, 1, -1, 2, 0, 0;
     0, 1, 0, -1, 1, 2, 0;
     0, 0, 0, 0, 1, 0, 5]

private def fourWayJ7_105_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1869, -903, 0, 0, -1911, 0, 0;
     672, -507, -735, 0, 0, 0, 0;
     0, 0, -735, 105, 0, 0, 0;
     0, 1200, 735, -105, 0, 0, 0;
     672, 0, 0, 0, -119, -315, 0;
     0, 0, 0, 0, 0, -315, 105;
     0, 0, 0, 0, 1820, 315, -105]

private def lyapCPP_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![20, -5, 5, 5, 30, -10, 10;
     1, 44, -20, 13, -39, 16, -4;
    -2, 3, 21, 7, 4, -14, -2;
    -1, 4, -2, 11, -8, 3, -1;
     4, -1, 4, 2, 54, -5, 13;
     0, 3, -2, 1, -4, 32, 7;
     2, 2, 1, 2, 4, 1, 14]

private def lyapSP_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![100, 5, -10, -5, 20, 0, 10;
     5, 133, 7, 11, 1, 9, 8;
    -10, 7, 92, 1, 10, -2, 6;
    -5, 11, 1, 103, 0, 4, 3;
     20, 1, 10, 0, 146, -3, 11;
     0, 9, -2, 4, -3, 92, 7;
     10, 8, 6, 3, 11, 7, 112]

private def fourWayQ_105_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![8232, 36, -882, 525, 476, -420, 126;
     36, 3804, 294, 486, 157, -969, -48;
    -882, 294, 2940, -210, -924, -105, 105;
     525, 486, -210, 630, 413, 105, -105;
     476, 157, -924, 413, 2856, -532, -616;
    -420, -969, -105, 105, -532, 3150, 0;
     126, -48, 105, -105, -616, 0, 630]

private def lyapCQQ_105_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![8232, 36, -882, 525, 476, -420, 126;
     72, 7608, 588, 972, 314, -1938, -96;
    -1764, 588, 5880, -420, -1848, -210, 210;
     2064, -1860, -1134, 2034, 1495, 1389, -372;
    -455, 122, 1302, -14, 4375, -1274, -1022;
    -853, 1537, -630, 479, 1536, 4694, -559;
     1106, -83, -399, -112, -224, -532, 2534]

private def lyapSQ_105_Z : Matrix (Fin 7) (Fin 7) ℤ :=
  !![8232, 72, -1764, 2064, -455, -853, 1106;
     72, 15216, 1176, -3720, 244, 3074, -166;
    -1764, 1176, 11760, -2268, 2604, -1260, -798;
     2064, -3720, -2268, 9996, -178, 379, -365;
    -455, 244, 2604, -178, 10066, 1963, -735;
    -853, 3074, -1260, 379, 1963, 11982, -1259;
     1106, -166, -798, -365, -735, -1259, 12446]

private lemma lyapCertP_eq_map : lyapCertP = (Int.castRingHom ℝ).mapMatrix lyapCertP_Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapCertP, lyapCertP_Z]

private lemma lyapCongCP_eq_map : lyapCongCP = (Int.castRingHom ℝ).mapMatrix lyapCongCP_Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapCongCP, lyapCongCP_Z]

private lemma lyapCongCQ_eq_map : lyapCongCQ = (Int.castRingHom ℝ).mapMatrix lyapCongCQ_Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapCongCQ, lyapCongCQ_Z]

private lemma fourWay_J7_eq_map :
    twoJacobian fourWayWitness 10 8 (40 / 7) 4 (52 / 3) =
      (1 / 105 : ℝ) • (Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [twoJacobian, templatingRate, templatingRateDeriv, fourWayWitness, fourWayJ7_105_Z,
      Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]; norm_num)

private lemma lyapCertP_symm : lyapCertPᵀ = lyapCertP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapCertP]

private lemma lyapCongCP_lower : lyapCongCP.BlockTriangular OrderDual.toDual := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [lyapCongCP]

private lemma lyapCongCP_diag_ne_zero : ∀ i, lyapCongCP i i ≠ 0 := by
  intro i
  fin_cases i <;> simp [lyapCongCP]

private lemma lyapCongCP_P_sdd :
    IsStrictlyDiagDominant (lyapCongCP * lyapCertP * lyapCongCPᵀ) := by
  have h1 : lyapCongCP_Z * lyapCertP_Z = lyapCPP_Z := by decide
  have h2 : lyapCPP_Z * lyapCongCP_Zᵀ = lyapSP_Z := by decide
  have h3 : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i, |lyapSP_Z i j| < lyapSP_Z i i := by decide
  have htr : ((Int.castRingHom ℝ).mapMatrix lyapCongCP_Z)ᵀ =
      (Int.castRingHom ℝ).mapMatrix lyapCongCP_Zᵀ := by ext i j; rfl
  rw [lyapCongCP_eq_map, lyapCertP_eq_map, htr, ← map_mul, ← map_mul, h1, h2]
  exact isStrictlyDiagDominant_map_int lyapSP_Z h3

private lemma lyapCongCQ_lower : lyapCongCQ.BlockTriangular OrderDual.toDual := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [lyapCongCQ]

private lemma lyapCongCQ_diag_ne_zero : ∀ i, lyapCongCQ i i ≠ 0 := by
  intro i
  fin_cases i <;> simp [lyapCongCQ]

private lemma lyapCongCQ_Q_sdd :
    IsStrictlyDiagDominant
      (lyapCongCQ *
        (-(((1 / 105 : ℝ) • (Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Z)ᵀ * lyapCertP +
          lyapCertP * ((1 / 105 : ℝ) • (Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Z))) *
        lyapCongCQᵀ) := by
  have hQ : -(fourWayJ7_105_Zᵀ * lyapCertP_Z + lyapCertP_Z * fourWayJ7_105_Z) =
      fourWayQ_105_Z := by decide
  have h1 : lyapCongCQ_Z * fourWayQ_105_Z = lyapCQQ_105_Z := by decide
  have h2 : lyapCQQ_105_Z * lyapCongCQ_Zᵀ = lyapSQ_105_Z := by decide
  have h3 : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i, |lyapSQ_105_Z i j| < lyapSQ_105_Z i i := by
    decide
  have htrJ : ((Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Z)ᵀ =
      (Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Zᵀ := by ext i j; rfl
  have htrC : ((Int.castRingHom ℝ).mapMatrix lyapCongCQ_Z)ᵀ =
      (Int.castRingHom ℝ).mapMatrix lyapCongCQ_Zᵀ := by ext i j; rfl
  have hrewrite :
      lyapCongCQ *
        (-(((1 / 105 : ℝ) • (Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Z)ᵀ * lyapCertP +
          lyapCertP * ((1 / 105 : ℝ) • (Int.castRingHom ℝ).mapMatrix fourWayJ7_105_Z))) *
        lyapCongCQᵀ =
      (1 / 105 : ℝ) • (Int.castRingHom ℝ).mapMatrix lyapSQ_105_Z := by
    rw [lyapCongCQ_eq_map, lyapCertP_eq_map, Matrix.transpose_smul, htrJ, htrC,
      smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_neg, mul_smul_comm, smul_mul_assoc,
      ← map_mul, ← map_mul, ← map_add, ← map_neg, hQ, ← map_mul, h1, ← map_mul, h2]
  rw [hrewrite]
  exact isStrictlyDiagDominant_smul_pos (by norm_num) _
    (isStrictlyDiagDominant_map_int lyapSQ_105_Z h3)

/-- **Suite 7 (`Sect. 3.4-3.5`, Table 1, Fig. 6-9, 4-Way Analytic Co-Stability & Erratum 5c)**:
    Proves the general `n x n` complex matrix Lyapunov Hurwitz theorem certified via strictly
    diagonally dominant lower-triangular congruences, delivers a **complete analytic proof of
    simultaneous 4-way Hurwitz co-stability** (DFE, Strain 1 only, Strain 2 only, and
    distinct-strain Coexistence all simultaneously 7D Hurwitz-stable on `fourWayWitness`,
    resolving the analytical open question in `Par24` and `Par45`), and verifies published
    Table 1 coexistence values alongside **Verbatim Erratum 5c** (`Fig. 6` caption printing
    `V(0) = lambda/gamma = 200` versus Table 1's `1500/5 = 300`). -/
theorem solution_fourway_costability_and_table1_witness :
    -- (a) General n x n complex matrix Lyapunov Hurwitz theorem
    (∀ {n : ℕ} (J P C_P C_Q : Matrix (Fin n) (Fin n) ℝ),
      Pᵀ = P →
      C_P.BlockTriangular OrderDual.toDual → (∀ i, C_P i i ≠ 0) →
      IsStrictlyDiagDominant (C_P * P * C_Pᵀ) →
      C_Q.BlockTriangular OrderDual.toDual → (∀ i, C_Q i i ≠ 0) →
      IsStrictlyDiagDominant (C_Q * (-(Jᵀ * P + P * J)) * C_Qᵀ) →
      IsHurwitz J) ∧
    -- (b) Universal 7D Hurwitz stability of the two-strain DFE for ANY positive parameters (Par45)
    (∀ p : TwoStrainTAParams, IsHurwitz (twoJacobian p (p.lam / p.γ) 0 0 0 0)) ∧
    -- (c) Complete analytic proof of 4-way co-stability on fourWayWitness (S_1^* = 8 != 4 = S_2^*)
    (taSubunitThreshold fourWayWitness.s1 = 8 ∧
      taSubunitThreshold fourWayWitness.s2 = 4 ∧
      twoCoexV fourWayWitness = 10 ∧
      twoCoexU1 fourWayWitness = 40 / 7 ∧ twoCoexP1 fourWayWitness = 40 ∧
      twoCoexU2 fourWayWitness = 52 / 3 ∧ twoCoexP2 fourWayWitness = 52 ∧
      IsHurwitz (twoJacobian fourWayWitness (166 / 5) 0 0 0 0) ∧
      IsHurwitz (twoJacobian fourWayWitness
        (taEndemicV fourWayWitness.toSingle1) 8 (taEndemicU fourWayWitness.toSingle1) 0 0) ∧
      IsHurwitz (twoJacobian fourWayWitness
        (taEndemicV fourWayWitness.toSingle2) 0 0 4 (taEndemicU fourWayWitness.toSingle2)) ∧
      IsHurwitz (twoJacobian fourWayWitness 10 8 (40 / 7) 4 (52 / 3))) ∧
    -- (d) Published Table 1 quantitative coexistence verification & Verbatim Erratum 5c (Fig. 6)
    (table1TwoStrain.lam / table1TwoStrain.γ = 300 ∧
      table1TwoStrain.lam / table1TwoStrain.γ ≠ 200 ∧
      taSubunitThreshold table1Strain1 = 43681 / 750 ∧
      taSubunitThreshold table1Strain2 = 512 / 25 ∧
      40 < twoCoexV table1TwoStrain ∧ twoCoexV table1TwoStrain < 41 ∧
      182 < twoCoexU1 table1TwoStrain ∧ 161 < twoCoexU2 table1TwoStrain ∧
      twoCoexP1 table1TwoStrain / twoCoexU1 table1TwoStrain = 436 / 3 ∧
      twoCoexP2 table1TwoStrain / twoCoexU2 table1TwoStrain = 62 / 5) := by
  have hlyap_gen : ∀ {n : ℕ} (J P C_P C_Q : Matrix (Fin n) (Fin n) ℝ),
      Pᵀ = P →
      C_P.BlockTriangular OrderDual.toDual → (∀ i, C_P i i ≠ 0) →
      IsStrictlyDiagDominant (C_P * P * C_Pᵀ) →
      C_Q.BlockTriangular OrderDual.toDual → (∀ i, C_Q i i ≠ 0) →
      IsStrictlyDiagDominant (C_Q * (-(Jᵀ * P + P * J)) * C_Qᵀ) →
      IsHurwitz J := by
    intro n J P C_P C_Q hPsym hCPlow hCPdiag hCPsdd hCQlow hCQdiag hCQsdd
    have hQsym : (-(Jᵀ * P + P * J))ᵀ = -(Jᵀ * P + P * J) := by
      rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPsym, add_comm]
    exact isHurwitz_of_lyapunov_matrix J P hPsym
      (posDef_of_congruence_sdd P C_P hPsym hCPlow hCPdiag hCPsdd)
      (posDef_of_congruence_sdd (-(Jᵀ * P + P * J)) C_Q hQsym hCQlow hCQdiag hCQsdd)
  have hdfe_gen : ∀ p : TwoStrainTAParams, IsHurwitz (twoJacobian p (p.lam / p.γ) 0 0 0 0) := by
    intro p
    apply twoJacobian_strain1Only_hurwitz p (p.lam / p.γ) 0 0
    exact (solution_template_assistance_invariance_and_dfe p.toSingle1).2.2.2.2.2.2.2.2.1
  refine ⟨hlyap_gen, hdfe_gen, ?_, ?_⟩
  · -- (c) Complete analytic 4-way co-stability on fourWayWitness
    have hS1 : taSubunitThreshold fourWayWitness.s1 = 8 := by
      unfold taSubunitThreshold fourWayWitness; norm_num
    have hS2 : taSubunitThreshold fourWayWitness.s2 = 4 := by
      unfold taSubunitThreshold fourWayWitness; norm_num
    have hVc : twoCoexV fourWayWitness = 10 := by
      unfold twoCoexV taSubunitThreshold templatingRate fourWayWitness; norm_num
    have hU1c : twoCoexU1 fourWayWitness = 40 / 7 := by
      unfold twoCoexU1 twoCoexV taSubunitThreshold templatingRate fourWayWitness; norm_num
    have hP1c : twoCoexP1 fourWayWitness = 40 := by
      unfold twoCoexP1 twoCoexU1 twoCoexV taSubunitThreshold templatingRate fourWayWitness; norm_num
    have hU2c : twoCoexU2 fourWayWitness = 52 / 3 := by
      unfold twoCoexU2 twoCoexV taSubunitThreshold templatingRate fourWayWitness; norm_num
    have hP2c : twoCoexP2 fourWayWitness = 52 := by
      unfold twoCoexP2 twoCoexU2 twoCoexV taSubunitThreshold templatingRate fourWayWitness; norm_num
    have hH_dfe : IsHurwitz (twoJacobian fourWayWitness (166 / 5) 0 0 0 0) := by
      simpa [fourWayWitness] using hdfe_gen fourWayWitness
    have hH_s1 : IsHurwitz (twoJacobian fourWayWitness
        (taEndemicV fourWayWitness.toSingle1) 8 (taEndemicU fourWayWitness.toSingle1) 0 0) := by
      apply twoJacobian_strain1Only_hurwitz
      have hV1 : taEndemicV fourWayWitness.toSingle1 = 290 / 19 := by
        unfold taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle1 fourWayWitness
        norm_num
      have hU1 : taEndemicU fourWayWitness.toSingle1 = 200 / 19 := by
        unfold taEndemicU taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle1 fourWayWitness
        norm_num
      have hcp : charPoly4Coeffs (taJacobian fourWayWitness.toSingle1
          (taEndemicV fourWayWitness.toSingle1) 8 (taEndemicU fourWayWitness.toSingle1)) =
          (144 / 5, 34289 / 95, 161848 / 95, 1680) := by
        rw [hV1, hU1]
        unfold taJacobian taJacobianGen
        rw [charPoly4Coeffs_taShape]
        unfold templatingRate templatingRateDeriv TwoStrainTAParams.toSingle1 fourWayWitness
        dsimp only []
        refine Prod.ext (by norm_num) (Prod.ext (by norm_num) (Prod.ext (by norm_num) (by norm_num)))
      apply taJacobian_hurwitz_of_rh <;> rw [hcp] <;> norm_num
    have hH_s2 : IsHurwitz (twoJacobian fourWayWitness
        (taEndemicV fourWayWitness.toSingle2) 0 0 4 (taEndemicU fourWayWitness.toSingle2)) := by
      apply twoJacobian_strain2Only_hurwitz
      have hV2 : taEndemicV fourWayWitness.toSingle2 = 850 / 57 := by
        unfold taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle2 fourWayWitness
        norm_num
      have hU2 : taEndemicU fourWayWitness.toSingle2 = 4756 / 171 := by
        unfold taEndemicU taEndemicV taSubunitThreshold templatingRate TwoStrainTAParams.toSingle2 fourWayWitness
        norm_num
      have hcp : charPoly4Coeffs (taJacobian fourWayWitness.toSingle2
          (taEndemicV fourWayWitness.toSingle2) 4 (taEndemicU fourWayWitness.toSingle2)) =
          (15032 / 855, 218909 / 855, 84576 / 95, 4756 / 5) := by
        rw [hV2, hU2]
        unfold taJacobian taJacobianGen
        rw [charPoly4Coeffs_taShape]
        unfold templatingRate templatingRateDeriv TwoStrainTAParams.toSingle2 fourWayWitness
        dsimp only []
        refine Prod.ext (by norm_num) (Prod.ext (by norm_num) (Prod.ext (by norm_num) (by norm_num)))
      apply taJacobian_hurwitz_of_rh <;> rw [hcp] <;> norm_num
    have hH_coex : IsHurwitz (twoJacobian fourWayWitness 10 8 (40 / 7) 4 (52 / 3)) := by
      rw [fourWay_J7_eq_map]
      exact hlyap_gen _ lyapCertP lyapCongCP lyapCongCQ
        lyapCertP_symm lyapCongCP_lower lyapCongCP_diag_ne_zero lyapCongCP_P_sdd
        lyapCongCQ_lower lyapCongCQ_diag_ne_zero lyapCongCQ_Q_sdd
    exact ⟨hS1, hS2, hVc, hU1c, hP1c, hU2c, hP2c, hH_dfe, hH_s1, hH_s2, hH_coex⟩
  · -- (d) Published Table 1 verification & Verbatim Erratum 5c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold table1TwoStrain; norm_num
    · unfold table1TwoStrain; norm_num
    · unfold taSubunitThreshold table1Strain1; norm_num
    · unfold taSubunitThreshold table1Strain2; norm_num
    · unfold twoCoexV taSubunitThreshold templatingRate table1TwoStrain table1Strain1 table1Strain2
      norm_num
    · unfold twoCoexV taSubunitThreshold templatingRate table1TwoStrain table1Strain1 table1Strain2
      norm_num
    · unfold twoCoexU1 twoCoexV taSubunitThreshold templatingRate table1TwoStrain table1Strain1 table1Strain2
      norm_num
    · unfold twoCoexU2 twoCoexV taSubunitThreshold templatingRate table1TwoStrain table1Strain1 table1Strain2
      norm_num
    · unfold twoCoexP1 twoCoexU1 twoCoexV taSubunitThreshold templatingRate
        table1TwoStrain table1Strain1 table1Strain2
      norm_num
    · unfold twoCoexP2 twoCoexU2 twoCoexV taSubunitThreshold templatingRate
        table1TwoStrain table1Strain1 table1Strain2
      norm_num

end

end BioProblems.PrionStrainCoexistence
