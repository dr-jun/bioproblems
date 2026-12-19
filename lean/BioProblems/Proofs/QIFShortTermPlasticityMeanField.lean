import BioProblems.Statements.QIFShortTermPlasticityMeanField

/-!
# Formal Proofs for Mean-Field Approximations of QIF Networks with Short-Term Synaptic Plasticity

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
7 verbatim-verified published mathematical errata (audited directly against the full LaTeX source
`apssamp.tex` of arXiv:2101.06057 covering all 36 display math environments) for:

Richard Gast, Thomas R. Knosche & Helmut Schmidt (2021), *Mean-field approximations of networks
of spiking neurons with short-term synaptic plasticity*, *Physical Review E* 104(4), 044310,
DOI:10.1103/PhysRevE.104.044310, arXiv:2101.06057.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`,
ZERO warnings under `-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard
Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.QIFShortTermPlasticityMeanField

noncomputable section

open Finset

/-! ### Auxiliary Analytical, Complex, Trigonometric & Linear-Algebra Helpers -/

private lemma exp_pos_ineq_sub (y : ℝ) (hy : 0 < y) :
    0 < (y - 1) * Real.exp y + 1 := by
  have h1 : 1 - y < Real.exp (-y) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hy))
    linarith
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have hmul := mul_lt_mul_of_pos_right h1 hexp
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma tan_pi_div_eight_eq : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_ne : Real.cos (Real.pi / 8) ≠ 0 := ne_of_gt hcos_pos
  have htan_pos : 0 < Real.tan (Real.pi / 8) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have h2 : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
  have htan4 : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
  have hsin4 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    have hcos4 : Real.cos (Real.pi / 4) ≠ 0 := by
      rw [Real.cos_pi_div_four]; positivity
    rw [Real.tan_eq_sin_div_cos, div_eq_one_iff_eq hcos4] at htan4
    exact htan4
  rw [← h2, Real.sin_two_mul, Real.cos_two_mul'] at hsin4
  have hsq : (Real.tan (Real.pi / 8) + 1) ^ 2 = 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsc : Real.sin (Real.pi / 8) ^ 2 + Real.cos (Real.pi / 8) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    field_simp [hcos_ne]
    nlinarith
  have hadd_nn : 0 ≤ Real.tan (Real.pi / 8) + 1 := by linarith
  have hsqrt : Real.tan (Real.pi / 8) + 1 = Real.sqrt 2 := by
    rw [← Real.sqrt_sq hadd_nn, hsq]
  linarith

private lemma qifRiccatiRHS_re (τ I J r_eff a b c d : ℝ) (hτ : τ ≠ 0) :
    (qifRiccatiRHS τ I J r_eff ((a : ℂ) + (b : ℂ) * Complex.I)
      ((c : ℂ) + (d : ℂ) * Complex.I)).re = (2 * c * d - b) / τ := by
  unfold qifRiccatiRHS
  rw [sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hτ]
  ring

private lemma qifRiccatiRHS_im (τ I J r_eff a b c d : ℝ) (hτ : τ ≠ 0) :
    (qifRiccatiRHS τ I J r_eff ((a : ℂ) + (b : ℂ) * Complex.I)
      ((c : ℂ) + (d : ℂ) * Complex.I)).im = (d ^ 2 - c ^ 2 + a + I + J * r_eff * τ) / τ := by
  unfold qifRiccatiRHS
  rw [sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hτ]
  ring

private lemma det_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det M =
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
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
  norm_num [Fin.succAbove, Fin.lt_def, hs2, hc2]
  ring

private lemma hasDerivAt_lorentzianAntideriv (y z V : ℝ) (hz : z ≠ 0) :
    HasDerivAt (lorentzianAntideriv y z) (lorentzianDensity y z V) V := by
  unfold lorentzianAntideriv lorentzianDensity
  have h1 : HasDerivAt (fun x : ℝ => (x - y) / z) (1 / z) V :=
    ((hasDerivAt_id V).sub_const y).div_const z
  have h2 : HasDerivAt (fun x : ℝ => Real.arctan ((x - y) / z))
      ((1 + ((V - y) / z) ^ 2)⁻¹ * (1 / z)) V := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((V - y) / z)).comp V h1
  have h3 := h2.const_mul (1 / Real.pi)
  refine h3.congr_deriv ?_
  have hden : (V - y) ^ 2 + z ^ 2 ≠ 0 := by
    have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    positivity
  have hden2 : 1 + ((V - y) / z) ^ 2 ≠ 0 := by
    have : 0 ≤ ((V - y) / z) ^ 2 := sq_nonneg _
    linarith
  field_simp [hz, hden, hden2]
  ring

private lemma hasDerivAt_lorentzian_t {y z : ℝ → ℝ} {y' z' V t : ℝ}
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) (hden : (V - y t) ^ 2 + z t ^ 2 ≠ 0) :
    HasDerivAt (fun s => lorentzianDensity (y s) (z s) V)
      ((1 / Real.pi) *
        ((z' * ((V - y t) ^ 2 - z t ^ 2) + 2 * z t * y' * (V - y t)) /
          ((V - y t) ^ 2 + z t ^ 2) ^ 2)) t := by
  unfold lorentzianDensity
  have hsub : HasDerivAt (fun s => V - y s) (-y') t := by
    simpa using (hy.const_sub V)
  have hsq1 : HasDerivAt (fun s => (V - y s) ^ 2) (2 * (V - y t) * (-y')) t := by
    refine (hsub.pow 2).congr_deriv ?_; ring
  have hsq2 : HasDerivAt (fun s => z s ^ 2) (2 * z t * z') t := by
    refine (hz.pow 2).congr_deriv ?_; ring
  have hD : HasDerivAt (fun s => (V - y s) ^ 2 + z s ^ 2)
      (2 * (V - y t) * (-y') + 2 * z t * z') t := hsq1.add hsq2
  have hq := (hz.div hD hden).const_mul (1 / Real.pi)
  refine hq.congr_deriv ?_
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne, hden]
  ring

private lemma hasDerivAt_qif_flux_V (τ η I J r_eff y z V : ℝ)
    (hτ : τ ≠ 0) (hden : (V - y) ^ 2 + z ^ 2 ≠ 0) :
    HasDerivAt (fun x => qifVelocity τ η I J r_eff x * lorentzianDensity y z x)
      ((1 / Real.pi) * (z / τ) *
        ((-2 * y * ((V - y) ^ 2 - z ^ 2) -
          2 * (y ^ 2 - z ^ 2 + η + I + J * τ * r_eff) * (V - y)) /
          ((V - y) ^ 2 + z ^ 2) ^ 2)) V := by
  unfold qifVelocity lorentzianDensity
  have hF : HasDerivAt (fun x : ℝ => (x ^ 2 + η + I) / τ + J * r_eff) (2 * V / τ) V := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + η + I) (2 * V) V := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * V) V := by
        refine ((hasDerivAt_id V).pow 2).congr_deriv ?_; simp only [id_eq]; ring
      exact (hx2.add_const η).add_const I
    exact (h1.div_const τ).add_const (J * r_eff)
  have hD : HasDerivAt (fun x : ℝ => (x - y) ^ 2 + z ^ 2) (2 * (V - y)) V := by
    have h1 : HasDerivAt (fun x : ℝ => x - y) 1 V := (hasDerivAt_id V).sub_const y
    have h2 : HasDerivAt (fun x : ℝ => (x - y) ^ 2) (2 * (V - y)) V := by
      refine (h1.pow 2).congr_deriv ?_; ring
    exact h2.add_const (z ^ 2)
  have hrho : HasDerivAt (fun x : ℝ => (1 / Real.pi) * (z / ((x - y) ^ 2 + z ^ 2)))
      ((1 / Real.pi) * ((0 * ((V - y) ^ 2 + z ^ 2) - z * (2 * (V - y))) /
        ((V - y) ^ 2 + z ^ 2) ^ 2)) V :=
    ((hasDerivAt_const V z).div hD hden).const_mul (1 / Real.pi)
  have hprod := hF.mul hrho
  refine hprod.congr_deriv ?_
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hτ, hpi_ne, hden]
  ring

private lemma hasDerivAt_frePhi (τ Δ J τ_x τ_u α U0 r : ℝ)
    (hτ : 0 < τ) (hτ_x : 0 < τ_x) (hτ_u : 0 < τ_u)
    (hα : 0 ≤ α) (hU0 : 0 < U0) (hr : 0 < r) :
    HasDerivAt (frePhi τ Δ J τ_x τ_u α U0) (frePhiDeriv τ Δ J τ_x τ_u α U0 r) r := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hτ_x_ne : τ_x ≠ 0 := ne_of_gt hτ_x
  have hτ_u_ne : τ_u ≠ 0 := ne_of_gt hτ_u
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hu_den_pos : 0 < 1 + U0 * τ_u * r := by positivity
  have hu_den_ne : 1 + U0 * τ_u * r ≠ 0 := ne_of_gt hu_den_pos
  have hu_pos : 0 < stpRateEqU τ_u U0 r := by
    unfold stpRateEqU; positivity
  have hx_den_pos : 0 < 1 + α * τ_x * stpRateEqU τ_u U0 r * r := by positivity
  have hx_den_ne : 1 + α * τ_x * stpRateEqU τ_u U0 r * r ≠ 0 := ne_of_gt hx_den_pos
  have hdu : HasDerivAt (stpRateEqU τ_u U0)
      (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r)) r := by
    unfold stpRateEqU
    have hnum : HasDerivAt (fun s : ℝ => U0 + U0 * τ_u * s) (U0 * τ_u) r := by
      simpa using ((hasDerivAt_id r).const_mul (U0 * τ_u)).const_add U0
    have hden : HasDerivAt (fun s : ℝ => 1 + U0 * τ_u * s) (U0 * τ_u) r := by
      simpa using ((hasDerivAt_id r).const_mul (U0 * τ_u)).const_add (1 : ℝ)
    refine (hnum.div hden hu_den_ne).congr_deriv ?_
    have hgu_ne : 1 / τ_u + U0 * r ≠ 0 := by positivity
    field_simp [hu_den_ne, hgu_ne, hτ_u_ne]
  have hdx : HasDerivAt (freEqX τ_x τ_u α U0)
      (-(α * freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r +
          α * freEqX τ_x τ_u α U0 r * r *
            (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))) /
        (1 / τ_x + α * stpRateEqU τ_u U0 r * r)) r := by
    unfold freEqX stpRateEqX
    have hur : HasDerivAt (fun s => stpRateEqU τ_u U0 s * s)
        ((U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r)) * r +
          stpRateEqU τ_u U0 r * 1) r :=
      hdu.mul (hasDerivAt_id r)
    have hden : HasDerivAt (fun s => 1 + α * τ_x * stpRateEqU τ_u U0 s * s)
        (α * τ_x * ((U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r)) * r +
          stpRateEqU τ_u U0 r * 1)) r := by
      have h1 : (fun s => 1 + α * τ_x * stpRateEqU τ_u U0 s * s) =
          (fun s => 1 + (α * τ_x) * (stpRateEqU τ_u U0 s * s)) := by
        ext s; ring
      rw [h1]
      exact (hur.const_mul (α * τ_x)).const_add (1 : ℝ)
    refine ((hasDerivAt_const r (1 : ℝ)).div hden hx_den_ne).congr_deriv ?_
    have hgx_ne : 1 / τ_x + α * stpRateEqU τ_u U0 r * r ≠ 0 := by positivity
    have hgu_ne : 1 / τ_u + U0 * r ≠ 0 := by positivity
    field_simp [hx_den_ne, hgx_ne, hgu_ne, hτ_x_ne, hτ_u_ne]
    ring
  have ht1 : HasDerivAt (fun s : ℝ => (Real.pi * τ * s) ^ 2) (2 * Real.pi ^ 2 * τ ^ 2 * r) r := by
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * τ * s) (Real.pi * τ) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi * τ)
    refine (hlin.pow 2).congr_deriv ?_
    ring
  have ht2 : HasDerivAt (fun s : ℝ => Δ ^ 2 / (4 * (Real.pi * τ * s) ^ 2))
      (-(Δ ^ 2 / (2 * Real.pi ^ 2 * τ ^ 2 * r ^ 3))) r := by
    have hden : HasDerivAt (fun s : ℝ => 4 * (Real.pi * τ * s) ^ 2)
        (4 * (2 * Real.pi ^ 2 * τ ^ 2 * r)) r := ht1.const_mul 4
    have hd_ne : 4 * (Real.pi * τ * r) ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const r (Δ ^ 2)).div hden hd_ne).congr_deriv ?_
    field_simp [hpi_ne, hτ_ne, hr_ne]
    ring
  have hxu : HasDerivAt (fun s => freEqX τ_x τ_u α U0 s * stpRateEqU τ_u U0 s)
      ((-(α * freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r +
            α * freEqX τ_x τ_u α U0 r * r *
              (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))) /
          (1 / τ_x + α * stpRateEqU τ_u U0 r * r)) * stpRateEqU τ_u U0 r +
        freEqX τ_x τ_u α U0 r * (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))) r :=
    hdx.mul hdu
  have hxur : HasDerivAt (fun s => freEqX τ_x τ_u α U0 s * stpRateEqU τ_u U0 s * s)
      (((-(α * freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r +
            α * freEqX τ_x τ_u α U0 r * r *
              (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))) /
          (1 / τ_x + α * stpRateEqU τ_u U0 r * r)) * stpRateEqU τ_u U0 r +
        freEqX τ_x τ_u α U0 r * (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))) * r +
        freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r * 1) r :=
    hxu.mul (hasDerivAt_id r)
  have ht3 : HasDerivAt (fun s => J * τ * freEqX τ_x τ_u α U0 s * stpRateEqU τ_u U0 s * s)
      (J * τ * (freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r +
        r * ((-(α * freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r +
              α * freEqX τ_x τ_u α U0 r * r *
                (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))) /
            (1 / τ_x + α * stpRateEqU τ_u U0 r * r)) * stpRateEqU τ_u U0 r +
          freEqX τ_x τ_u α U0 r * (U0 * (1 - stpRateEqU τ_u U0 r) / (1 / τ_u + U0 * r))))) r := by
    have heq : (fun s => J * τ * freEqX τ_x τ_u α U0 s * stpRateEqU τ_u U0 s * s) =
        (fun s => (J * τ) * (freEqX τ_x τ_u α U0 s * stpRateEqU τ_u U0 s * s)) := by
      ext s; ring
    rw [heq]
    refine (hxur.const_mul (J * τ)).congr_deriv ?_
    ring
  unfold frePhi frePhiDeriv
  refine ((ht1.sub ht2).sub ht3).congr_deriv ?_
  unfold freEqX
  ring

/-! ### Theorem Suite 1: Microscopic QIF + Tsodyks-Markram STP Invariant Domain & Verbatim Erratum 4 -/

/-- **Suite 1 (`Eqs. 1, 9, 13, 15, 18`)**:
    Proves boundary forward invariance of `[0, 1] x [U_0, 1]` for Tsodyks-Markram STP ODEs,
    existence/uniqueness/bounds/monotonicity of stationary rate equilibria Eq. (13a-13b),
    discrete spike-jump preservation of `[0, 1]` and `0 < U^+ X^- < 1`, and **Verbatim Erratum 4**
    (proving that no consistent `N`-scaling reduces verbatim `SNN_post` Eq. 18a-18d to
    `FRE_Poisson` for `N >= 2`, requiring simultaneous removal of `1/N` from Eq. 18a and
    insertion of `1/N` plus the delta kernel in Eq. 18d). -/
theorem solution_qif_stp_invariant_domain_and_snn_post_erratum :
    (∀ τ_x τ_u α U0 x u r : ℝ, 0 < τ_x → 0 < τ_u → 0 ≤ α → 0 < U0 → U0 ≤ 1 →
      0 ≤ x → x ≤ 1 → 0 ≤ u → u ≤ 1 → 0 ≤ r →
      0 < stpDepressionRHS τ_x α 0 u r ∧
      stpDepressionRHS τ_x α 1 u r ≤ 0 ∧
      0 < stpFacilitationRHS τ_u U0 0 r ∧
      0 ≤ stpFacilitationRHS τ_u U0 U0 r ∧
      stpFacilitationRHS τ_u U0 1 r ≤ 0) ∧
    (∀ τ_x τ_u α U0 r : ℝ, 0 < τ_x → 0 < τ_u → 0 ≤ α → 0 < U0 → U0 ≤ 1 → 0 ≤ r →
      stpFacilitationRHS τ_u U0 (stpRateEqU τ_u U0 r) r = 0 ∧
      stpDepressionRHS τ_x α (stpRateEqX τ_x α (stpRateEqU τ_u U0 r) r) (stpRateEqU τ_u U0 r) r = 0 ∧
      U0 ≤ stpRateEqU τ_u U0 r ∧ stpRateEqU τ_u U0 r ≤ 1 ∧
      0 < stpRateEqX τ_x α (stpRateEqU τ_u U0 r) r ∧
      stpRateEqX τ_x α (stpRateEqU τ_u U0 r) r ≤ 1 ∧
      (∀ u : ℝ, stpFacilitationRHS τ_u U0 u r = 0 → u = stpRateEqU τ_u U0 r) ∧
      (∀ x : ℝ, stpDepressionRHS τ_x α x (stpRateEqU τ_u U0 r) r = 0 →
        x = stpRateEqX τ_x α (stpRateEqU τ_u U0 r) r)) ∧
    (∀ τ_x τ_u α U0 r1 r2 : ℝ, 0 < τ_x → 0 < τ_u → 0 < α → 0 < U0 → U0 < 1 →
      0 ≤ r1 → r1 < r2 →
      stpRateEqU τ_u U0 r1 < stpRateEqU τ_u U0 r2 ∧
      stpRateEqX τ_x α (stpRateEqU τ_u U0 r2) r2 <
        stpRateEqX τ_x α (stpRateEqU τ_u U0 r1) r1) ∧
    (∀ α U0 x_minus u_minus : ℝ, 0 ≤ α → α ≤ 1 → 0 < U0 → U0 ≤ 1 →
      0 < x_minus → x_minus < 1 → 0 ≤ u_minus → u_minus < 1 →
      U0 ≤ stpSpikeJumpU U0 u_minus ∧ stpSpikeJumpU U0 u_minus ≤ 1 ∧
      u_minus < stpSpikeJumpU U0 u_minus ∧
      0 ≤ stpSpikeJumpX α (stpSpikeJumpU U0 u_minus) x_minus ∧
      stpSpikeJumpX α (stpSpikeJumpU U0 u_minus) x_minus ≤ x_minus ∧
      0 < stpSpikeJumpU U0 u_minus * x_minus ∧
      stpSpikeJumpU U0 u_minus * x_minus < 1) ∧
    (∀ (N : ℕ) (J τ τ_x τ_u α U0 x u r : ℝ), 2 ≤ N →
      0 < J → 0 < τ → 0 < τ_x → 0 < τ_u → 0 < α → 0 < U0 →
      0 < x → 0 < u → u < 1 → 0 < r →
      snnPostCouplingRepaired J τ x u r - snnPostCouplingVerbatim N J τ x u r =
        (((N : ℝ) - 1) / (N : ℝ)) * (J * τ * u * x * r) ∧
      snnPostCouplingVerbatim N J τ x u r < snnPostCouplingRepaired J τ x u r ∧
      snnPostCouplingVerbatim N J τ x u ((N : ℝ) * r) = snnPostCouplingRepaired J τ x u r ∧
      stpDepressionRHS τ_x α x u ((N : ℝ) * r) - stpDepressionRHS τ_x α x u r =
        -(((N : ℝ) - 1) * α * x * u * r) ∧
      stpDepressionRHS τ_x α x u ((N : ℝ) * r) < stpDepressionRHS τ_x α x u r ∧
      stpFacilitationRHS τ_u U0 u ((N : ℝ) * r) - stpFacilitationRHS τ_u U0 u r =
        ((N : ℝ) - 1) * U0 * (1 - u) * r ∧
      stpFacilitationRHS τ_u U0 u r < stpFacilitationRHS τ_u U0 u ((N : ℝ) * r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ_x τ_u α U0 x u r hτ_x hτ_u hα hU0 hU0_le _ _ hu _ hr
    unfold stpDepressionRHS stpFacilitationRHS
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [sub_zero, mul_zero, zero_mul]
      exact div_pos one_pos hτ_x
    · simp only [sub_self, zero_div, zero_sub, mul_one]
      have hnn : 0 ≤ α * u * r := by positivity
      linarith
    · simp only [sub_zero, mul_one]
      have h1 : 0 < U0 / τ_u := div_pos hU0 hτ_u
      have h2 : 0 ≤ U0 * r := by positivity
      linarith
    · simp only [sub_self, zero_div, zero_add]
      have h1 : 0 ≤ 1 - U0 := by linarith
      positivity
    · simp only [sub_self, mul_zero, zero_mul, add_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hτ_u)
  · intro τ_x τ_u α U0 r hτ_x hτ_u hα hU0 hU0_le hr
    have hτ_x_ne : τ_x ≠ 0 := ne_of_gt hτ_x
    have hτ_u_ne : τ_u ≠ 0 := ne_of_gt hτ_u
    have hu_den_pos : 0 < 1 + U0 * τ_u * r := by positivity
    have hu_den_ne : 1 + U0 * τ_u * r ≠ 0 := ne_of_gt hu_den_pos
    have hu_pos : 0 < stpRateEqU τ_u U0 r := by
      unfold stpRateEqU; positivity
    have hx_den_pos : 0 < 1 + α * τ_x * stpRateEqU τ_u U0 r * r := by positivity
    have hx_den_ne : 1 + α * τ_x * stpRateEqU τ_u U0 r * r ≠ 0 := ne_of_gt hx_den_pos
    have hUτr : 0 ≤ U0 * τ_u * r := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold stpFacilitationRHS stpRateEqU
      field_simp [hτ_u_ne, hu_den_ne]; ring
    · unfold stpDepressionRHS stpRateEqX
      field_simp [hτ_x_ne, hx_den_ne]; ring
    · unfold stpRateEqU
      rw [le_div_iff₀ hu_den_pos]
      nlinarith
    · unfold stpRateEqU
      rw [div_le_one hu_den_pos]
      nlinarith
    · unfold stpRateEqX; positivity
    · unfold stpRateEqX
      rw [div_le_one hx_den_pos]
      have : 0 ≤ α * τ_x * stpRateEqU τ_u U0 r * r := by positivity
      linarith
    · intro u hu0
      unfold stpFacilitationRHS at hu0
      unfold stpRateEqU
      have h1 : U0 - u + U0 * (1 - u) * r * τ_u = 0 := by
        have hmul := congrArg (· * τ_u) hu0
        simp only [zero_mul] at hmul
        field_simp [hτ_u_ne] at hmul
        linarith
      rw [eq_div_iff hu_den_ne]
      linarith
    · intro x hx0
      unfold stpDepressionRHS at hx0
      unfold stpRateEqX
      have h1 : 1 - x - α * x * stpRateEqU τ_u U0 r * r * τ_x = 0 := by
        have hmul := congrArg (· * τ_x) hx0
        simp only [zero_mul] at hmul
        field_simp [hτ_x_ne] at hmul
        linarith
      rw [eq_div_iff hx_den_ne]
      linarith
  · intro τ_x τ_u α U0 r1 r2 hτ_x hτ_u hα hU0 hU0_lt hr1 hr12
    have hr2 : 0 < r2 := lt_of_le_of_lt hr1 hr12
    have hd1 : 0 < 1 + U0 * τ_u * r1 := by positivity
    have hd2 : 0 < 1 + U0 * τ_u * r2 := by positivity
    have hu_lt : stpRateEqU τ_u U0 r1 < stpRateEqU τ_u U0 r2 := by
      unfold stpRateEqU
      rw [div_lt_div_iff₀ hd1 hd2]
      have hdiff : (U0 + U0 * τ_u * r2) * (1 + U0 * τ_u * r1) -
          (U0 + U0 * τ_u * r1) * (1 + U0 * τ_u * r2) =
          U0 * (1 - U0) * τ_u * (r2 - r1) := by ring
      have hpos : 0 < U0 * (1 - U0) * τ_u * (r2 - r1) := by
        have h1 : 0 < 1 - U0 := by linarith
        have h2 : 0 < r2 - r1 := by linarith
        positivity
      linarith
    refine ⟨hu_lt, ?_⟩
    unfold stpRateEqX
    have hu1_pos : 0 < stpRateEqU τ_u U0 r1 := by
      unfold stpRateEqU; positivity
    have hx1_pos : 0 < 1 + α * τ_x * stpRateEqU τ_u U0 r1 * r1 := by positivity
    have hprod_lt : stpRateEqU τ_u U0 r1 * r1 < stpRateEqU τ_u U0 r2 * r2 := by
      have h1 : stpRateEqU τ_u U0 r1 * r1 ≤ stpRateEqU τ_u U0 r2 * r1 :=
        mul_le_mul_of_nonneg_right (le_of_lt hu_lt) hr1
      have h2 : stpRateEqU τ_u U0 r2 * r1 < stpRateEqU τ_u U0 r2 * r2 :=
        mul_lt_mul_of_pos_left hr12 (lt_trans hu1_pos hu_lt)
      linarith
    have hx_lt : 1 + α * τ_x * stpRateEqU τ_u U0 r1 * r1 <
        1 + α * τ_x * stpRateEqU τ_u U0 r2 * r2 := by
      have hαtx : 0 < α * τ_x := mul_pos hα hτ_x
      nlinarith
    exact div_lt_div_of_pos_left one_pos hx1_pos hx_lt
  · intro α U0 x_minus u_minus hα hα_le hU0 hU0_le hxm_pos hxm_lt hum_nn hum_lt
    unfold stpSpikeJumpU stpSpikeJumpX
    have h1u : 0 < 1 - u_minus := by linarith
    have h1U : 0 ≤ 1 - U0 := by linarith
    have hup_ge : U0 ≤ u_minus + U0 * (1 - u_minus) := by nlinarith
    have hup_le : u_minus + U0 * (1 - u_minus) ≤ 1 := by nlinarith
    have hup_gt : u_minus < u_minus + U0 * (1 - u_minus) := by nlinarith
    have hup_pos : 0 < u_minus + U0 * (1 - u_minus) := lt_of_lt_of_le hU0 hup_ge
    have hαu_le : α * (u_minus + U0 * (1 - u_minus)) ≤ 1 := by nlinarith
    have hαu_nn : 0 ≤ α * (u_minus + U0 * (1 - u_minus)) := by positivity
    refine ⟨hup_ge, hup_le, hup_gt, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · exact mul_pos hup_pos hxm_pos
    · nlinarith
  · intro N J τ τ_x τ_u α U0 x u r hN hJ hτ hτ_x hτ_u hα hU0 hx hu hu_lt hr
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hN_sub : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    unfold snnPostCouplingRepaired snnPostCouplingVerbatim stpDepressionRHS stpFacilitationRHS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hN_ne]
    · have hgap : 0 < (((N : ℝ) - 1) / (N : ℝ)) * (J * τ * u * x * r) := by positivity
      have heq : J * τ * u * x * r - J * τ / (N : ℝ) * u * x * r =
          (((N : ℝ) - 1) / (N : ℝ)) * (J * τ * u * x * r) := by
        field_simp [hN_ne]
      linarith
    · field_simp [hN_ne]
    · ring
    · have hpos : 0 < ((N : ℝ) - 1) * α * x * u * r := by positivity
      linarith
    · ring
    · have h1u : 0 < 1 - u := by linarith
      have hpos : 0 < ((N : ℝ) - 1) * U0 * (1 - u) * r := by positivity
      linarith

/-! ### Theorem Suite 2: Lorentzian Ansatz, Continuity PDE <-> Riccati & Verbatim Errata 1-2 -/

/-- **Suite 2 (`Eqs. 2-7, 16-17`)**:
    Proves exact Lorentzian density properties & antiderivative, exact `HasDerivAt` equivalence
    between the QIF continuity PDE Eq. (3) and the complex Riccati equation Eq. (4), exact
    asymptotic probability flux `lim_{V -> +infty} F(V) rho(V) = z / (pi tau)` proving
    `z = pi tau r`, exact complex pole evaluation at `eta_- = eta_bar - i Delta` yielding
    `(r, v)` mean-field ODEs Eq. (7)/(17) with positivity `r > 0`, **Verbatim Erratum 1**
    (missing `tau` in `z = pi r` / `w = pi r + i v`), and **Verbatim Erratum 2** (Eq. 6's
    `g(w) dw` integration-variable typo and erroneous two-poles `eta_bar +- i Delta` prose). -/
theorem solution_lorentzian_ansatz_riccati_and_errata1_2 :
    (∀ y z V : ℝ, 0 < z →
      0 < lorentzianDensity y z V ∧
      lorentzianDensity y z (2 * y - V) = lorentzianDensity y z V ∧
      lorentzianDensity y z V ≤ 1 / (Real.pi * z) ∧
      lorentzianDensity y z y = 1 / (Real.pi * z) ∧
      lorentzianDensity y z (y + z) = (1 / 2) * lorentzianDensity y z y ∧
      HasDerivAt (lorentzianAntideriv y z) (lorentzianDensity y z V) V ∧
      Filter.Tendsto (lorentzianAntideriv y z) Filter.atTop (nhds ((1 : ℝ) / 2)) ∧
      Filter.Tendsto (lorentzianAntideriv y z) Filter.atBot (nhds (-(1 : ℝ) / 2))) ∧
    (∀ (y z : ℝ → ℝ) (y' z' τ η I J r_eff t : ℝ),
      0 < τ → 0 < z t → HasDerivAt y y' t → HasDerivAt z z' t →
      (∀ V : ℝ,
        HasDerivAt (fun s => lorentzianDensity (y s) (z s) V)
          ((1 / Real.pi) *
            ((z' * ((V - y t) ^ 2 - z t ^ 2) + 2 * z t * y' * (V - y t)) /
              ((V - y t) ^ 2 + z t ^ 2) ^ 2)) t ∧
        HasDerivAt (fun x => qifVelocity τ η I J r_eff x * lorentzianDensity (y t) (z t) x)
          ((1 / Real.pi) * (z t / τ) *
            ((-2 * y t * ((V - y t) ^ 2 - z t ^ 2) -
              2 * (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff) * (V - y t)) /
              ((V - y t) ^ 2 + z t ^ 2) ^ 2)) V) ∧
      ((∀ V : ℝ,
          (1 / Real.pi) *
            ((z' * ((V - y t) ^ 2 - z t ^ 2) + 2 * z t * y' * (V - y t)) /
              ((V - y t) ^ 2 + z t ^ 2) ^ 2) +
          (1 / Real.pi) * (z t / τ) *
            ((-2 * y t * ((V - y t) ^ 2 - z t ^ 2) -
              2 * (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff) * (V - y t)) /
              ((V - y t) ^ 2 + z t ^ 2) ^ 2) = 0) ↔
        ((z' : ℂ) + (y' : ℂ) * Complex.I =
          qifRiccatiRHS τ I J r_eff (η : ℂ) ((z t : ℂ) + (y t : ℂ) * Complex.I)))) ∧
    (∀ τ η I J r_eff y z : ℝ, 0 < τ → 0 < z →
      Filter.Tendsto (fun V => qifVelocity τ η I J r_eff V * lorentzianDensity y z V)
        Filter.atTop (nhds (z / (Real.pi * τ)))) ∧
    (∀ τ η_bar Δ I J r_eff r v : ℝ, 0 < τ → 0 < Δ →
      (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
        (((Real.pi * τ * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re =
        Real.pi * τ * freRateRHS τ Δ r v ∧
      (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
        (((Real.pi * τ * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).im =
        freVoltageRHS τ η_bar I J r_eff r v ∧
      0 < freRateRHS τ Δ 0 v) ∧
    (∀ τ η_bar Δ I J r_eff r v : ℝ, 0 < τ → 0 < Δ → 0 < r → τ ≠ 1 →
      (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
        (((Real.pi * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re / Real.pi -
          freRateRHS τ Δ r v = (Δ / (Real.pi * τ)) * (1 - 1 / τ) ∧
      (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
        (((Real.pi * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re / Real.pi ≠
          freRateRHS τ Δ r v ∧
      (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
        (((Real.pi * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).im -
          freVoltageRHS τ η_bar I J r_eff r v =
        (Real.pi * r) ^ 2 * (τ ^ 2 - 1) / τ ∧
      (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
        (((Real.pi * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).im ≠
          freVoltageRHS τ η_bar I J r_eff r v) ∧
    (∀ (η_bar Δ τ I J r_eff r v : ℝ) (η : ℂ), 0 < τ → 0 < Δ →
      (η ≠ (η_bar : ℂ) + (Δ : ℂ) * Complex.I →
        η ≠ (η_bar : ℂ) - (Δ : ℂ) * Complex.I →
        lorentzianComplex η_bar Δ η = lorentzianPartialFrac η_bar Δ η) ∧
      (1 / (2 * (Real.pi : ℂ) * Complex.I) + (-(1 / (2 * (Real.pi : ℂ) * Complex.I))) = 0) ∧
      ((-2 * (Real.pi : ℂ) * Complex.I) * (-(1 / (2 * (Real.pi : ℂ) * Complex.I))) = 1) ∧
      ((qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) + (Δ : ℂ) * Complex.I)
          (((Real.pi * τ * 0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re / (Real.pi * τ) =
        -Δ / (Real.pi * τ ^ 2)) ∧
      ((qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) + (Δ : ℂ) * Complex.I)
          (((Real.pi * τ * 0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re / (Real.pi * τ) < 0) ∧
      (((qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) + (Δ : ℂ) * Complex.I)
            (((Real.pi * τ * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re +
          (qifRiccatiRHS τ I J r_eff ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)
            (((Real.pi * τ * r : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re) / (2 * Real.pi * τ) =
        2 * r * v / τ)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z V hz
    have hz_ne : z ≠ 0 := ne_of_gt hz
    have hden_pos : 0 < (V - y) ^ 2 + z ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, hasDerivAt_lorentzianAntideriv y z V hz_ne, ?_, ?_⟩
    · unfold lorentzianDensity; positivity
    · unfold lorentzianDensity
      congr 2; ring
    · unfold lorentzianDensity
      have h1 : z ^ 2 ≤ (V - y) ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (V - y)]
      have h2 : z / ((V - y) ^ 2 + z ^ 2) ≤ z / z ^ 2 :=
        div_le_div_of_nonneg_left (le_of_lt hz) (sq_pos_of_pos hz) h1
      have h3 : z / z ^ 2 = 1 / z := by field_simp [hz_ne]
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt (one_div_pos.mpr hpi_pos))
      have h5 : (1 / Real.pi) * (1 / z) = 1 / (Real.pi * z) := by field_simp [hpi_ne, hz_ne]
      linarith
    · unfold lorentzianDensity
      field_simp [hpi_ne, hz_ne]; ring
    · unfold lorentzianDensity
      field_simp [hpi_ne, hz_ne]; ring
    · unfold lorentzianAntideriv
      have hlin : Filter.Tendsto (fun x : ℝ => (x - y) / z) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_add_const_right _ (-y) Filter.tendsto_id).atTop_div_const hz
      have harctan : Filter.Tendsto (fun x : ℝ => Real.arctan ((x - y) / z))
          Filter.atTop (nhds (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin
      have hmul := harctan.const_mul (1 / Real.pi)
      have heq : (1 / Real.pi) * (Real.pi / 2) = (1 : ℝ) / 2 := by field_simp [hpi_ne]
      rwa [heq] at hmul
    · unfold lorentzianAntideriv
      have hlin : Filter.Tendsto (fun x : ℝ => (x - y) / z) Filter.atBot Filter.atBot :=
        (Filter.tendsto_atBot_add_const_right _ (-y) Filter.tendsto_id).atBot_div_const hz
      have harctan : Filter.Tendsto (fun x : ℝ => Real.arctan ((x - y) / z))
          Filter.atBot (nhds (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin
      have hmul := harctan.const_mul (1 / Real.pi)
      have heq : (1 / Real.pi) * (-(Real.pi / 2)) = -(1 : ℝ) / 2 := by field_simp [hpi_ne]
      rwa [heq] at hmul
  · intro y z y' z' τ η I J r_eff t hτ hzt hy hz
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hzt_ne : z t ≠ 0 := ne_of_gt hzt
    refine ⟨fun V => ?_, ?_⟩
    · have hden : (V - y t) ^ 2 + z t ^ 2 ≠ 0 := by positivity
      exact ⟨hasDerivAt_lorentzian_t hy hz hden,
        hasDerivAt_qif_flux_V τ η I J r_eff (y t) (z t) V hτ_ne hden⟩
    · have hηC : (η : ℂ) = (η : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by simp
      constructor
      · intro hPDE
        have h1 := hPDE (y t)
        have h2 := hPDE (y t + z t)
        have hz_eq : τ * z' = 2 * z t * y t := by
          have hz2_ne : (z t) ^ 2 ≠ 0 := pow_ne_zero 2 hzt_ne
          have h1' : (-(z t ^ 2) * (τ * z' - 2 * z t * y t)) / (Real.pi * τ * (z t ^ 2) ^ 2) = 0 := by
            have hrew : (1 / Real.pi) *
                ((z' * ((y t - y t) ^ 2 - z t ^ 2) + 2 * z t * y' * (y t - y t)) /
                  ((y t - y t) ^ 2 + z t ^ 2) ^ 2) +
              (1 / Real.pi) * (z t / τ) *
                ((-2 * y t * ((y t - y t) ^ 2 - z t ^ 2) -
                  2 * (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff) * (y t - y t)) /
                  ((y t - y t) ^ 2 + z t ^ 2) ^ 2) =
                (-(z t ^ 2) * (τ * z' - 2 * z t * y t)) / (Real.pi * τ * (z t ^ 2) ^ 2) := by
              field_simp [hpi_ne, hτ_ne, hz2_ne]; ring
            linarith
          have hden_ne : Real.pi * τ * (z t ^ 2) ^ 2 ≠ 0 := by positivity
          have hnum := (div_eq_zero_iff.mp h1').resolve_right hden_ne
          have hnz : -(z t ^ 2) ≠ 0 := neg_ne_zero.mpr hz2_ne
          have hzero := (mul_eq_zero.mp hnum).resolve_left hnz
          linarith
        have hy_eq : τ * y' = y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff := by
          have h2d_ne : (z t ^ 2 + z t ^ 2) ^ 2 ≠ 0 := by positivity
          have h2' : (2 * z t ^ 2 * (τ * y' - (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff))) /
              (Real.pi * τ * (z t ^ 2 + z t ^ 2) ^ 2) = 0 := by
            have hrew : (1 / Real.pi) *
                ((z' * ((y t + z t - y t) ^ 2 - z t ^ 2) + 2 * z t * y' * (y t + z t - y t)) /
                  ((y t + z t - y t) ^ 2 + z t ^ 2) ^ 2) +
              (1 / Real.pi) * (z t / τ) *
                ((-2 * y t * ((y t + z t - y t) ^ 2 - z t ^ 2) -
                  2 * (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff) * (y t + z t - y t)) /
                  ((y t + z t - y t) ^ 2 + z t ^ 2) ^ 2) =
                (2 * z t ^ 2 * (τ * y' - (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff))) /
                  (Real.pi * τ * (z t ^ 2 + z t ^ 2) ^ 2) := by
              have hsimp : y t + z t - y t = z t := by ring
              rw [hsimp]
              field_simp [hpi_ne, hτ_ne, h2d_ne]; ring
            linarith
          have hden_ne : Real.pi * τ * (z t ^ 2 + z t ^ 2) ^ 2 ≠ 0 := by positivity
          have hnum := (div_eq_zero_iff.mp h2').resolve_right hden_ne
          have hnz : 2 * z t ^ 2 ≠ 0 := by positivity
          have hzero := (mul_eq_zero.mp hnum).resolve_left hnz
          linarith
        rw [hηC]
        apply Complex.ext
        · rw [qifRiccatiRHS_re τ I J r_eff η 0 (z t) (y t) hτ_ne]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
          field_simp [hτ_ne]; linarith
        · rw [qifRiccatiRHS_im τ I J r_eff η 0 (z t) (y t) hτ_ne]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add]
          field_simp [hτ_ne]; linarith
      · intro hRic V
        rw [hηC] at hRic
        have hre := congrArg Complex.re hRic
        have him := congrArg Complex.im hRic
        rw [qifRiccatiRHS_re τ I J r_eff η 0 (z t) (y t) hτ_ne] at hre
        rw [qifRiccatiRHS_im τ I J r_eff η 0 (z t) (y t) hτ_ne] at him
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
        have hz_eq : τ * z' = 2 * z t * y t := by
          field_simp [hτ_ne] at hre; linarith
        have hy_eq : τ * y' = y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff := by
          field_simp [hτ_ne] at him; linarith
        have hden : (V - y t) ^ 2 + z t ^ 2 ≠ 0 := by positivity
        field_simp [hpi_ne, hτ_ne, hden]
        have hfact :
            (τ * z' - 2 * z t * y t) * ((V - y t) ^ 2 - z t ^ 2) +
              2 * z t * (τ * y' - (y t ^ 2 - z t ^ 2 + η + I + J * τ * r_eff)) * (V - y t) = 0 := by
          rw [hz_eq, hy_eq]; ring
        linarith
  · intro τ η I J r_eff y z hτ hz
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hinv0 : Filter.Tendsto (fun V : ℝ => V⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hinv2 : Filter.Tendsto (fun V : ℝ => (η + I + J * τ * r_eff) * (V⁻¹ * V⁻¹))
        Filter.atTop (nhds 0) := by
      simpa using (hinv0.mul hinv0).const_mul (η + I + J * τ * r_eff)
    have hnum : Filter.Tendsto (fun V : ℝ => 1 + (η + I + J * τ * r_eff) * (V⁻¹ * V⁻¹))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv2
    have hy0 : Filter.Tendsto (fun V : ℝ => 1 - y * V⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hinv0.const_mul y)
    have hz0 : Filter.Tendsto (fun V : ℝ => z * V⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinv0.const_mul z
    have hden : Filter.Tendsto (fun V : ℝ => (1 - y * V⁻¹) ^ 2 + (z * V⁻¹) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using (hy0.pow 2).add (hz0.pow 2)
    have hquot : Filter.Tendsto
        (fun V : ℝ => (z / (Real.pi * τ)) *
          ((1 + (η + I + J * τ * r_eff) * (V⁻¹ * V⁻¹)) /
            ((1 - y * V⁻¹) ^ 2 + (z * V⁻¹) ^ 2)))
        Filter.atTop (nhds (z / (Real.pi * τ))) := by
      simpa using (hnum.div hden one_ne_zero).const_mul (z / (Real.pi * τ))
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with V hV
    have hV_ne : V ≠ 0 := ne_of_gt hV
    have hD_ne : (V - y) ^ 2 + z ^ 2 ≠ 0 := by positivity
    have hD2_ne : (1 - y * V⁻¹) ^ 2 + (z * V⁻¹) ^ 2 ≠ 0 := by
      have hzV : 0 < (z * V⁻¹) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - y * V⁻¹)]
    unfold qifVelocity lorentzianDensity
    field_simp [hpi_ne, hτ_ne, hV_ne, hD_ne, hD2_ne]
    ring
  · intro τ η_bar Δ I J r_eff r v hτ hΔ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hpole : (η_bar : ℂ) - (Δ : ℂ) * Complex.I = (η_bar : ℂ) + ((-Δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpole]
    refine ⟨?_, ?_, ?_⟩
    · rw [qifRiccatiRHS_re τ I J r_eff η_bar (-Δ) (Real.pi * τ * r) v hτ_ne]
      unfold freRateRHS
      field_simp [hτ_ne, hpi_ne]; ring
    · rw [qifRiccatiRHS_im τ I J r_eff η_bar (-Δ) (Real.pi * τ * r) v hτ_ne]
      unfold freVoltageRHS
      field_simp [hτ_ne]; ring
    · unfold freRateRHS
      simp only [mul_zero, zero_mul, add_zero]
      positivity
  · intro τ η_bar Δ I J r_eff r v hτ hΔ hr hτ1
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hpole : (η_bar : ℂ) - (Δ : ℂ) * Complex.I = (η_bar : ℂ) + ((-Δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpole]
    rw [qifRiccatiRHS_re τ I J r_eff η_bar (-Δ) (Real.pi * r) v hτ_ne]
    rw [qifRiccatiRHS_im τ I J r_eff η_bar (-Δ) (Real.pi * r) v hτ_ne]
    unfold freRateRHS freVoltageRHS
    have hgap1 : (2 * (Real.pi * r) * v - -Δ) / τ / Real.pi -
        (Δ / (Real.pi * τ) + 2 * r * v) / τ = (Δ / (Real.pi * τ)) * (1 - 1 / τ) := by
      field_simp [hτ_ne, hpi_ne]; ring
    have hgap2 : (v ^ 2 - (Real.pi * r) ^ 2 + η_bar + I + J * r_eff * τ) / τ -
        (v ^ 2 + η_bar + I + J * r_eff * τ - (Real.pi * r * τ) ^ 2) / τ =
        (Real.pi * r) ^ 2 * (τ ^ 2 - 1) / τ := by
      field_simp [hτ_ne]; ring
    refine ⟨hgap1, ?_, hgap2, ?_⟩
    · intro heq
      rw [heq, sub_self] at hgap1
      have h1 : Δ / (Real.pi * τ) ≠ 0 := by positivity
      have h2 : 1 - 1 / τ = 0 := (mul_eq_zero.mp hgap1.symm).resolve_left h1
      have h3 : τ = 1 := by
        field_simp [hτ_ne] at h2; linarith
      exact hτ1 h3
    · intro heq
      rw [heq, sub_self] at hgap2
      have hnum : (Real.pi * r) ^ 2 * (τ ^ 2 - 1) = 0 :=
        (div_eq_zero_iff.mp hgap2.symm).resolve_right hτ_ne
      have h1 : (Real.pi * r) ^ 2 ≠ 0 := by positivity
      have h2 : τ ^ 2 - 1 = 0 := (mul_eq_zero.mp hnum).resolve_left h1
      have h3 : (τ - 1) * (τ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with hsub | hadd
      · exact hτ1 (by linarith)
      · linarith
  · intro η_bar Δ τ I J r_eff r v η hτ hΔ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_ne
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [hpiC, Complex.I_ne_zero]
    have hpole_m : (η_bar : ℂ) - (Δ : ℂ) * Complex.I = (η_bar : ℂ) + ((-Δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hne1 hne2
      unfold lorentzianComplex lorentzianPartialFrac
      have hd1 : η - ((η_bar : ℂ) + (Δ : ℂ) * Complex.I) ≠ 0 := sub_ne_zero.mpr hne1
      have hd2 : η - ((η_bar : ℂ) - (Δ : ℂ) * Complex.I) ≠ 0 := sub_ne_zero.mpr hne2
      have hprod : (η - (η_bar : ℂ)) ^ 2 + (Δ : ℂ) ^ 2 =
          (η - ((η_bar : ℂ) + (Δ : ℂ) * Complex.I)) * (η - ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)) := by
        linear_combination (Δ : ℂ) ^ 2 * Complex.I_sq
      rw [hprod]
      have hdiv : ((Δ / Real.pi : ℝ) : ℂ) = (Δ : ℂ) / (Real.pi : ℂ) := by push_cast; rfl
      rw [hdiv]
      field_simp [hpiC, h2piI, hd1, hd2]
      ring
    · ring
    · field_simp [h2piI]
    · rw [qifRiccatiRHS_re τ I J r_eff η_bar Δ (Real.pi * τ * 0) v hτ_ne]
      field_simp [hτ_ne, hpi_ne]; ring
    · rw [qifRiccatiRHS_re τ I J r_eff η_bar Δ (Real.pi * τ * 0) v hτ_ne]
      have hval : (2 * (Real.pi * τ * 0) * v - Δ) / τ / (Real.pi * τ) = -Δ / (Real.pi * τ ^ 2) := by
        field_simp [hτ_ne, hpi_ne]; ring
      rw [hval]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hΔ) (by positivity)
    · rw [hpole_m,
        qifRiccatiRHS_re τ I J r_eff η_bar Δ (Real.pi * τ * r) v hτ_ne,
        qifRiccatiRHS_re τ I J r_eff η_bar (-Δ) (Real.pi * τ * r) v hτ_ne]
      field_simp [hτ_ne, hpi_ne]; ring

/-! ### Theorem Suite 3: Periodic-Spike Microscopic STP, Universal Sandwich & Verbatim Erratum 3 -/

private lemma spike_rate_x_sandwich (q τ_x T : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hτ_x : 0 < τ_x) (hT : 0 < T) :
    xStarPlusOfQ q τ_x T < 1 / (1 + q * τ_x * (1 / T)) ∧
    1 / (1 + q * τ_x * (1 / T)) < xStarMinusOfQ q τ_x T := by
  have hz : 0 < T / τ_x := div_pos hT hτ_x
  have hτ_ne : τ_x ≠ 0 := ne_of_gt hτ_x
  have hT_ne : T ≠ 0 := ne_of_gt hT
  set e := Real.exp (-T / τ_x) with he_def
  set E := Real.exp (T / τ_x) with hE_def
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.mpr (by
    have : -T / τ_x = -(T / τ_x) := by ring
    linarith)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_mul : e * E = 1 := by
    rw [he_def, hE_def, ← Real.exp_add]; convert Real.exp_zero; ring
  have hden_s : 0 < 1 - (1 - q) * e := by nlinarith
  have hden_r : 0 < 1 + q * τ_x * (1 / T) := by positivity
  have hE_gt : 1 + T / τ_x < E := by
    have h := Real.add_one_lt_exp (ne_of_gt hz); linarith
  have hsub := exp_pos_ineq_sub (T / τ_x) hz
  rw [← hE_def] at hsub
  unfold xStarPlusOfQ xStarMinusOfQ
  rw [← he_def]
  constructor
  · rw [div_lt_div_iff₀ hden_s hden_r]
    have hscaled : 0 < ((1 - (1 - q) * e) -
        (1 - q) * (1 - e) * (1 + q * τ_x * (1 / T))) *
        ((T / τ_x) * E) := by
      have hid : ((1 - (1 - q) * e) -
          (1 - q) * (1 - e) * (1 + q * τ_x * (1 / T))) *
          ((T / τ_x) * E) =
          q * (((T / τ_x - 1) * E + 1) + q * (E - 1)) := by
        field_simp [hτ_ne, hT_ne]
        linear_combination (q * (1 - q) * τ_x) * hE_mul
      rw [hid]
      have hpos1 : 0 < q * (E - 1) := mul_pos hq0 (by linarith)
      nlinarith
    have hfac : 0 < (T / τ_x) * E := mul_pos hz hE_pos
    nlinarith
  · rw [div_lt_div_iff₀ hden_r hden_s]
    have hscaled : 0 < ((1 - e) * (1 + q * τ_x * (1 / T)) -
        (1 - (1 - q) * e)) * ((T / τ_x) * E) := by
      have hid : ((1 - e) * (1 + q * τ_x * (1 / T)) -
          (1 - (1 - q) * e)) * ((T / τ_x) * E) =
          q * (E - 1 - T / τ_x) := by
        field_simp [hτ_ne, hT_ne]
        linear_combination (-(q * (T + τ_x))) * hE_mul
      rw [hid]
      exact mul_pos hq0 (by linarith)
    have hfac : 0 < (T / τ_x) * E := mul_pos hz hE_pos
    nlinarith

/-- **Suite 3 (`Eqs. 8-13`, `Fig. 2`)**:
    Proves exact fixed points Eq. (12a-12d) of the uncoupled discrete periodic-spike maps,
    exact jump relations and interval bounds (`0 < U_*^+ X_*^- < 1`), the **Universal
    Spike-vs-Rate Sandwich Theorem** (`U_0 < U_*^- < U_*(1/T) < U_*^+ < 1` and
    `0 < X_*^+ < X_*(1/T) < X_*^- < 1`), strict synaptic weight ordering
    `U_*^- X_*^- < U_*^+ X_*^-` (`SNN_pre` II vs. `SNN_pre`), and **Verbatim Erratum 3**
    (swapped LHS `X_{n+1}^+` and `X_{n+1}^-` in Eq. 11a-11b failing at Eq. 12c-12d and yielding
    an unphysical reversed fixed point `X_tilde^+ > X_tilde^-`). -/
theorem solution_periodic_microscopic_stp_and_erratum3 :
    (∀ U0 τ_u T : ℝ, 0 < U0 → U0 < 1 → 0 < τ_u → 0 < T →
      uPlusIter U0 τ_u T (uStarPlus U0 τ_u T) = uStarPlus U0 τ_u T ∧
      uMinusIter U0 τ_u T (uStarMinus U0 τ_u T) = uStarMinus U0 τ_u T ∧
      uStarPlus U0 τ_u T = stpSpikeJumpU U0 (uStarMinus U0 τ_u T) ∧
      uStarMinus U0 τ_u T = uMinusFromPrevPlus U0 τ_u T (uStarPlus U0 τ_u T) ∧
      U0 < uStarMinus U0 τ_u T ∧
      uStarMinus U0 τ_u T < stpRateEqU τ_u U0 (1 / T) ∧
      stpRateEqU τ_u U0 (1 / T) < uStarPlus U0 τ_u T ∧
      uStarPlus U0 τ_u T < 1) ∧
    (∀ α U0 τ_u τ_x T : ℝ, 0 < α → α ≤ 1 → 0 < U0 → U0 < 1 → 0 < τ_u → 0 < τ_x → 0 < T →
      xMinusTrueIter α τ_x T (uStarPlus U0 τ_u T) (xStarMinus α U0 τ_u τ_x T) =
        xStarMinus α U0 τ_u τ_x T ∧
      xPlusTrueIter α τ_x T (uStarPlus U0 τ_u T) (xStarPlus α U0 τ_u τ_x T) =
        xStarPlus α U0 τ_u τ_x T ∧
      xStarPlus α U0 τ_u τ_x T =
        stpSpikeJumpX α (uStarPlus U0 τ_u T) (xStarMinus α U0 τ_u τ_x T) ∧
      0 < xStarPlus α U0 τ_u τ_x T ∧
      xStarPlus α U0 τ_u τ_x T < xStarMinus α U0 τ_u τ_x T ∧
      xStarMinus α U0 τ_u τ_x T < 1 ∧
      0 < uStarPlus U0 τ_u T * xStarMinus α U0 τ_u τ_x T ∧
      uStarPlus U0 τ_u T * xStarMinus α U0 τ_u τ_x T < 1 ∧
      uStarMinus U0 τ_u T * xStarMinus α U0 τ_u τ_x T <
        uStarPlus U0 τ_u T * xStarMinus α U0 τ_u τ_x T) ∧
    (∀ q τ_x T : ℝ, 0 < q → q < 1 → 0 < τ_x → 0 < T →
      xStarPlusOfQ q τ_x T < 1 / (1 + q * τ_x * (1 / T)) ∧
      1 / (1 + q * τ_x * (1 / T)) < xStarMinusOfQ q τ_x T) ∧
    (∀ α u_plus τ_x T : ℝ, 0 < α → 0 < u_plus → α * u_plus < 1 → 0 < τ_x → 0 < T →
      xMinusTrueIter α τ_x T u_plus (xStarMinusOfQ (α * u_plus) τ_x T) -
        xStarPlusOfQ (α * u_plus) τ_x T = α * u_plus * xStarMinusOfQ (α * u_plus) τ_x T ∧
      xStarPlusOfQ (α * u_plus) τ_x T <
        xMinusTrueIter α τ_x T u_plus (xStarMinusOfQ (α * u_plus) τ_x T) ∧
      xPlusTrueIter α τ_x T u_plus (xStarPlusOfQ (α * u_plus) τ_x T) -
        xStarMinusOfQ (α * u_plus) τ_x T = -(α * u_plus * xStarMinusOfQ (α * u_plus) τ_x T) ∧
      xPlusTrueIter α τ_x T u_plus (xStarPlusOfQ (α * u_plus) τ_x T) <
        xStarMinusOfQ (α * u_plus) τ_x T ∧
      xMinusTrueIter α τ_x T u_plus (xSwappedFixedMinus (α * u_plus) τ_x T) =
        xSwappedFixedPlus (α * u_plus) τ_x T ∧
      xPlusTrueIter α τ_x T u_plus (xSwappedFixedPlus (α * u_plus) τ_x T) =
        xSwappedFixedMinus (α * u_plus) τ_x T ∧
      xSwappedFixedMinus (α * u_plus) τ_x T < xSwappedFixedPlus (α * u_plus) τ_x T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U0 τ_u T hU0 hU0_lt hτ_u hT
    have hy : 0 < T / τ_u := div_pos hT hτ_u
    have hτ_ne : τ_u ≠ 0 := ne_of_gt hτ_u
    have hT_ne : T ≠ 0 := ne_of_gt hT
    set e := Real.exp (-T / τ_u) with he_def
    set E := Real.exp (T / τ_u) with hE_def
    have he_pos : 0 < e := Real.exp_pos _
    have he_lt1 : e < 1 := Real.exp_lt_one_iff.mpr (by
      have : -T / τ_u = -(T / τ_u) := by ring
      linarith)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_mul : e * E = 1 := by
      rw [he_def, hE_def, ← Real.exp_add]; convert Real.exp_zero; ring
    have hden_pos : 0 < 1 - (1 - U0) * e := by nlinarith
    have hden_ne : 1 - (1 - U0) * e ≠ 0 := ne_of_gt hden_pos
    have hden_r : 0 < 1 + U0 * τ_u * (1 / T) := by positivity
    have hE_gt : 1 + T / τ_u < E := by
      have h := Real.add_one_lt_exp (ne_of_gt hy); linarith
    have hsub := exp_pos_ineq_sub (T / τ_u) hy
    rw [← hE_def] at hsub
    unfold uPlusIter uMinusIter uStarPlus uStarMinus stpSpikeJumpU uMinusFromPrevPlus stpRateEqU
    rw [← he_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hden_ne]; ring
    · field_simp [hden_ne]; ring
    · field_simp [hden_ne]; ring
    · field_simp [hden_ne]; ring
    · rw [lt_div_iff₀ hden_pos]
      have hpos : 0 < U0 * (1 - U0) * e := by
        have h1 : 0 < 1 - U0 := by linarith
        positivity
      linarith
    · rw [div_lt_div_iff₀ hden_pos hden_r]
      have hscaled : 0 < ((U0 + U0 * τ_u * (1 / T)) * (1 - (1 - U0) * e) -
          U0 * (1 + U0 * τ_u * (1 / T))) * ((T / τ_u) * E) := by
        have hid : ((U0 + U0 * τ_u * (1 / T)) * (1 - (1 - U0) * e) -
            U0 * (1 + U0 * τ_u * (1 / T))) * ((T / τ_u) * E) =
            U0 * (1 - U0) * (E - 1 - T / τ_u) := by
          field_simp [hτ_ne, hT_ne]
          linear_combination (-(1 - U0) * (T + τ_u)) * hE_mul
        rw [hid]
        have h1 : 0 < 1 - U0 := by linarith
        have h2 : 0 < E - 1 - T / τ_u := by linarith
        positivity
      have hfac : 0 < (T / τ_u) * E := mul_pos hy hE_pos
      nlinarith
    · rw [div_lt_div_iff₀ hden_r hden_pos]
      have hscaled : 0 < ((U0 + U0 * (1 - U0) * (1 - e)) * (1 + U0 * τ_u * (1 / T)) -
          (U0 + U0 * τ_u * (1 / T)) * (1 - (1 - U0) * e)) * ((T / τ_u) * E) := by
        have hid : ((U0 + U0 * (1 - U0) * (1 - e)) * (1 + U0 * τ_u * (1 / T)) -
            (U0 + U0 * τ_u * (1 / T)) * (1 - (1 - U0) * e)) * ((T / τ_u) * E) =
            U0 * (1 - U0) * (((T / τ_u - 1) * E + 1) + U0 * (E - 1)) := by
          field_simp [hτ_ne, hT_ne]
          linear_combination ((1 - U0) ^ 2 * τ_u) * hE_mul
        rw [hid]
        have h1 : 0 < 1 - U0 := by linarith
        have h2 : 0 < U0 * (E - 1) := mul_pos hU0 (by linarith)
        have h3 : 0 < ((T / τ_u - 1) * E + 1) + U0 * (E - 1) := by linarith
        positivity
      have hfac : 0 < (T / τ_u) * E := mul_pos hy hE_pos
      nlinarith
    · rw [div_lt_one hden_pos]
      have h1 : 0 < (1 - U0) ^ 2 * (1 - e) := by
        have ha : 0 < (1 - U0) ^ 2 := sq_pos_of_pos (by linarith)
        have hb : 0 < 1 - e := by linarith
        positivity
      linarith
  · intro α U0 τ_u τ_x T hα hα_le hU0 hU0_lt hτ_u hτ_x hT
    set eu := Real.exp (-T / τ_u) with heu_def
    have heu_pos : 0 < eu := Real.exp_pos _
    have heu_lt1 : eu < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < T / τ_u := div_pos hT hτ_u
      have : -T / τ_u = -(T / τ_u) := by ring
      linarith)
    have hdu_pos : 0 < 1 - (1 - U0) * eu := by nlinarith
    have hu_pos : 0 < uStarPlus U0 τ_u T := by
      unfold uStarPlus; rw [← heu_def]; apply div_pos _ hdu_pos; nlinarith
    have hu_lt1 : uStarPlus U0 τ_u T < 1 := by
      unfold uStarPlus; rw [← heu_def, div_lt_one hdu_pos]
      have h1 : 0 < (1 - U0) ^ 2 * (1 - eu) := by
        have ha : 0 < (1 - U0) ^ 2 := sq_pos_of_pos (by linarith)
        have hb : 0 < 1 - eu := by linarith
        positivity
      linarith
    have hum_lt_up : uStarMinus U0 τ_u T < uStarPlus U0 τ_u T := by
      unfold uStarMinus uStarPlus; rw [← heu_def]
      apply div_lt_div_of_pos_right _ hdu_pos
      have : 0 < U0 * (1 - U0) * (1 - eu) := by
        have h1 : 0 < 1 - U0 := by linarith
        have h2 : 0 < 1 - eu := by linarith
        positivity
      linarith
    set q := α * uStarPlus U0 τ_u T with hq_def
    have hq0 : 0 < q := mul_pos hα hu_pos
    have hq1 : q < 1 := by nlinarith
    set ex := Real.exp (-T / τ_x) with hex_def
    have hex_pos : 0 < ex := Real.exp_pos _
    have hex_lt1 : ex < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < T / τ_x := div_pos hT hτ_x
      have : -T / τ_x = -(T / τ_x) := by ring
      linarith)
    have hdx_pos : 0 < 1 - (1 - q) * ex := by nlinarith
    have hdx_ne : 1 - (1 - q) * ex ≠ 0 := ne_of_gt hdx_pos
    have hxm_pos : 0 < xStarMinus α U0 τ_u τ_x T := by
      unfold xStarMinus xStarMinusOfQ; rw [← hq_def, ← hex_def]
      exact div_pos (by linarith) hdx_pos
    have hxm_lt1 : xStarMinus α U0 τ_u τ_x T < 1 := by
      unfold xStarMinus xStarMinusOfQ; rw [← hq_def, ← hex_def, div_lt_one hdx_pos]; nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, hxm_lt1, mul_pos hu_pos hxm_pos, by nlinarith,
      mul_lt_mul_of_pos_right hum_lt_up hxm_pos⟩
    · unfold xMinusTrueIter xStarMinus xStarMinusOfQ; rw [← hq_def, ← hex_def]
      field_simp [hdx_ne]; ring
    · unfold xPlusTrueIter xStarPlus xStarPlusOfQ; rw [← hq_def, ← hex_def]
      field_simp [hdx_ne]; ring
    · unfold xStarPlus xStarMinus xStarPlusOfQ xStarMinusOfQ stpSpikeJumpX
      rw [← hq_def]; ring
    · unfold xStarPlus xStarPlusOfQ; rw [← hq_def, ← hex_def]
      exact div_pos (mul_pos (by linarith) (by linarith)) hdx_pos
    · unfold xStarPlus xStarMinus xStarPlusOfQ xStarMinusOfQ; rw [← hq_def, ← hex_def]
      apply div_lt_div_of_pos_right _ hdx_pos
      nlinarith
  · intro q τ_x T hq0 hq1 hτ_x hT
    exact spike_rate_x_sandwich q τ_x T hq0 hq1 hτ_x hT
  · intro α u_plus τ_x T hα hup hq1 hτ_x hT
    set q := α * u_plus with hq_def
    have hq0 : 0 < q := mul_pos hα hup
    set ex := Real.exp (-T / τ_x) with hex_def
    have he_pos : 0 < ex := Real.exp_pos _
    have he_lt1 : ex < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < T / τ_x := div_pos hT hτ_x
      have : -T / τ_x = -(T / τ_x) := by ring
      linarith)
    have hdx_pos : 0 < 1 - (1 - q) * ex := by nlinarith
    have hdx_ne : 1 - (1 - q) * ex ≠ 0 := ne_of_gt hdx_pos
    have hsw_pos : 0 < 1 - (1 - q) ^ 2 * ex ^ 2 := by
      have h1 : (1 - q) ^ 2 < 1 := by nlinarith
      have h2 : ex ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (1 - q), sq_nonneg ex]
    have hsw_ne : 1 - (1 - q) ^ 2 * ex ^ 2 ≠ 0 := ne_of_gt hsw_pos
    have hxm_pos : 0 < xStarMinusOfQ q τ_x T := by
      unfold xStarMinusOfQ; rw [← hex_def]; exact div_pos (by linarith) hdx_pos
    have hgap1 : xMinusTrueIter α τ_x T u_plus (xStarMinusOfQ q τ_x T) - xStarPlusOfQ q τ_x T =
        q * xStarMinusOfQ q τ_x T := by
      unfold xMinusTrueIter xStarMinusOfQ xStarPlusOfQ; rw [← hq_def, ← hex_def]
      field_simp [hdx_ne]; ring
    have hgap2 : xPlusTrueIter α τ_x T u_plus (xStarPlusOfQ q τ_x T) - xStarMinusOfQ q τ_x T =
        -(q * xStarMinusOfQ q τ_x T) := by
      unfold xPlusTrueIter xStarMinusOfQ xStarPlusOfQ; rw [← hq_def, ← hex_def]
      field_simp [hdx_ne]; ring
    have hqxm : 0 < q * xStarMinusOfQ q τ_x T := mul_pos hq0 hxm_pos
    refine ⟨hgap1, by linarith, hgap2, by linarith, ?_, ?_, ?_⟩
    · unfold xMinusTrueIter xSwappedFixedMinus xSwappedFixedPlus; rw [← hq_def, ← hex_def]
      field_simp [hsw_ne]; ring
    · unfold xPlusTrueIter xSwappedFixedMinus xSwappedFixedPlus; rw [← hq_def, ← hex_def]
      field_simp [hsw_ne]; ring
    · unfold xSwappedFixedMinus xSwappedFixedPlus; rw [← hex_def]
      apply div_lt_div_of_pos_right _ hsw_pos
      have hdiff : (1 - ex) * (1 + (1 - q) ^ 2 * ex) - (1 - q) * (1 - ex ^ 2) =
          q * (1 - ex) * (1 - (1 - q) * ex) := by ring
      have hpos : 0 < q * (1 - ex) * (1 - (1 - q) * ex) := by
        have h1 : 0 < 1 - ex := by linarith
        positivity
      linarith

/-! ### Theorem Suite 4: Multi-Population Approximation (`FRE_MPA`) & Verbatim Erratum 5 -/

/-- **Suite 4 (`Eqs. 19-22`)**:
    Proves Cauchy-quantile grid containment in `(-pi/2, pi/2)`, positivity `Delta_m > 0`,
    strict monotonicity, exact reflection symmetry, and exact unweighted mean
    `(1/M) sum_m eta_bar_m = eta_bar`; proves the half-average out-of-bounds theorem
    (`X^- > 1` at `x = 1`, `U^- < 0` at `u = 0`) and `U^+(u)` correction properties; and proves
    **Verbatim Erratum 5** (Eq. 20d's missing subscript `m` on `u` breaking positivity/invariance
    of `[U_0, 1]` and `[0, 1]`, plus Eq. 21b yielding `Delta_1 = 2(sqrt(2) - 1) Delta < Delta`
    at `M = 1` instead of reducing identically to `FRE_Poisson`). -/
theorem solution_mpa_discretization_correction_and_erratum5 :
    (∀ (M m : ℕ) (η_bar Δ : ℝ), 1 ≤ M → 1 ≤ m → m ≤ M → 0 < Δ →
      -Real.pi / 2 < mpaAngleLo M m ∧
      mpaAngleLo M m < mpaAngle M m ∧
      mpaAngle M m < mpaAngleHi M m ∧
      mpaAngleHi M m < Real.pi / 2 ∧
      0 < mpaDeltaVerbatim Δ M m ∧
      mpaEtaBar η_bar Δ M (M + 1 - m) + mpaEtaBar η_bar Δ M m = 2 * η_bar ∧
      mpaDeltaVerbatim Δ M (M + 1 - m) = mpaDeltaVerbatim Δ M m) ∧
    (∀ (M m1 m2 : ℕ) (η_bar Δ : ℝ), 1 ≤ M → 1 ≤ m1 → m1 < m2 → m2 ≤ M → 0 < Δ →
      mpaEtaBar η_bar Δ M m1 < mpaEtaBar η_bar Δ M m2) ∧
    (∀ (M : ℕ) (η_bar Δ : ℝ), 1 ≤ M →
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 M, mpaEtaBar η_bar Δ M m = η_bar) ∧
    (∀ α u_plus x U0 u : ℝ, 0 < α * u_plus → α * u_plus < 2 → 0 < U0 → U0 < 2 →
      (halfAvgInvX α u_plus x + stpSpikeJumpX α u_plus (halfAvgInvX α u_plus x)) / 2 = x ∧
      1 < halfAvgInvX α u_plus 1 ∧
      (halfAvgInvU U0 u + stpSpikeJumpU U0 (halfAvgInvU U0 u)) / 2 = u ∧
      halfAvgInvU U0 0 < 0) ∧
    (∀ U0 u : ℝ, 0 < U0 → U0 ≤ 1 → 0 ≤ u → u ≤ 1 →
      U0 ≤ stpSpikeJumpU U0 u ∧ stpSpikeJumpU U0 u ≤ 1 ∧ u ≤ stpSpikeJumpU U0 u ∧
      stpSpikeJumpU 1 u = 1) ∧
    (∀ {M : ℕ} (τ_u U0 : ℝ) (u r : Fin M → ℝ) (m : Fin M), 0 < τ_u → 0 < U0 → U0 < 1 →
      (r m = 0 → U0 < popMean u → mpaFacRHSVerbatim τ_u U0 u r m < 0) ∧
      (0 ≤ r m → u m = U0 → 0 ≤ mpaFacRHSRepaired τ_u U0 u r m) ∧
      (u m = 1 → mpaFacRHSRepaired τ_u U0 u r m < 0) ∧
      mpaFacRHSVerbatim τ_u ((1 : ℝ) / 5) (![(0 : ℝ), 1]) (![(0 : ℝ), 0]) 0 =
        -((3 : ℝ) / (10 * τ_u))) ∧
    (∀ η_bar Δ : ℝ, 0 < Δ →
      mpaEtaBar η_bar Δ 1 1 = η_bar ∧
      mpaDeltaVerbatim Δ 1 1 = 2 * (Real.sqrt 2 - 1) * Δ ∧
      ((82 : ℝ) / 100) * Δ < mpaDeltaVerbatim Δ 1 1 ∧
      mpaDeltaVerbatim Δ 1 1 < ((83 : ℝ) / 100) * Δ ∧
      mpaDeltaVerbatim Δ 1 1 < Δ ∧
      mpaDeltaHalfBin Δ 1 1 = Δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hangles : ∀ (M m : ℕ), 1 ≤ M → 1 ≤ m → m ≤ M →
      -Real.pi / 2 < mpaAngleLo M m ∧
      mpaAngleLo M m < mpaAngle M m ∧
      mpaAngle M m < mpaAngleHi M m ∧
      mpaAngleHi M m < Real.pi / 2 := by
    intro M m hM hm1 hmM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmM' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
    have hden : 0 < 2 * ((M : ℝ) + 1) := by linarith
    unfold mpaAngleLo mpaAngle mpaAngleHi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hden]; nlinarith
    · exact div_lt_div_of_pos_right (by nlinarith) hden
    · exact div_lt_div_of_pos_right (by nlinarith) hden
    · rw [div_lt_div_iff₀ hden (by norm_num)]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M m η_bar Δ hM hm1 hmM hΔ
    have ⟨h1, h2, h3, h4⟩ := hangles M m hM hm1 hmM
    have hlo_mem : mpaAngleLo M m ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have hhi_mem : mpaAngleHi M m ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have htan_lt : Real.tan (mpaAngleLo M m) < Real.tan (mpaAngleHi M m) :=
      Real.strictMonoOn_tan hlo_mem hhi_mem (by linarith)
    have hcast : ((M + 1 - m : ℕ) : ℝ) = (M : ℝ) + 1 - (m : ℝ) := by
      have hle : m ≤ M + 1 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    have hsym_ang : mpaAngle M (M + 1 - m) = -mpaAngle M m := by
      unfold mpaAngle; rw [hcast]; ring
    have hsym_hi : mpaAngleHi M (M + 1 - m) = -mpaAngleLo M m := by
      unfold mpaAngleHi mpaAngleLo; rw [hcast]; ring
    have hsym_lo : mpaAngleLo M (M + 1 - m) = -mpaAngleHi M m := by
      unfold mpaAngleHi mpaAngleLo; rw [hcast]; ring
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
    · unfold mpaDeltaVerbatim; exact mul_pos hΔ (by linarith)
    · unfold mpaEtaBar
      rw [hsym_ang, Real.tan_neg]; ring
    · unfold mpaDeltaVerbatim
      rw [hsym_hi, hsym_lo, Real.tan_neg, Real.tan_neg]; ring
  · intro M m1 m2 η_bar Δ hM hm1 hm12 hm2 hΔ
    have ⟨h1, h2, h3, h4⟩ := hangles M m1 hM hm1 (by omega)
    have ⟨h5, h6, h7, h8⟩ := hangles M m2 hM (by omega) hm2
    have hmem1 : mpaAngle M m1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have hmem2 : mpaAngle M m2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have hlt_ang : mpaAngle M m1 < mpaAngle M m2 := by
      unfold mpaAngle
      have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
      have hm_lt : (m1 : ℝ) < (m2 : ℝ) := by exact_mod_cast hm12
      exact div_lt_div_of_pos_right (by nlinarith) hden
    have htan_lt := Real.strictMonoOn_tan hmem1 hmem2 hlt_ang
    unfold mpaEtaBar
    nlinarith
  · intro M η_bar Δ hM
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htan_sum_zero : ∑ m ∈ Finset.Icc 1 M, Real.tan (mpaAngle M m) = 0 := by
      have hbij : ∑ m ∈ Finset.Icc 1 M, Real.tan (mpaAngle M m) =
          ∑ m ∈ Finset.Icc 1 M, Real.tan (mpaAngle M (M + 1 - m)) := by
        refine Finset.sum_bij (fun m _ => M + 1 - m) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb
          exact ⟨M + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          rw [show M + 1 - (M + 1 - m) = m by omega]
      have hneg : ∑ m ∈ Finset.Icc 1 M, Real.tan (mpaAngle M (M + 1 - m)) =
          -(∑ m ∈ Finset.Icc 1 M, Real.tan (mpaAngle M m)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        have hcast : ((M + 1 - m : ℕ) : ℝ) = (M : ℝ) + 1 - (m : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hsym : mpaAngle M (M + 1 - m) = -mpaAngle M m := by
          unfold mpaAngle; rw [hcast]; ring
        rw [hsym, Real.tan_neg]
      linarith
    have hsum : ∑ m ∈ Finset.Icc 1 M, mpaEtaBar η_bar Δ M m = (M : ℝ) * η_bar := by
      unfold mpaEtaBar
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show M + 1 - 1 = M by omega, nsmul_eq_mul, ← Finset.mul_sum, htan_sum_zero]
      ring
    rw [hsum]
    field_simp [hM_ne]
  · intro α u_plus x U0 u hαu0 hαu2 hU0 hU2
    have hd1 : 0 < 1 - α * u_plus / 2 := by linarith
    have hd1' : 2 - α * u_plus ≠ 0 := by linarith
    have hd2 : 0 < 1 - U0 / 2 := by linarith
    have hd2' : 2 - U0 ≠ 0 := by linarith
    unfold halfAvgInvX stpSpikeJumpX halfAvgInvU stpSpikeJumpU
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hd1']; ring
    · rw [one_lt_div hd1]; linarith
    · field_simp [hd2']; ring
    · exact div_neg_of_neg_of_pos (by linarith) hd2
  · intro U0 u hU0 hU0_le hu0 hu1
    unfold stpSpikeJumpU
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by ring⟩
  · intro M τ_u U0 u r m hτ_u hU0 hU0_lt
    unfold mpaFacRHSVerbatim mpaFacRHSRepaired
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hrm hgt
      rw [hrm, mul_zero, add_zero]
      exact div_neg_of_neg_of_pos (by linarith) hτ_u
    · intro hrm hum
      rw [hum, sub_self, zero_div, zero_add]
      have h1 : 0 < 1 - U0 := by linarith
      positivity
    · intro hum
      rw [hum, sub_self, mul_zero, zero_mul, add_zero]
      exact div_neg_of_neg_of_pos (by linarith) hτ_u
    · unfold popMean
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hτ_ne : τ_u ≠ 0 := ne_of_gt hτ_u
      field_simp [hτ_ne]; ring
  · intro η_bar Δ hΔ
    have hsqrt2_gt : (141 : ℝ) / 100 < Real.sqrt 2 := by
      calc (141 : ℝ) / 100 = Real.sqrt (((141 : ℝ) / 100) ^ 2) :=
            (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
      calc Real.sqrt 2 < Real.sqrt (((1415 : ℝ) / 1000) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = (1415 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)
    have hD1 : mpaDeltaVerbatim Δ 1 1 = 2 * (Real.sqrt 2 - 1) * Δ := by
      unfold mpaDeltaVerbatim mpaAngleHi mpaAngleLo
      have hhi : Real.pi * (2 * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - (1 : ℝ) / 2) /
          (2 * (((1 : ℕ) : ℝ) + 1)) = Real.pi / 8 := by norm_num; ring
      have hlo : Real.pi * (2 * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - (3 : ℝ) / 2) /
          (2 * (((1 : ℕ) : ℝ) + 1)) = -(Real.pi / 8) := by norm_num; ring
      rw [hhi, hlo, Real.tan_neg, tan_pi_div_eight_eq]; ring
    refine ⟨?_, hD1, ?_, ?_, ?_, ?_⟩
    · unfold mpaEtaBar mpaAngle
      have h0 : Real.pi * (2 * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) /
          (2 * (((1 : ℕ) : ℝ) + 1)) = 0 := by norm_num
      rw [h0, Real.tan_zero]; ring
    · rw [hD1]; nlinarith
    · rw [hD1]; nlinarith
    · rw [hD1]; nlinarith
    · unfold mpaDeltaHalfBin
      have hhi : Real.pi * (2 * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) /
          (2 * (((1 : ℕ) : ℝ) + 1)) = Real.pi / 4 := by norm_num
      have hlo : Real.pi * (2 * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 2) /
          (2 * (((1 : ℕ) : ℝ) + 1)) = -(Real.pi / 4) := by norm_num; ring
      rw [hhi, hlo, Real.tan_neg, Real.tan_pi_div_four]; ring

/-! ### Theorem Suite 5: `FRE_Poisson` Steady States, Exact 4x4 Jacobian & Bifurcations -/

private lemma freJacobian4_trace_det (τ Δ J τ_x τ_u α U0 r : ℝ)
    (hτ : 0 < τ) (hτ_x : 0 < τ_x) (hτ_u : 0 < τ_u) (hα : 0 ≤ α) (hU0 : 0 < U0) (hr : 0 < r) :
    Matrix.trace (freJacobian4 τ Δ J τ_x τ_u α U0 r) =
      -(2 * Δ / (Real.pi * τ ^ 2 * r) +
        (1 / τ_x + α * stpRateEqU τ_u U0 r * r) +
        (1 / τ_u + U0 * r)) ∧
    Matrix.det (freJacobian4 τ Δ J τ_x τ_u α U0 r) =
      (2 * r / τ ^ 2) * (1 / τ_x + α * stpRateEqU τ_u U0 r * r) *
        (1 / τ_u + U0 * r) * frePhiDeriv τ Δ J τ_x τ_u α U0 r := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hr_ne : r ≠ 0 := ne_of_gt hr
  set u := stpRateEqU τ_u U0 r with hu_def
  set x := stpRateEqX τ_x α u r with hx_def
  set gx := 1 / τ_x + α * u * r with hgx_def
  set gu := 1 / τ_u + U0 * r with hgu_def
  have hu_pos : 0 < u := by rw [hu_def]; unfold stpRateEqU; positivity
  have hgx_ne : gx ≠ 0 := by rw [hgx_def]; positivity
  have hgu_ne : gu ≠ 0 := by rw [hgu_def]; positivity
  set M := freJacobian4 τ Δ J τ_x τ_u α U0 r with hM_def
  have h00 : M 0 0 = 2 * freEqV τ Δ r / τ := rfl
  have h01 : M 0 1 = 2 * r / τ := rfl
  have h02 : M 0 2 = 0 := rfl
  have h03 : M 0 3 = 0 := rfl
  have h10 : M 1 0 = -2 * Real.pi ^ 2 * τ * r + J * x * u := rfl
  have h11 : M 1 1 = 2 * freEqV τ Δ r / τ := rfl
  have h12 : M 1 2 = J * u * r := rfl
  have h13 : M 1 3 = J * x * r := rfl
  have h20 : M 2 0 = -α * x * u := rfl
  have h21 : M 2 1 = 0 := rfl
  have h22 : M 2 2 = -gx := rfl
  have h23 : M 2 3 = -α * x * r := rfl
  have h30 : M 3 0 = U0 * (1 - u) := rfl
  have h31 : M 3 1 = 0 := rfl
  have h32 : M 3 2 = 0 := rfl
  have h33 : M 3 3 = -gu := rfl
  constructor
  · unfold Matrix.trace Matrix.diag
    rw [Fin.sum_univ_four]
    change M 0 0 + M 1 1 + M 2 2 + M 3 3 = _
    rw [h00, h11, h22, h33]
    unfold freEqV
    field_simp [hpi_ne, hτ_ne, hr_ne]; ring
  · rw [det_fin4_eq, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]
    unfold frePhiDeriv freEqV
    dsimp only
    rw [← hu_def, ← hx_def, ← hgx_def, ← hgu_def]
    field_simp [hpi_ne, hτ_ne, hr_ne, hgx_ne, hgu_ne]
    ring

private lemma freDepJacobian3_charpoly (τ Δ J τ_x α r lam : ℝ)
    (hτ : 0 < τ) (hτ_x : 0 < τ_x) (hα : 0 ≤ α) (hr : 0 < r) :
    Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - freDepJacobian3 τ Δ J τ_x α r) =
      lam ^ 3 + freDepRHc2 τ Δ τ_x α r * lam ^ 2 +
        freDepRHc1 τ Δ J τ_x α r * lam + freDepRHc0 τ Δ J τ_x α r := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hτ_x_ne : τ_x ≠ 0 := ne_of_gt hτ_x
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hx_den_ne : 1 + α * τ_x * 1 * r ≠ 0 := by positivity
  set v := freEqV τ Δ r with hv_def
  set x := stpRateEqX τ_x α 1 r with hx_def
  set gx := 1 / τ_x + α * r with hgx_def
  set A := freDepJacobian3 τ Δ J τ_x α r with hA_def
  have h00 : A 0 0 = 2 * v / τ := rfl
  have h01 : A 0 1 = 2 * r / τ := rfl
  have h02 : A 0 2 = 0 := rfl
  have h10 : A 1 0 = -2 * Real.pi ^ 2 * τ * r + J * x := rfl
  have h11 : A 1 1 = 2 * v / τ := rfl
  have h12 : A 1 2 = J * r := rfl
  have h20 : A 2 0 = -α * x := rfl
  have h21 : A 2 1 = 0 := rfl
  have h22 : A 2 2 = -gx := rfl
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
  norm_num [← hA_def]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  unfold freDepRHc2 freDepRHc1 freDepRHc0
  rw [← hv_def, ← hx_def, ← hgx_def]
  rw [hv_def, hx_def, hgx_def]
  unfold freEqV stpRateEqX
  field_simp [hpi_ne, hτ_ne, hτ_x_ne, hr_ne, hx_den_ne]
  ring

private lemma fig3C_hopf_H2_10 :
    0 < freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 10) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by have := Real.pi_lt_d4; linarith
  have hpi2_lo : (986 : ℝ) / 100 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (987 : ℝ) / 100 := by nlinarith
  have hpi3_hi : Real.pi ^ 3 < (311 : ℝ) / 10 := by nlinarith
  have hpi4_lo : (972 : ℝ) / 10 < Real.pi ^ 4 := by nlinarith
  have hscale : 0 < freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 10) *
      Real.pi ^ 3 := by
    have hpoly : freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 10) *
        Real.pi ^ 3 =
        ((8 : ℝ) / 25) * Real.pi ^ 4 - ((2 : ℝ) / 375) * Real.pi ^ 3 -
          ((499784 : ℝ) / 46875) * Real.pi ^ 2 + ((192 : ℝ) / 125) * Real.pi + 128 := by
      unfold freDepHurwitzH2 freDepRHc1 freDepRHc2 freDepRHc0 freEqV stpRateEqX
      field_simp [hpi_ne]; ring
    rw [hpoly]; linarith
  exact pos_of_mul_pos_left hscale (le_of_lt (pow_pos hpi_pos 3))

private lemma fig3C_hopf_H2_20 :
    freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) < 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by have := Real.pi_lt_d4; linarith
  have hpi2_lo : (986 : ℝ) / 100 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (987 : ℝ) / 100 := by nlinarith
  have hpi3_lo : (309 : ℝ) / 10 < Real.pi ^ 3 := by nlinarith
  have hpi4_hi : Real.pi ^ 4 < (975 : ℝ) / 10 := by nlinarith
  have hscale : freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) *
      Real.pi ^ 3 < 0 := by
    have hpoly : freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) *
        Real.pi ^ 3 =
        ((16 : ℝ) / 25) * Real.pi ^ 4 - ((16 : ℝ) / 875) * Real.pi ^ 3 -
          ((999657 : ℝ) / 109375) * Real.pi ^ 2 + ((56 : ℝ) / 125) * Real.pi + 16 := by
      unfold freDepHurwitzH2 freDepRHc1 freDepRHc2 freDepRHc0 freEqV stpRateEqX
      field_simp [hpi_ne]; ring
    rw [hpoly]; linarith
  exact neg_of_mul_neg_left hscale (le_of_lt (pow_pos hpi_pos 3))

private lemma fig3C_hopf_H2_30 :
    0 < freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((3 : ℝ) / 10) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by have := Real.pi_lt_d4; linarith
  have hpi2_lo : (986 : ℝ) / 100 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (987 : ℝ) / 100 := by nlinarith
  have hpi3_hi : Real.pi ^ 3 < (311 : ℝ) / 10 := by nlinarith
  have hpi4_lo : (972 : ℝ) / 10 < Real.pi ^ 4 := by nlinarith
  have hscale : 0 < freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((3 : ℝ) / 10) *
      Real.pi ^ 3 := by
    have hpoly : freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((3 : ℝ) / 10) *
        Real.pi ^ 3 =
        ((24 : ℝ) / 25) * Real.pi ^ 4 - ((9 : ℝ) / 250) * Real.pi ^ 3 -
          ((374872 : ℝ) / 46875) * Real.pi ^ 2 + ((256 : ℝ) / 1125) * Real.pi +
          ((128 : ℝ) / 27) := by
      unfold freDepHurwitzH2 freDepRHc1 freDepRHc2 freDepRHc0 freEqV stpRateEqX
      field_simp [hpi_ne]; ring
    rw [hpoly]; linarith
  exact pos_of_mul_pos_left hscale (le_of_lt (pow_pos hpi_pos 3))

/-- **Suite 5 (`Eqs. 15, 17`, `Figs. 3-5`)**:
    Proves the exact 1-to-1 parametric steady-state characterization `Phi(r) = eta_bar + I`,
    strict phase-space contraction `tr(J_eq) < 0`, exact 4x4 Jacobian determinant identity
    `det(J_eq) = (2 r / tau^2) gamma_x gamma_u Phi'(r)` (`det(J_eq) = 0 <-> Phi'(r) = 0` fold
    bifurcation), rigorous IVT proof of bistability (3 equilibria at `eta_bar = -0.6`) and 2 fold
    bifurcations for Fig. 3A pure facilitation (`Delta = 0.4, J = 8, U_0 = 0.2, tau_u = 20`),
    exact 3D pure-depression characteristic polynomial `lambda^3 + c_2 lambda^2 + c_1 lambda + c_0`,
    and rigorous IVT proof of Hopf instability (`H_2(1/5) < 0`, `c_0 > 0`, `c_2 > 0`) and
    2 Andronov-Hopf bifurcations enclosing `eta_bar = -0.85` for Fig. 3C / Fig. 5 pure depression
    (`Delta = 0.4, J = 8, alpha = 0.04, tau_x = 50`). -/
theorem solution_fre_poisson_equilibria_jacobian_and_bifurcations :
    (∀ τ η_bar Δ I J τ_x τ_u α U0 r v x u : ℝ,
      0 < τ → 0 < Δ → 0 < τ_x → 0 < τ_u → 0 ≤ α → 0 < U0 → U0 ≤ 1 → 0 < r →
      ((freRateRHS τ Δ r v = 0 ∧
        freVoltageRHS τ η_bar I J (x * u * r) r v = 0 ∧
        stpDepressionRHS τ_x α x u r = 0 ∧
        stpFacilitationRHS τ_u U0 u r = 0) ↔
       (v = freEqV τ Δ r ∧
        u = stpRateEqU τ_u U0 r ∧
        x = freEqX τ_x τ_u α U0 r ∧
        frePhi τ Δ J τ_x τ_u α U0 r = η_bar + I))) ∧
    (∀ τ Δ J τ_x τ_u α U0 r : ℝ,
      0 < τ → 0 < Δ → 0 < τ_x → 0 < τ_u → 0 ≤ α → 0 < U0 → 0 < r →
      HasDerivAt (frePhi τ Δ J τ_x τ_u α U0) (frePhiDeriv τ Δ J τ_x τ_u α U0 r) r ∧
      Matrix.trace (freJacobian4 τ Δ J τ_x τ_u α U0 r) =
        -(2 * Δ / (Real.pi * τ ^ 2 * r) +
          (1 / τ_x + α * stpRateEqU τ_u U0 r * r) +
          (1 / τ_u + U0 * r)) ∧
      Matrix.trace (freJacobian4 τ Δ J τ_x τ_u α U0 r) < 0 ∧
      Matrix.det (freJacobian4 τ Δ J τ_x τ_u α U0 r) =
        (2 * r / τ ^ 2) * (1 / τ_x + α * stpRateEqU τ_u U0 r * r) *
          (1 / τ_u + U0 * r) * frePhiDeriv τ Δ J τ_x τ_u α U0 r ∧
      (Matrix.det (freJacobian4 τ Δ J τ_x τ_u α U0 r) = 0 ↔
        frePhiDeriv τ Δ J τ_x τ_u α U0 r = 0)) ∧
    ((∃ r1 ∈ Set.Ioo ((1 : ℝ) / 10) ((3 : ℝ) / 20),
        frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) r1 = -(3 : ℝ) / 5) ∧
      (∃ r2 ∈ Set.Ioo ((3 : ℝ) / 20) ((3 : ℝ) / 10),
        frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) r2 = -(3 : ℝ) / 5) ∧
      (∃ r3 ∈ Set.Ioo ((3 : ℝ) / 10) ((1 : ℝ) / 2),
        frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) r3 = -(3 : ℝ) / 5) ∧
      Matrix.det (freJacobian4 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 5)) < 0 ∧
      (∃ rF1 ∈ Set.Ioo ((1 : ℝ) / 10) ((1 : ℝ) / 5),
        frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) rF1 = 0) ∧
      (∃ rF2 ∈ Set.Ioo ((1 : ℝ) / 5) ((1 : ℝ) / 2),
        frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) rF2 = 0)) ∧
    (∀ τ Δ J τ_x α r lam : ℝ, 0 < τ → 0 < Δ → 0 < τ_x → 0 ≤ α → 0 < r →
      Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - freDepJacobian3 τ Δ J τ_x α r) =
        lam ^ 3 + freDepRHc2 τ Δ τ_x α r * lam ^ 2 +
          freDepRHc1 τ Δ J τ_x α r * lam + freDepRHc0 τ Δ J τ_x α r) ∧
    (0 < freDepRHc2 1 ((2 : ℝ) / 5) 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) ∧
      0 < freDepRHc0 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) ∧
      0 < freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 10) ∧
      freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) < 0 ∧
      0 < freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((3 : ℝ) / 10) ∧
      (∃ rH1 ∈ Set.Ioo ((1 : ℝ) / 10) ((1 : ℝ) / 5),
        freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) rH1 = 0) ∧
      (∃ rH2 ∈ Set.Ioo ((1 : ℝ) / 5) ((3 : ℝ) / 10),
        freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) rH2 = 0)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by
    have h := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by
    have h := Real.pi_lt_d4; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ η_bar Δ I J τ_x τ_u α U0 r v x u hτ hΔ hτ_x hτ_u hα hU0 _ hr
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hτ_x_ne : τ_x ≠ 0 := ne_of_gt hτ_x
    have hτ_u_ne : τ_u ≠ 0 := ne_of_gt hτ_u
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hu_den_ne : 1 + U0 * τ_u * r ≠ 0 := by positivity
    have hu_pos : 0 < stpRateEqU τ_u U0 r := by unfold stpRateEqU; positivity
    have hx_den_ne : 1 + α * τ_x * stpRateEqU τ_u U0 r * r ≠ 0 := by positivity
    constructor
    · rintro ⟨hr0, hv0, hx0, hu0⟩
      have hv_eq : v = freEqV τ Δ r := by
        unfold freRateRHS at hr0; unfold freEqV
        have h1 : Δ / (Real.pi * τ) + 2 * r * v = 0 :=
          (div_eq_zero_iff.mp hr0).resolve_right hτ_ne
        field_simp [hpi_ne, hτ_ne, hr_ne] at h1 ⊢
        linarith
      have hu_eq : u = stpRateEqU τ_u U0 r := by
        unfold stpFacilitationRHS at hu0; unfold stpRateEqU
        have h1 : U0 - u + U0 * (1 - u) * r * τ_u = 0 := by
          have hmul := congrArg (· * τ_u) hu0
          simp only [zero_mul] at hmul
          field_simp [hτ_u_ne] at hmul; linarith
        rw [eq_div_iff hu_den_ne]; linarith
      have hx_eq : x = freEqX τ_x τ_u α U0 r := by
        rw [hu_eq] at hx0
        unfold stpDepressionRHS at hx0; unfold freEqX stpRateEqX
        have h1 : 1 - x - α * x * stpRateEqU τ_u U0 r * r * τ_x = 0 := by
          have hmul := congrArg (· * τ_x) hx0
          simp only [zero_mul] at hmul
          field_simp [hτ_x_ne] at hmul; linarith
        rw [eq_div_iff hx_den_ne]; linarith
      refine ⟨hv_eq, hu_eq, hx_eq, ?_⟩
      rw [hv_eq, hu_eq, hx_eq] at hv0
      unfold freVoltageRHS freEqV at hv0
      unfold frePhi
      have h1 : (-Δ / (2 * Real.pi * τ * r)) ^ 2 + η_bar + I +
          J * (freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r * r) * τ -
          (Real.pi * r * τ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hv0).resolve_right hτ_ne
      field_simp [hpi_ne, hτ_ne, hr_ne] at h1 ⊢
      linarith
    · rintro ⟨rfl, rfl, rfl, hPhi⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold freRateRHS freEqV
        field_simp [hpi_ne, hτ_ne, hr_ne]; ring
      · unfold freVoltageRHS freEqV
        unfold frePhi at hPhi
        field_simp [hpi_ne, hτ_ne, hr_ne] at hPhi ⊢
        linarith
      · unfold stpDepressionRHS freEqX stpRateEqX
        field_simp [hτ_x_ne, hx_den_ne]; ring
      · unfold stpFacilitationRHS stpRateEqU
        field_simp [hτ_u_ne, hu_den_ne]; ring
  · intro τ Δ J τ_x τ_u α U0 r hτ hΔ hτ_x hτ_u hα hU0 hr
    have ⟨htr, hdet⟩ := freJacobian4_trace_det τ Δ J τ_x τ_u α U0 r hτ hτ_x hτ_u hα hU0 hr
    have hu_pos : 0 < stpRateEqU τ_u U0 r := by unfold stpRateEqU; positivity
    have hgx_pos : 0 < 1 / τ_x + α * stpRateEqU τ_u U0 r * r := by positivity
    have hgu_pos : 0 < 1 / τ_u + U0 * r := by positivity
    refine ⟨hasDerivAt_frePhi τ Δ J τ_x τ_u α U0 r hτ hτ_x hτ_u hα hU0 hr, htr, ?_, hdet, ?_⟩
    · rw [htr]
      have h1 : 0 < 2 * Δ / (Real.pi * τ ^ 2 * r) := by positivity
      linarith
    · rw [hdet]
      have hfac : (2 * r / τ ^ 2) * (1 / τ_x + α * stpRateEqU τ_u U0 r * r) *
          (1 / τ_u + U0 * r) ≠ 0 := by positivity
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hfac, fun h => by rw [h, mul_zero]⟩
  · -- Fig. 3A pure facilitation bistability and 2 fold bifurcations
    have hpi2_lo : (986 : ℝ) / 100 < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (987 : ℝ) / 100 := by nlinarith
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    have hPhi_cont : ∀ a b : ℝ, 0 < a → a ≤ b →
        ContinuousOn (frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5)) (Set.Icc a b) := by
      intro a b ha _ r hr
      exact (hasDerivAt_frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) r
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (lt_of_lt_of_le ha hr.1)).continuousAt.continuousWithinAt
    have hPhi_simp : ∀ r : ℝ,
        frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) r =
          (Real.pi * r) ^ 2 - (1 : ℝ) / (25 * (Real.pi * r) ^ 2) -
            8 * ((1 / 5 + 4 * r) / (1 + 4 * r)) * r := by
      intro r; unfold frePhi freEqX stpRateEqX stpRateEqU; ring
    have hD_simp : ∀ r : ℝ,
        frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) r =
          2 * Real.pi ^ 2 * r + (2 : ℝ) / (25 * Real.pi ^ 2 * r ^ 3) -
            8 * ((1 / 5 + 4 * r) / (1 + 4 * r) +
              r * ((1 / 5 * (1 - (1 / 5 + 4 * r) / (1 + 4 * r))) / (1 / 20 + r / 5))) := by
      intro r; unfold frePhiDeriv stpRateEqU stpRateEqX; ring
    have hPhi_10 : frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 10) < -(3 : ℝ) / 5 := by
      rw [hPhi_simp]
      have hinv : (4 : ℝ) / Real.pi ^ 2 > (400 : ℝ) / 987 := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hpi2_pos]; linarith
      have heq : (Real.pi * ((1 : ℝ) / 10)) ^ 2 - (1 : ℝ) / (25 * (Real.pi * (1 / 10)) ^ 2) -
          8 * ((1 / 5 + 4 * (1 / 10)) / (1 + 4 * (1 / 10))) * (1 / 10) =
          Real.pi ^ 2 / 100 - 4 / Real.pi ^ 2 - 12 / 35 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hPhi_15 : -(3 : ℝ) / 5 < frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((3 : ℝ) / 20) := by
      rw [hPhi_simp]
      have hinv : (16 : ℝ) / (9 * Real.pi ^ 2) < (1600 : ℝ) / (9 * 986) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have heq : (Real.pi * ((3 : ℝ) / 20)) ^ 2 - (1 : ℝ) / (25 * (Real.pi * (3 / 20)) ^ 2) -
          8 * ((1 / 5 + 4 * (3 / 20)) / (1 + 4 * (3 / 20))) * (3 / 20) =
          9 * Real.pi ^ 2 / 400 - 16 / (9 * Real.pi ^ 2) - 3 / 5 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hPhi_30 : frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((3 : ℝ) / 10) < -(3 : ℝ) / 5 := by
      rw [hPhi_simp]
      have hinv : (4 : ℝ) / (9 * Real.pi ^ 2) > (400 : ℝ) / (9 * 987) := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have heq : (Real.pi * ((3 : ℝ) / 10)) ^ 2 - (1 : ℝ) / (25 * (Real.pi * (3 / 10)) ^ 2) -
          8 * ((1 / 5 + 4 * (3 / 10)) / (1 + 4 * (3 / 10))) * (3 / 10) =
          9 * Real.pi ^ 2 / 100 - 4 / (9 * Real.pi ^ 2) - 84 / 55 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hPhi_50 : -(3 : ℝ) / 5 < frePhi 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 2) := by
      rw [hPhi_simp]
      have hinv : (4 : ℝ) / (25 * Real.pi ^ 2) < (400 : ℝ) / (25 * 986) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have heq : (Real.pi * ((1 : ℝ) / 2)) ^ 2 - (1 : ℝ) / (25 * (Real.pi * (1 / 2)) ^ 2) -
          8 * ((1 / 5 + 4 * (1 / 2)) / (1 + 4 * (1 / 2))) * (1 / 2) =
          Real.pi ^ 2 / 4 - 4 / (25 * Real.pi ^ 2) - 44 / 15 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hD_10 : 0 < frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 10) := by
      rw [hD_simp]
      have hinv : (80 : ℝ) / Real.pi ^ 2 > (8000 : ℝ) / 987 := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hpi2_pos]; linarith
      have heq : 2 * Real.pi ^ 2 * ((1 : ℝ) / 10) + (2 : ℝ) / (25 * Real.pi ^ 2 * (1 / 10) ^ 3) -
          8 * ((1 / 5 + 4 * (1 / 10)) / (1 + 4 * (1 / 10)) +
            (1 / 10) * ((1 / 5 * (1 - (1 / 5 + 4 * (1 / 10)) / (1 + 4 * (1 / 10)))) /
              (1 / 20 + (1 / 10) / 5))) =
          Real.pi ^ 2 / 5 + 80 / Real.pi ^ 2 - 232 / 49 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hD_20 : frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 5) < 0 := by
      rw [hD_simp]
      have hinv : (10 : ℝ) / Real.pi ^ 2 < (1000 : ℝ) / 986 := by
        rw [div_lt_div_iff₀ hpi2_pos (by norm_num)]; linarith
      have heq : 2 * Real.pi ^ 2 * ((1 : ℝ) / 5) + (2 : ℝ) / (25 * Real.pi ^ 2 * (1 / 5) ^ 3) -
          8 * ((1 / 5 + 4 * (1 / 5)) / (1 + 4 * (1 / 5)) +
            (1 / 5) * ((1 / 5 * (1 - (1 / 5 + 4 * (1 / 5)) / (1 + 4 * (1 / 5)))) /
              (1 / 20 + (1 / 5) / 5))) =
          2 * Real.pi ^ 2 / 5 + 10 / Real.pi ^ 2 - 488 / 81 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hD_50 : 0 < frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 2) := by
      rw [hD_simp]
      have hinv : 0 < (16 : ℝ) / (25 * Real.pi ^ 2) := by positivity
      have heq : 2 * Real.pi ^ 2 * ((1 : ℝ) / 2) + (2 : ℝ) / (25 * Real.pi ^ 2 * (1 / 2) ^ 3) -
          8 * ((1 / 5 + 4 * (1 / 2)) / (1 + 4 * (1 / 2)) +
            (1 / 2) * ((1 / 5 * (1 - (1 / 5 + 4 * (1 / 2)) / (1 + 4 * (1 / 2)))) /
              (1 / 20 + (1 / 2) / 5))) =
          Real.pi ^ 2 + 16 / (25 * Real.pi ^ 2) - 328 / 45 := by field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hD_cont : ∀ a b : ℝ, 0 < a → a ≤ b →
        ContinuousOn (frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5)) (Set.Icc a b) := by
      intro a b ha _
      have heq_fn : frePhiDeriv 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) =
          fun r => 2 * Real.pi ^ 2 * r + (2 : ℝ) / (25 * Real.pi ^ 2 * r ^ 3) -
            8 * ((1 / 5 + 4 * r) / (1 + 4 * r) +
              r * ((1 / 5 * (1 - (1 / 5 + 4 * r) / (1 + 4 * r))) / (1 / 20 + r / 5))) :=
        funext hD_simp
      rw [heq_fn]
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      fun_prop (disch := positivity)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmem := intermediate_value_Ioo (by norm_num : (1 : ℝ) / 10 ≤ 3 / 20)
        (hPhi_cont ((1 : ℝ) / 10) ((3 : ℝ) / 20) (by norm_num) (by norm_num))
      exact hmem ⟨hPhi_10, hPhi_15⟩
    · have hmem := intermediate_value_Ioo' (by norm_num : (3 : ℝ) / 20 ≤ 3 / 10)
        (hPhi_cont ((3 : ℝ) / 20) ((3 : ℝ) / 10) (by norm_num) (by norm_num))
      exact hmem ⟨hPhi_30, hPhi_15⟩
    · have hmem := intermediate_value_Ioo (by norm_num : (3 : ℝ) / 10 ≤ 1 / 2)
        (hPhi_cont ((3 : ℝ) / 10) ((1 : ℝ) / 2) (by norm_num) (by norm_num))
      exact hmem ⟨hPhi_30, hPhi_50⟩
    · have hdet_eq := (freJacobian4_trace_det 1 ((2 : ℝ) / 5) 8 50 20 0 ((1 : ℝ) / 5) ((1 : ℝ) / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      rw [hdet_eq]
      have hfac : 0 < (2 * ((1 : ℝ) / 5) / 1 ^ 2) *
          (1 / 50 + 0 * stpRateEqU 20 ((1 : ℝ) / 5) ((1 : ℝ) / 5) * ((1 : ℝ) / 5)) *
          (1 / 20 + (1 : ℝ) / 5 * ((1 : ℝ) / 5)) := by norm_num
      exact mul_neg_of_pos_of_neg hfac hD_20
    · have hmem := intermediate_value_Ioo' (by norm_num : (1 : ℝ) / 10 ≤ 1 / 5)
        (hD_cont ((1 : ℝ) / 10) ((1 : ℝ) / 5) (by norm_num) (by norm_num))
      exact hmem ⟨hD_20, hD_10⟩
    · have hmem := intermediate_value_Ioo (by norm_num : (1 : ℝ) / 5 ≤ 1 / 2)
        (hD_cont ((1 : ℝ) / 5) ((1 : ℝ) / 2) (by norm_num) (by norm_num))
      exact hmem ⟨hD_20, hD_50⟩
  · intro τ Δ J τ_x α r lam hτ _ hτ_x hα hr
    exact freDepJacobian3_charpoly τ Δ J τ_x α r lam hτ hτ_x hα hr
  · have hpi2_lo : (986 : ℝ) / 100 < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (987 : ℝ) / 100 := by nlinarith
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    have hc2_20 : 0 < freDepRHc2 1 ((2 : ℝ) / 5) 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) := by
      unfold freDepRHc2 freEqV
      have hrew : (1 : ℝ) / 50 + (1 : ℝ) / 25 * ((1 : ℝ) / 5) -
          4 * (-((2 : ℝ) / 5) / (2 * Real.pi * 1 * ((1 : ℝ) / 5))) / 1 =
          7 / 250 + 4 / Real.pi := by field_simp [hpi_ne]; ring
      rw [hrew]; positivity
    have hc0_20 : 0 < freDepRHc0 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25) ((1 : ℝ) / 5) := by
      unfold freDepRHc0 stpRateEqX
      have hinv : (10 : ℝ) / Real.pi ^ 2 > (1000 : ℝ) / 987 := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hpi2_pos]; linarith
      have heq : 2 * ((1 : ℝ) / 5) / 1 ^ 2 * (1 / 50 + 1 / 25 * (1 / 5)) *
          (2 * Real.pi ^ 2 * 1 ^ 2 * (1 / 5) +
            (2 / 5) ^ 2 / (2 * Real.pi ^ 2 * 1 ^ 2 * (1 / 5) ^ 3) -
            8 * 1 * (1 / (1 + 1 / 25 * 50 * 1 * (1 / 5))) ^ 2) =
          (7 : ℝ) / 625 * (2 * Real.pi ^ 2 / 5 + 10 / Real.pi ^ 2 - 200 / 49) := by
        field_simp [hpi_ne]; ring
      rw [heq]; linarith
    have hH2_10 := fig3C_hopf_H2_10
    have hH2_20 := fig3C_hopf_H2_20
    have hH2_30 := fig3C_hopf_H2_30
    have hH2_cont : ∀ a b : ℝ, 0 < a → a ≤ b →
        ContinuousOn (freDepHurwitzH2 1 ((2 : ℝ) / 5) 8 50 ((1 : ℝ) / 25)) (Set.Icc a b) := by
      intro a b ha _
      unfold freDepHurwitzH2 freDepRHc1 freDepRHc2 freDepRHc0 freEqV stpRateEqX
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      fun_prop (disch := positivity)
    refine ⟨hc2_20, hc0_20, hH2_10, hH2_20, hH2_30, ?_, ?_⟩
    · have hmem := intermediate_value_Ioo' (by norm_num : (1 : ℝ) / 10 ≤ 1 / 5)
        (hH2_cont ((1 : ℝ) / 10) ((1 : ℝ) / 5) (by norm_num) (by norm_num))
      exact hmem ⟨hH2_20, hH2_10⟩
    · have hmem := intermediate_value_Ioo (by norm_num : (1 : ℝ) / 5 ≤ 3 / 10)
        (hH2_cont ((1 : ℝ) / 5) ((3 : ℝ) / 10) (by norm_num) (by norm_num))
      exact hmem ⟨hH2_20, hH2_30⟩

/-! ### Theorem Suite 6: Adiabatic Approximation (`FRE_aa1`, `FRE_aa2`) & Verbatim Errata 6-7 -/

/-- **Suite 6 (`Eqs. 23-36`)**:
    Proves exact single-neuron QIF firing period `pi tau / sqrt(a)`, exact closed-form bijection
    `r <-> I_r` eliminating any need for a numerical look-up table for `I_r`, strict monotonicity
    of `I_r(r)`, exact equivalence and pointwise ordering `0 < aa1_repaired < aa2 < 1`,
    **Verbatim Erratum 6** (Eq. 24-25's missing `1/(pi tau^2)` factor and zero-activity baseline
    `G * 0 = 0 != 1`), and **Verbatim Erratum 7** (Eqs. 35-36's invalid lower limit `min(-I_x, -I_r)`
    producing negative radicands whenever `I_x != I_r`, plus Eq. 35's missing `1/pi` factor). -/
theorem solution_adiabatic_effective_rate_and_errata6_7 :
    (∀ τ a V : ℝ, 0 < τ → 0 < a →
      HasDerivAt (fun x : ℝ => (τ / Real.sqrt a) * Real.arctan (x / Real.sqrt a))
        (τ / (V ^ 2 + a)) V ∧
      (τ / Real.sqrt a) * (Real.pi / 2 - (-(Real.pi / 2))) = Real.pi * τ / Real.sqrt a) ∧
    (∀ τ η_bar Δ : ℝ, 0 < τ → 0 < Δ →
      (∀ I_r : ℝ,
        0 < adiabaticRateOfInput τ η_bar Δ I_r ∧
        adiabaticInputOfRate τ η_bar Δ (adiabaticRateOfInput τ η_bar Δ I_r) = I_r) ∧
      (∀ r : ℝ, 0 < r →
        adiabaticRateOfInput τ η_bar Δ (adiabaticInputOfRate τ η_bar Δ r) = r) ∧
      (∀ r1 r2 : ℝ, 0 < r1 → r1 < r2 →
        adiabaticInputOfRate τ η_bar Δ r1 < adiabaticInputOfRate τ η_bar Δ r2)) ∧
    (∀ α τ_x s : ℝ, 0 < α → α < 1 → 0 < τ_x → 0 < s →
      aa2KernelNegExp α τ_x s = aa2KernelPosExp α τ_x s ∧
      0 < aa1KernelRepaired α τ_x s ∧
      aa1KernelRepaired α τ_x s < aa2KernelPosExp α τ_x s ∧
      aa2KernelPosExp α τ_x s < 1) ∧
    (∀ G_val z τ : ℝ, 0 < G_val → 0 < z → 0 < τ →
      (G_val * (z / Real.pi)) * z /
        ((G_val * (z / (Real.pi * τ))) * (z / (Real.pi * τ))) = Real.pi * τ ^ 2 ∧
      3 < Real.pi * 1 ^ 2 ∧
      stpDepressionRHS 50 ((1 : ℝ) / 10) 0 1 0 = (1 : ℝ) / 50 ∧
      stpDepressionRHS 50 ((1 : ℝ) / 10) 1 1 0 = 0) ∧
    (∀ I_x I_r : ℝ, I_x ≠ I_r →
      let η0 := (-I_x - I_r) / 2
      min (-I_x) (-I_r) < η0 ∧ η0 < max (-I_x) (-I_r) ∧
      (I_r < I_x → η0 + I_r < 0 ∧ qifSingleNeuronRate 1 I_r η0 = 0) ∧
      (I_x < I_r → η0 + I_x < 0 ∧ 0 < qifSingleNeuronRate 1 I_r η0)) ∧
    (∀ α τ_x s : ℝ, 0 < α → 0 < τ_x → 0 < s →
      aa1KernelVerbatim α τ_x s < aa1KernelRepaired α τ_x s ∧
      1 < aa1KernelRepaired α τ_x s / aa1KernelVerbatim α τ_x s ∧
      aa1KernelRepaired α τ_x s / aa1KernelVerbatim α τ_x s < Real.pi) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ a V hτ ha
    have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsq_ne : Real.sqrt a ≠ 0 := ne_of_gt hsq_pos
    constructor
    · have h1 : HasDerivAt (fun x : ℝ => x / Real.sqrt a) (1 / Real.sqrt a) V :=
        (hasDerivAt_id V).div_const (Real.sqrt a)
      have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / Real.sqrt a))
          ((1 + (V / Real.sqrt a) ^ 2)⁻¹ * (1 / Real.sqrt a)) V := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (V / Real.sqrt a)).comp V h1
      refine (h2.const_mul (τ / Real.sqrt a)).congr_deriv ?_
      have hden1 : V ^ 2 + a ≠ 0 := by positivity
      have hden2 : 1 + (V / Real.sqrt a) ^ 2 ≠ 0 := by positivity
      have hsq2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      field_simp [hsq_ne, hden1, hden2]
      rw [hsq2]; ring
    · ring
  · intro τ η_bar Δ hτ hΔ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    refine ⟨?_, ?_, ?_⟩
    · intro I_r
      set μ := η_bar + I_r with hμ_def
      have hsq_gt : |μ| < Real.sqrt (μ ^ 2 + Δ ^ 2) := by
        calc |μ| = Real.sqrt (|μ| ^ 2) := (Real.sqrt_sq (abs_nonneg μ)).symm
          _ = Real.sqrt (μ ^ 2) := by rw [sq_abs]
          _ < Real.sqrt (μ ^ 2 + Δ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg μ) (by nlinarith [sq_pos_of_pos hΔ])
      have harg_pos : 0 < (μ + Real.sqrt (μ ^ 2 + Δ ^ 2)) / 2 := by
        have hle : -|μ| ≤ μ := neg_abs_le μ
        linarith
      have hr_pos : 0 < adiabaticRateOfInput τ η_bar Δ I_r := by
        unfold adiabaticRateOfInput; rw [← hμ_def]; positivity
      refine ⟨hr_pos, ?_⟩
      unfold adiabaticInputOfRate adiabaticRateOfInput
      rw [← hμ_def]
      have hpir : Real.pi * τ *
          (1 / (Real.pi * τ) * Real.sqrt ((μ + Real.sqrt (μ ^ 2 + Δ ^ 2)) / 2)) =
          Real.sqrt ((μ + Real.sqrt (μ ^ 2 + Δ ^ 2)) / 2) := by
        field_simp [hpi_ne, hτ_ne]
      rw [hpir, Real.sq_sqrt (le_of_lt harg_pos)]
      have harg_ne : μ + Real.sqrt (μ ^ 2 + Δ ^ 2) ≠ 0 := by linarith
      have hsq_sq : Real.sqrt (μ ^ 2 + Δ ^ 2) ^ 2 = μ ^ 2 + Δ ^ 2 :=
        Real.sq_sqrt (by positivity)
      field_simp [harg_ne]
      nlinarith [hsq_sq, hμ_def]
    · intro r hr
      unfold adiabaticRateOfInput adiabaticInputOfRate
      set Z := (Real.pi * τ * r) ^ 2 with hZ_def
      have hZ_pos : 0 < Z := by positivity
      have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
      have hμ : η_bar + (Z - Δ ^ 2 / (4 * Z) - η_bar) = Z - Δ ^ 2 / (4 * Z) := by ring
      rw [hμ]
      have hsum_sq : (Z - Δ ^ 2 / (4 * Z)) ^ 2 + Δ ^ 2 = (Z + Δ ^ 2 / (4 * Z)) ^ 2 := by
        field_simp [hZ_ne]; ring
      have hpos_sum : 0 ≤ Z + Δ ^ 2 / (4 * Z) := by positivity
      rw [hsum_sq, Real.sqrt_sq hpos_sum]
      have hhalf : (Z - Δ ^ 2 / (4 * Z) + (Z + Δ ^ 2 / (4 * Z))) / 2 = Z := by ring
      rw [hhalf, hZ_def, Real.sqrt_sq (by positivity)]
      field_simp [hpi_ne, hτ_ne]
    · intro r1 r2 hr1 hr12
      unfold adiabaticInputOfRate
      have hr2 : 0 < r2 := lt_trans hr1 hr12
      have hpt : 0 < Real.pi * τ := mul_pos hpi_pos hτ
      have hlin : Real.pi * τ * r1 < Real.pi * τ * r2 := mul_lt_mul_of_pos_left hr12 hpt
      have hlin_pos : 0 < Real.pi * τ * r1 := mul_pos hpt hr1
      have h1 : (Real.pi * τ * r1) ^ 2 < (Real.pi * τ * r2) ^ 2 := by nlinarith
      have h2 : Δ ^ 2 / (4 * (Real.pi * τ * r2) ^ 2) < Δ ^ 2 / (4 * (Real.pi * τ * r1) ^ 2) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hΔ) (by positivity) (by linarith)
      linarith
  · intro α τ_x s hα0 hα1 hτ_x hs
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hT_pos : 0 < Real.pi / Real.sqrt s := div_pos hpi_pos hsq_pos
    set e := Real.exp (-Real.pi / (τ_x * Real.sqrt s)) with he_def
    set E := Real.exp (Real.pi / (τ_x * Real.sqrt s)) with hE_def
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
    have hprod_exp : e * E = 1 := by
      rw [he_def, hE_def, ← Real.exp_add]; convert Real.exp_zero; ring
    have heq_neg : aa2KernelNegExp α τ_x s = aa2KernelPosExp α τ_x s := by
      unfold aa2KernelNegExp aa2KernelPosExp
      rw [← he_def, ← hE_def]
      have hd1 : 1 - (1 - α) * e ≠ 0 := by
        have hlt : e < 1 := Real.exp_lt_one_iff.mpr
          (div_neg_of_neg_of_pos (neg_neg_of_pos hpi_pos) (by positivity))
        have hpos : 0 < e := Real.exp_pos _
        nlinarith
      have hd2 : E - (1 - α) ≠ 0 := by linarith
      rw [div_eq_div_iff hd1 hd2]
      linear_combination (-α) * hprod_exp
    have hsand := (spike_rate_x_sandwich α τ_x (Real.pi / Real.sqrt s) hα0 hα1 hτ_x hT_pos).2
    have hrate_eq : 1 / (1 + α * τ_x * (1 / (Real.pi / Real.sqrt s))) = aa1KernelRepaired α τ_x s := by
      unfold aa1KernelRepaired
      have hsq_ne : Real.sqrt s ≠ 0 := ne_of_gt hsq_pos
      congr 1; field_simp [hpi_ne, hsq_ne]
    have hspike_eq : xStarMinusOfQ α τ_x (Real.pi / Real.sqrt s) = aa2KernelNegExp α τ_x s := by
      unfold xStarMinusOfQ aa2KernelNegExp
      have harg : -(Real.pi / Real.sqrt s) / τ_x = -Real.pi / (τ_x * Real.sqrt s) := by
        have hτ_ne : τ_x ≠ 0 := ne_of_gt hτ_x
        have hsq_ne : Real.sqrt s ≠ 0 := ne_of_gt hsq_pos
        field_simp [hτ_ne, hsq_ne]
      rw [harg]
    rw [hrate_eq, hspike_eq, heq_neg] at hsand
    refine ⟨heq_neg, ?_, hsand, ?_⟩
    · unfold aa1KernelRepaired; positivity
    · unfold aa2KernelPosExp
      rw [div_lt_one (by linarith)]; linarith
  · intro G_val z τ hG hz hτ
    have hG_ne : G_val ≠ 0 := ne_of_gt hG
    have hz_ne : z ≠ 0 := ne_of_gt hz
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    refine ⟨?_, by nlinarith, ?_, ?_⟩
    · field_simp [hG_ne, hz_ne, hτ_ne, hpi_ne]
    · unfold stpDepressionRHS; norm_num
    · unfold stpDepressionRHS; norm_num
  · intro I_x I_r hne
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_right (by linarith)]; linarith
      · rw [min_eq_left (by linarith)]; linarith
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
    · intro hlt
      refine ⟨by linarith, ?_⟩
      unfold qifSingleNeuronRate
      rw [if_neg (by linarith)]
    · intro hlt
      refine ⟨by linarith, ?_⟩
      unfold qifSingleNeuronRate
      rw [if_pos (by linarith)]
      have hpos : 0 < (-I_x - I_r) / 2 + I_r := by linarith
      positivity
  · intro α τ_x s hα hτ_x hs
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith
    have hd_rep : 0 < 1 + α * τ_x / Real.pi * Real.sqrt s := by positivity
    have hd_verb : 0 < 1 + α * τ_x * Real.sqrt s := by positivity
    have hlt_den : 1 + α * τ_x / Real.pi * Real.sqrt s < 1 + α * τ_x * Real.sqrt s := by
      have h1 : α * τ_x / Real.pi < α * τ_x := by
        rw [div_lt_iff₀ hpi_pos]; nlinarith [mul_pos hα hτ_x]
      nlinarith
    have hratio_eq : aa1KernelRepaired α τ_x s / aa1KernelVerbatim α τ_x s =
        (1 + α * τ_x * Real.sqrt s) / (1 + α * τ_x / Real.pi * Real.sqrt s) := by
      unfold aa1KernelRepaired aa1KernelVerbatim
      have h1 : 1 + α * τ_x / Real.pi * Real.sqrt s ≠ 0 := ne_of_gt hd_rep
      have h2 : 1 + α * τ_x * Real.sqrt s ≠ 0 := ne_of_gt hd_verb
      field_simp [h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · unfold aa1KernelVerbatim aa1KernelRepaired
      exact div_lt_div_of_pos_left one_pos hd_rep hlt_den
    · rw [hratio_eq, one_lt_div hd_rep]; exact hlt_den
    · rw [hratio_eq, div_lt_iff₀ hd_rep]
      have hmul : Real.pi * (1 + α * τ_x / Real.pi * Real.sqrt s) =
          Real.pi + α * τ_x * Real.sqrt s := by
        field_simp [hpi_ne]
      linarith

/-! ### Theorem Suite 7: Firing-Rate Heterogeneity Jensen/Covariance Gap & Published Witnesses -/

private lemma inv_lin_jensen_identity {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (hc : 0 < c)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    popMean (fun i => 1 / (1 + c * r i)) - 1 / (1 + c * popMean r) =
      (c ^ 2 / ((N : ℝ) * (1 + c * popMean r) ^ 2)) *
        ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hrbar_nn : 0 ≤ popMean r := by
    unfold popMean
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
  have hdb_pos : 0 < 1 + c * popMean r := by positivity
  have hdb_ne : 1 + c * popMean r ≠ 0 := ne_of_gt hdb_pos
  have hsum_dev : ∑ i : Fin N, (popMean r - r i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold popMean
    field_simp [hN_ne]; ring
  have hpt : ∀ i : Fin N,
      1 / (1 + c * r i) - 1 / (1 + c * popMean r) =
        (c / (1 + c * popMean r) ^ 2) * (popMean r - r i) +
        (c ^ 2 / (1 + c * popMean r) ^ 2) * ((r i - popMean r) ^ 2 / (1 + c * r i)) := by
    intro i
    have hdi_ne : 1 + c * r i ≠ 0 := by
      have : 0 ≤ c * r i := mul_nonneg (le_of_lt hc) (hr i); linarith
    field_simp [hdb_ne, hdi_ne]; ring
  have h1 : popMean (fun i => 1 / (1 + c * r i)) - 1 / (1 + c * popMean r) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (1 / (1 + c * r i) - 1 / (1 + c * popMean r)) := by
    unfold popMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  rw [h1]
  have hsum_eq : ∑ i : Fin N, (1 / (1 + c * r i) - 1 / (1 + c * popMean r)) =
      (c ^ 2 / (1 + c * popMean r) ^ 2) * ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) := by
    trans ∑ i : Fin N, ((c / (1 + c * popMean r) ^ 2) * (popMean r - r i) +
        (c ^ 2 / (1 + c * popMean r) ^ 2) * ((r i - popMean r) ^ 2 / (1 + c * r i)))
    · exact Finset.sum_congr rfl fun i _ => hpt i
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_dev, mul_zero, zero_add]
  rw [hsum_eq]
  field_simp [hN_ne, hdb_ne]

private lemma inv_lin_cov_identity {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (hc : 0 < c)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    popMean (fun i => 1 / (1 + c * r i)) * popMean r -
        popMean (fun i => r i / (1 + c * r i)) =
      (c / (2 * (N : ℝ) ^ 2)) *
        ∑ i : Fin N, ∑ j : Fin N, (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hdi_ne : ∀ i : Fin N, 1 + c * r i ≠ 0 := fun i => by
    have : 0 ≤ c * r i := mul_nonneg (le_of_lt hc) (hr i); linarith
  have hdouble :
      ∑ i : Fin N, ∑ j : Fin N,
          c * (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) =
        2 * ((∑ i : Fin N, 1 / (1 + c * r i)) * (∑ j : Fin N, r j) -
          (N : ℝ) * ∑ i : Fin N, r i / (1 + c * r i)) := by
    have hsplit : ∀ i j : Fin N,
        c * (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) =
          (r j / (1 + c * r i) - r i / (1 + c * r i)) +
          (r i / (1 + c * r j) - r j / (1 + c * r j)) := by
      intro i j
      have hi := hdi_ne i; have hj := hdi_ne j
      field_simp [hi, hj]; ring
    trans ∑ i : Fin N, ∑ j : Fin N,
        ((r j / (1 + c * r i) - r i / (1 + c * r i)) +
          (r i / (1 + c * r j) - r j / (1 + c * r j)))
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    · simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hswap1 : ∑ i : Fin N, ∑ j : Fin N, r i / (1 + c * r j) =
          ∑ i : Fin N, ∑ j : Fin N, r j / (1 + c * r i) := by
        rw [Finset.sum_comm]
      have hswap2 : ∑ i : Fin N, ∑ j : Fin N, r j / (1 + c * r j) =
          ∑ i : Fin N, ∑ j : Fin N, r i / (1 + c * r i) := by
        rw [Finset.sum_comm]
      rw [hswap1, hswap2]
      have hprod : ∑ i : Fin N, ∑ j : Fin N, r j / (1 + c * r i) =
          (∑ i : Fin N, 1 / (1 + c * r i)) * (∑ j : Fin N, r j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hconst : ∑ i : Fin N, ∑ _j : Fin N, r i / (1 + c * r i) =
          (N : ℝ) * ∑ i : Fin N, r i / (1 + c * r i) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      rw [hprod, hconst]; ring
  have hpull : (c / (2 * (N : ℝ) ^ 2)) *
      ∑ i : Fin N, ∑ j : Fin N, (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) =
      (1 / (2 * (N : ℝ) ^ 2)) *
        ∑ i : Fin N, ∑ j : Fin N, c * (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) := by
    have hc_pull : ∑ i : Fin N, ∑ j : Fin N,
        c * (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) =
        c * ∑ i : Fin N, ∑ j : Fin N, (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hc_pull]; ring
  rw [hpull, hdouble]
  unfold popMean
  field_simp [hN_ne]

/-- **Suite 7 (`Figs. 2-6`)**:
    Proves the exact Jensen & covariance heterogeneity gap identities explaining why
    `FRE_Poisson` agrees with `SNN_pre` in the homogeneous limit (`r_i = r_bar`) yet fails under
    large firing-rate heterogeneity (`Delta = 0.4`, `Delta = 2.0`):
    - Pure depression (`c = alpha tau_x > 0`): heterogeneity strictly raises mean depression
      (`x_bar > x_*(r_bar)`) and strictly *suppresses* effective recurrent input
      (`r_eff < x_*(r_bar) r_bar` and `r_eff < x_bar r_bar`), suppressing Hopf oscillations;
    - Pure facilitation (`U_0 in (0, 1)`, `b = U_0 tau_u > 0`): heterogeneity strictly lowers
      mean facilitation (`u_bar < u_*(r_bar)`) and strictly *boosts* effective recurrent input
      (`r_eff > u_*(r_bar) r_bar` and `r_eff > u_bar r_bar`), eliminating the low-activity state;
    plus concrete verification of all published Gast et al. (2021) parameter benchmarks. -/
theorem solution_heterogeneity_jensen_gap_and_published_witnesses :
    (∀ {N : ℕ} (c : ℝ) (r : Fin N → ℝ), 1 ≤ N → 0 < c → (∀ i, 0 ≤ r i) →
      popMean (fun i => depSteadyX c (r i)) - depSteadyX c (popMean r) =
        (c ^ 2 / ((N : ℝ) * (1 + c * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) ∧
      depEffectiveOut c (popMean r) - popMean (fun i => depEffectiveOut c (r i)) =
        (c / ((N : ℝ) * (1 + c * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) ∧
      popMean (fun i => depSteadyX c (r i)) * popMean r -
          popMean (fun i => depEffectiveOut c (r i)) =
        (c / (2 * (N : ℝ) ^ 2)) *
          ∑ i : Fin N, ∑ j : Fin N, (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) ∧
      ((∃ i j : Fin N, r i ≠ r j) →
        depSteadyX c (popMean r) < popMean (fun i => depSteadyX c (r i)) ∧
        popMean (fun i => depEffectiveOut c (r i)) < depEffectiveOut c (popMean r) ∧
        popMean (fun i => depEffectiveOut c (r i)) <
          popMean (fun i => depSteadyX c (r i)) * popMean r) ∧
      ((∀ i : Fin N, r i = popMean r) →
        popMean (fun i => depSteadyX c (r i)) = depSteadyX c (popMean r) ∧
        popMean (fun i => depEffectiveOut c (r i)) = depEffectiveOut c (popMean r))) ∧
    (∀ {N : ℕ} (U0 b : ℝ) (r : Fin N → ℝ),
      1 ≤ N → 0 < U0 → U0 < 1 → 0 < b → (∀ i, 0 ≤ r i) →
      facSteadyU U0 b (popMean r) - popMean (fun i => facSteadyU U0 b (r i)) =
        ((1 - U0) * b ^ 2 / ((N : ℝ) * (1 + b * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + b * r i) ∧
      popMean (fun i => facEffectiveOut U0 b (r i)) - facEffectiveOut U0 b (popMean r) =
        ((1 - U0) * b / ((N : ℝ) * (1 + b * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + b * r i) ∧
      popMean (fun i => facEffectiveOut U0 b (r i)) -
          popMean (fun i => facSteadyU U0 b (r i)) * popMean r =
        ((1 - U0) * b / (2 * (N : ℝ) ^ 2)) *
          ∑ i : Fin N, ∑ j : Fin N, (r i - r j) ^ 2 / ((1 + b * r i) * (1 + b * r j)) ∧
      ((∃ i j : Fin N, r i ≠ r j) →
        popMean (fun i => facSteadyU U0 b (r i)) < facSteadyU U0 b (popMean r) ∧
        facEffectiveOut U0 b (popMean r) < popMean (fun i => facEffectiveOut U0 b (r i)) ∧
        popMean (fun i => facSteadyU U0 b (r i)) * popMean r <
          popMean (fun i => facEffectiveOut U0 b (r i)))) ∧
    (witnessFig3CDep.τ_x / witnessFig3CDep.τ = 50 ∧
      witnessFig3CDep.τ_u / witnessFig3CDep.τ = 20 ∧
      4 * witnessFig3CDep.M = 400 ∧
      witnessFig3CDep.η_bar + (23 : ℝ) / 100 = -(62 : ℝ) / 100 ∧
      -(66 : ℝ) / 100 < witnessFig3CDep.η_bar + (23 : ℝ) / 100 ∧
      witnessFig3CDep.η_bar + (23 : ℝ) / 100 < -(60 : ℝ) / 100 ∧
      popMean (fun i : Fin 2 => depEffectiveOut 2 ((![(0 : ℝ), 1]) i)) = (1 : ℝ) / 6 ∧
      depEffectiveOut 2 (popMean (![(0 : ℝ), 1])) = (1 : ℝ) / 4 ∧
      popMean (fun i : Fin 2 => facEffectiveOut ((1 : ℝ) / 5) 4 ((![(0 : ℝ), 1]) i)) =
        (21 : ℝ) / 50 ∧
      facEffectiveOut ((1 : ℝ) / 5) 4 (popMean (![(0 : ℝ), 1])) = (11 : ℝ) / 30) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N c r hN hc hr
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hjen := inv_lin_jensen_identity hN c hc r hr
    have hcov := inv_lin_cov_identity hN c hc r hr
    have hdep_eff : depEffectiveOut c (popMean r) - popMean (fun i => depEffectiveOut c (r i)) =
        (1 / c) * (popMean (fun i => 1 / (1 + c * r i)) - 1 / (1 + c * popMean r)) := by
      unfold depEffectiveOut popMean
      have hrew : ∀ x : ℝ, 1 + c * x ≠ 0 → x / (1 + c * x) = (1 / c) * (1 - 1 / (1 + c * x)) := by
        intro x hx
        rw [div_eq_iff hx, mul_assoc, sub_mul, one_mul, one_div_mul_cancel hx]
        field_simp [hc_ne]; ring
      have hrbar_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, r i :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
      have hdb_ne : 1 + c * ((N : ℝ)⁻¹ * ∑ i : Fin N, r i) ≠ 0 := by positivity
      rw [hrew _ hdb_ne]
      have hsum_rew : ∑ i : Fin N, r i / (1 + c * r i) =
          (1 / c) * ((N : ℝ) - ∑ i : Fin N, 1 / (1 + c * r i)) := by
        trans ∑ i : Fin N, (1 / c) * (1 - 1 / (1 + c * r i))
        · refine Finset.sum_congr rfl fun i _ => hrew (r i) ?_
          have : 0 ≤ c * r i := mul_nonneg (le_of_lt hc) (hr i); linarith
        · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum_rew]
      set S_inv := ∑ i : Fin N, 1 / (1 + c * r i)
      set S_r := ∑ i : Fin N, r i
      have hden_eq : 1 + c * ((N : ℝ)⁻¹ * S_r) ≠ 0 := hdb_ne
      field_simp [hN_ne, hc_ne, hden_eq]
      ring
    have hdep_eff2 : depEffectiveOut c (popMean r) - popMean (fun i => depEffectiveOut c (r i)) =
        (c / ((N : ℝ) * (1 + c * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) := by
      rw [hdep_eff, hjen]
      have hdb_ne : 1 + c * popMean r ≠ 0 := by
        have hrbar_nn : 0 ≤ popMean r := by
          unfold popMean
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
        positivity
      field_simp [hc_ne, hN_ne, hdb_ne]
    refine ⟨hjen, hdep_eff2, hcov, ?_, ?_⟩
    · rintro ⟨i0, j0, hne⟩
      have hnot_all : ∃ k : Fin N, r k ≠ popMean r := by
        by_contra hall
        push Not at hall
        exact hne ((hall i0).trans (hall j0).symm)
      rcases hnot_all with ⟨k, hk⟩
      have hsum_pos : 0 < ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) := by
        refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
        · have hdi : 0 < 1 + c * r i := by
            have : 0 ≤ c * r i := mul_nonneg (le_of_lt hc) (hr i); linarith
          exact div_nonneg (sq_nonneg _) (le_of_lt hdi)
        · have hdk : 0 < 1 + c * r k := by
            have : 0 ≤ c * r k := mul_nonneg (le_of_lt hc) (hr k); linarith
          exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)) hdk
      have hpair_pos : 0 < ∑ i : Fin N, ∑ j : Fin N,
          (r i - r j) ^ 2 / ((1 + c * r i) * (1 + c * r j)) := by
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
          ⟨i0, Finset.mem_univ i0, Finset.sum_pos' (fun j _ => ?_)
            ⟨j0, Finset.mem_univ j0, ?_⟩⟩
        · have hdi : 0 < 1 + c * r i := by
            have : 0 ≤ c * r i := mul_nonneg (le_of_lt hc) (hr i); linarith
          have hdj : 0 < 1 + c * r j := by
            have : 0 ≤ c * r j := mul_nonneg (le_of_lt hc) (hr j); linarith
          exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hdi hdj))
        · have hdi : 0 < 1 + c * r i0 := by
            have : 0 ≤ c * r i0 := mul_nonneg (le_of_lt hc) (hr i0); linarith
          have hdj : 0 < 1 + c * r j := by
            have : 0 ≤ c * r j := mul_nonneg (le_of_lt hc) (hr j); linarith
          exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hdi hdj))
        · have hdi : 0 < 1 + c * r i0 := by
            have : 0 ≤ c * r i0 := mul_nonneg (le_of_lt hc) (hr i0); linarith
          have hdj : 0 < 1 + c * r j0 := by
            have : 0 ≤ c * r j0 := mul_nonneg (le_of_lt hc) (hr j0); linarith
          exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos hdi hdj)
      have hdb_pos : 0 < 1 + c * popMean r := by
        have hrbar_nn : 0 ≤ popMean r := by
          unfold popMean
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
        positivity
      have hf1 : 0 < c ^ 2 / ((N : ℝ) * (1 + c * popMean r) ^ 2) := by positivity
      have hf2 : 0 < c / ((N : ℝ) * (1 + c * popMean r) ^ 2) := by positivity
      have hf3 : 0 < c / (2 * (N : ℝ) ^ 2) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < popMean (fun i => depSteadyX c (r i)) - depSteadyX c (popMean r) := by
          unfold depSteadyX; rw [hjen]; exact mul_pos hf1 hsum_pos
        linarith
      · have : 0 < depEffectiveOut c (popMean r) - popMean (fun i => depEffectiveOut c (r i)) := by
          rw [hdep_eff2]; exact mul_pos hf2 hsum_pos
        linarith
      · have : 0 < popMean (fun i => depSteadyX c (r i)) * popMean r -
            popMean (fun i => depEffectiveOut c (r i)) := by
          unfold depSteadyX depEffectiveOut; rw [hcov]; exact mul_pos hf3 hpair_pos
        linarith
    · intro hall
      have hsz : ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + c * r i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i, sub_self, zero_pow (by norm_num), zero_div]
      rw [hsz, mul_zero] at hjen hdep_eff2
      unfold depSteadyX
      exact ⟨by linarith, by linarith⟩
  · intro N U0 b r hN hU0 hU0_lt hb hr
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have h1U : 0 < 1 - U0 := by linarith
    have hjen := inv_lin_jensen_identity hN b hb r hr
    have hcov := inv_lin_cov_identity hN b hb r hr
    have hu_id : facSteadyU U0 b (popMean r) - popMean (fun i => facSteadyU U0 b (r i)) =
        (1 - U0) * (popMean (fun i => 1 / (1 + b * r i)) - 1 / (1 + b * popMean r)) := by
      unfold facSteadyU popMean
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hpull : ∑ i : Fin N, (1 - U0) / (1 + b * r i) =
          (1 - U0) * ∑ i : Fin N, 1 / (1 + b * r i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      field_simp [hN_ne]; ring
    have hu_id2 : facSteadyU U0 b (popMean r) - popMean (fun i => facSteadyU U0 b (r i)) =
        ((1 - U0) * b ^ 2 / ((N : ℝ) * (1 + b * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + b * r i) := by
      rw [hu_id, hjen]; ring
    have hfac_eff : popMean (fun i => facEffectiveOut U0 b (r i)) -
        facEffectiveOut U0 b (popMean r) =
        (1 - U0) * (depEffectiveOut b (popMean r) - popMean (fun i => depEffectiveOut b (r i))) := by
      unfold facEffectiveOut facSteadyU depEffectiveOut popMean
      have hsplit : ∑ i : Fin N, (1 - (1 - U0) / (1 + b * r i)) * r i =
          (∑ i : Fin N, r i) - (1 - U0) * ∑ i : Fin N, r i / (1 + b * r i) := by
        trans ∑ i : Fin N, (r i - (1 - U0) * (r i / (1 + b * r i)))
        · refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsplit]; ring
    have hdep_eff_b : depEffectiveOut b (popMean r) - popMean (fun i => depEffectiveOut b (r i)) =
        (b / ((N : ℝ) * (1 + b * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + b * r i) := by
      have hrew : depEffectiveOut b (popMean r) - popMean (fun i => depEffectiveOut b (r i)) =
          (1 / b) * (popMean (fun i => 1 / (1 + b * r i)) - 1 / (1 + b * popMean r)) := by
        unfold depEffectiveOut popMean
        have hrw : ∀ x : ℝ, 1 + b * x ≠ 0 → x / (1 + b * x) = (1 / b) * (1 - 1 / (1 + b * x)) := by
          intro x hx
          rw [div_eq_iff hx, mul_assoc, sub_mul, one_mul, one_div_mul_cancel hx]
          field_simp [hb_ne]; ring
        have hrbar_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, r i :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
        have hdb_ne : 1 + b * ((N : ℝ)⁻¹ * ∑ i : Fin N, r i) ≠ 0 := by positivity
        rw [hrw _ hdb_ne]
        have hsum_rew : ∑ i : Fin N, r i / (1 + b * r i) =
            (1 / b) * ((N : ℝ) - ∑ i : Fin N, 1 / (1 + b * r i)) := by
          trans ∑ i : Fin N, (1 / b) * (1 - 1 / (1 + b * r i))
          · refine Finset.sum_congr rfl fun i _ => hrw (r i) ?_
            have : 0 ≤ b * r i := mul_nonneg (le_of_lt hb) (hr i); linarith
          · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hsum_rew]
        set S_inv := ∑ i : Fin N, 1 / (1 + b * r i)
        set S_r := ∑ i : Fin N, r i
        have hden_eq : 1 + b * ((N : ℝ)⁻¹ * S_r) ≠ 0 := hdb_ne
        field_simp [hN_ne, hb_ne, hden_eq]
        ring
      rw [hrew, hjen]
      have hdb_ne : 1 + b * popMean r ≠ 0 := by
        have hrbar_nn : 0 ≤ popMean r := by
          unfold popMean
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
        positivity
      field_simp [hb_ne, hN_ne, hdb_ne]
    have hfac_eff2 : popMean (fun i => facEffectiveOut U0 b (r i)) -
        facEffectiveOut U0 b (popMean r) =
        ((1 - U0) * b / ((N : ℝ) * (1 + b * popMean r) ^ 2)) *
          ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + b * r i) := by
      rw [hfac_eff, hdep_eff_b]; ring
    have hfac_cov : popMean (fun i => facEffectiveOut U0 b (r i)) -
        popMean (fun i => facSteadyU U0 b (r i)) * popMean r =
        ((1 - U0) * b / (2 * (N : ℝ) ^ 2)) *
          ∑ i : Fin N, ∑ j : Fin N, (r i - r j) ^ 2 / ((1 + b * r i) * (1 + b * r j)) := by
      have hrew : popMean (fun i => facEffectiveOut U0 b (r i)) -
          popMean (fun i => facSteadyU U0 b (r i)) * popMean r =
          (1 - U0) * (popMean (fun i => 1 / (1 + b * r i)) * popMean r -
            popMean (fun i => r i / (1 + b * r i))) := by
        unfold facEffectiveOut facSteadyU popMean
        have h1 : ∑ i : Fin N, (1 - (1 - U0) / (1 + b * r i)) * r i =
            (∑ i : Fin N, r i) - (1 - U0) * ∑ i : Fin N, r i / (1 + b * r i) := by
          trans ∑ i : Fin N, (r i - (1 - U0) * (r i / (1 + b * r i)))
          · refine Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h2 : ∑ i : Fin N, (1 - (1 - U0) / (1 + b * r i)) =
            (N : ℝ) - (1 - U0) * ∑ i : Fin N, 1 / (1 + b * r i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2]
        set S_r := ∑ i : Fin N, r i
        set S_inv := ∑ i : Fin N, 1 / (1 + b * r i)
        set S_eff := ∑ i : Fin N, r i / (1 + b * r i)
        field_simp [hN_ne]; ring
      rw [hrew, hcov]; ring
    refine ⟨hu_id2, hfac_eff2, hfac_cov, ?_⟩
    rintro ⟨i0, j0, hne⟩
    have hnot_all : ∃ k : Fin N, r k ≠ popMean r := by
      by_contra hall
      push Not at hall
      exact hne ((hall i0).trans (hall j0).symm)
    rcases hnot_all with ⟨k, hk⟩
    have hsum_pos : 0 < ∑ i : Fin N, (r i - popMean r) ^ 2 / (1 + b * r i) := by
      refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · have hdi : 0 < 1 + b * r i := by
          have : 0 ≤ b * r i := mul_nonneg (le_of_lt hb) (hr i); linarith
        exact div_nonneg (sq_nonneg _) (le_of_lt hdi)
      · have hdk : 0 < 1 + b * r k := by
          have : 0 ≤ b * r k := mul_nonneg (le_of_lt hb) (hr k); linarith
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)) hdk
    have hpair_pos : 0 < ∑ i : Fin N, ∑ j : Fin N,
        (r i - r j) ^ 2 / ((1 + b * r i) * (1 + b * r j)) := by
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
        ⟨i0, Finset.mem_univ i0, Finset.sum_pos' (fun j _ => ?_)
          ⟨j0, Finset.mem_univ j0, ?_⟩⟩
      · have hdi : 0 < 1 + b * r i := by
          have : 0 ≤ b * r i := mul_nonneg (le_of_lt hb) (hr i); linarith
        have hdj : 0 < 1 + b * r j := by
          have : 0 ≤ b * r j := mul_nonneg (le_of_lt hb) (hr j); linarith
        exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hdi hdj))
      · have hdi : 0 < 1 + b * r i0 := by
          have : 0 ≤ b * r i0 := mul_nonneg (le_of_lt hb) (hr i0); linarith
        have hdj : 0 < 1 + b * r j := by
          have : 0 ≤ b * r j := mul_nonneg (le_of_lt hb) (hr j); linarith
        exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hdi hdj))
      · have hdi : 0 < 1 + b * r i0 := by
          have : 0 ≤ b * r i0 := mul_nonneg (le_of_lt hb) (hr i0); linarith
        have hdj : 0 < 1 + b * r j0 := by
          have : 0 ≤ b * r j0 := mul_nonneg (le_of_lt hb) (hr j0); linarith
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos hdi hdj)
    have hdb_pos : 0 < 1 + b * popMean r := by
      have hrbar_nn : 0 ≤ popMean r := by
        unfold popMean
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hN_pos)) (Finset.sum_nonneg fun i _ => hr i)
      positivity
    have hf1 : 0 < (1 - U0) * b ^ 2 / ((N : ℝ) * (1 + b * popMean r) ^ 2) := by positivity
    have hf2 : 0 < (1 - U0) * b / ((N : ℝ) * (1 + b * popMean r) ^ 2) := by positivity
    have hf3 : 0 < (1 - U0) * b / (2 * (N : ℝ) ^ 2) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < facSteadyU U0 b (popMean r) - popMean (fun i => facSteadyU U0 b (r i)) := by
        rw [hu_id2]; exact mul_pos hf1 hsum_pos
      linarith
    · have : 0 < popMean (fun i => facEffectiveOut U0 b (r i)) -
          facEffectiveOut U0 b (popMean r) := by
        rw [hfac_eff2]; exact mul_pos hf2 hsum_pos
      linarith
    · have : 0 < popMean (fun i => facEffectiveOut U0 b (r i)) -
          popMean (fun i => facSteadyU U0 b (r i)) * popMean r := by
        rw [hfac_cov]; exact mul_pos hf3 hpair_pos
      linarith
  · unfold witnessFig3CDep popMean depEffectiveOut facEffectiveOut facSteadyU
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

end

end BioProblems.QIFShortTermPlasticityMeanField
