import BioProblems.Statements.ShilnikovRulkovMapNeuronBifurcation

/-!
# Proofs for Subthreshold Oscillations in a Map-Based Neuron Model

Complete machine-checked Lean 4 proofs for Shilnikov and Rulkov (2004),
Phys. Lett. A 328:177-184, arXiv:q-bio/0406007.
-/

namespace BioProblems.ShilnikovRulkovMapNeuronBifurcation

theorem solution_parabolic_continuity_and_fixed_point :
    StatementParabolaAndFixedPoint := by
  constructor
  · intro alpha beta y x
    unfold fastParabola fastPlateau
    refine ⟨by ring, ?_⟩
    nlinarith [sq_nonneg (x + 1 + alpha / 2)]
  · intro alpha beta mu sigma _
    unfold fastParabola slowMap fixedPointX fixedPointY
    refine ⟨by ring, by ring, ?_⟩
    constructor <;> intro h <;> constructor <;> linarith

theorem solution_andronov_hopf_curve_and_unit_multipliers :
    StatementHopfCurveAndMultipliers := by
  refine ⟨?_, ?_, ?_⟩
  · intro alpha mu sigma
    unfold mapJacobian
    constructor
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · simp only [Matrix.det_fin_two_of]
      ring
  · intro mu sigma
    unfold mapJacobian alphaAH
    constructor
    · simp only [Matrix.det_fin_two_of]
      ring
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · intro mu hmu0 hmu4
    have hsq : Real.sqrt (mu * (4 - mu)) ^ 2 = mu * (4 - mu) :=
      Real.sq_sqrt (by nlinarith)
    have h1 : (Real.sqrt (mu * (4 - mu)) / 2) ^ 2 = Real.sqrt (mu * (4 - mu)) ^ 2 / 4 := by ring
    rw [h1, hsq]
    ring

theorem solution_rotation_conjugacy_and_complex_coefficients :
    StatementRotationNormalForm := by
  intro psi hsin
  have hcs : Real.cos psi ^ 2 + Real.sin psi ^ 2 = 1 := Real.cos_sq_add_sin_sq psi
  have hsin2 : Real.sin psi = 2 * Real.sin (psi / 2) * Real.cos (psi / 2) := by
    have h := Real.sin_two_mul (psi / 2)
    rwa [show 2 * (psi / 2) = psi by ring] at h
  have hcos2 : Real.cos psi = 1 - 2 * Real.sin (psi / 2) ^ 2 := by
    have h := Real.cos_two_mul' (psi / 2)
    have hcs2 := Real.cos_sq_add_sin_sq (psi / 2)
    rw [show 2 * (psi / 2) = psi by ring] at h
    linarith
  have hs2ne : Real.sin (psi / 2) ≠ 0 := by
    intro h0; apply hsin; rw [hsin2, h0]; ring
  have hc2ne : Real.cos (psi / 2) ≠ 0 := by
    intro h0; apply hsin; rw [hsin2, h0]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold conjMat
    simp only [Matrix.det_fin_two_of]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [conjMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two]
      try nlinarith
  · rw [Real.tan_eq_sin_div_cos, hcos2, hsin2]
    field_simp [hs2ne, hc2ne]
    ring
  · ext i
    fin_cases i
    · simp [conjMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [conjMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hsin]
      ring

theorem solution_first_lyapunov_exact_and_L335_erratum :
    StatementFirstLyapunovAndPublishedErrata := by
  refine ⟨?_, ?_, ?_⟩
  · intro psi hsin hcos_ne
    set s := Real.sin (psi / 2)
    set c := Real.cos (psi / 2)
    have hcs2 : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; exact Real.cos_sq_add_sin_sq (psi / 2)
    have hsin_eq : Real.sin psi = 2 * s * c := by
      have h := Real.sin_two_mul (psi / 2)
      rwa [show 2 * (psi / 2) = psi by ring] at h
    have hcos_eq : Real.cos psi = 2 * c ^ 2 - 1 := by
      have h := Real.cos_two_mul (psi / 2)
      rwa [show 2 * (psi / 2) = psi by ring] at h
    have hsne : s ≠ 0 := by
      intro h0; apply hsin; rw [hsin_eq, h0]; ring
    have hcne : c ≠ 0 := by
      intro h0; apply hcos_ne; rw [hcos_eq, h0]; ring
    have htan : Real.tan (psi / 2) = s / c := Real.tan_eq_sin_div_cos (psi / 2)
    have hnorm11 : Complex.normSq (coeffC11 psi) = 1 / (4 * c ^ 2) := by
      unfold coeffC11
      rw [htan]
      have hre : ((Complex.I - ((s / c : ℝ) : ℂ)) / 2).re = -(s / c) / 2 := by
        simp [Complex.div_ofNat_re]
      have him : ((Complex.I - ((s / c : ℝ) : ℂ)) / 2).im = 1 / 2 := by
        simp [Complex.div_ofNat_im]
      rw [Complex.normSq_apply, hre, him]
      field_simp [hcne]
      nlinarith
    have hnorm02 : Complex.normSq (coeffC02 psi) = 1 / (4 * c ^ 2) := by
      unfold coeffC02
      rw [htan]
      have hre : ((((s / c : ℝ) : ℂ) - Complex.I) / 2).re = (s / c) / 2 := by
        simp [Complex.div_ofNat_re]
      have him : ((((s / c : ℝ) : ℂ) - Complex.I) / 2).im = -(1 / 2) := by
        simp [Complex.div_ofNat_im]
        norm_num
      rw [Complex.normSq_apply, hre, him]
      field_simp [hcne]
      nlinarith
    have he_eq : Complex.exp (Complex.I * (psi : ℂ)) =
        (Real.cos psi : ℂ) + (Real.sin psi : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hem2_eq : Complex.exp (-2 * Complex.I * (psi : ℂ)) *
        Complex.exp (Complex.I * (psi : ℂ)) =
        (Real.cos psi : ℂ) - (Real.sin psi : ℂ) * Complex.I := by
      rw [← Complex.exp_add]
      have hexp_arg : -2 * Complex.I * (psi : ℂ) + Complex.I * (psi : ℂ) =
          ((-psi : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp_arg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      simp [sub_eq_add_neg]
    have hc20c11 : coeffC20 psi * coeffC11 psi =
        Complex.exp (Complex.I * (psi : ℂ)) / ((4 * c ^ 2 : ℝ) : ℂ) := by
      unfold coeffC20 coeffC11
      rw [htan, he_eq, hcos_eq, hsin_eq]
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
      have h4c : ((4 * c ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      apply (eq_div_iff h4c).mpr
      push_cast
      have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs2
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hstep : (((s : ℂ) / (c : ℂ) - Complex.I) / 2) *
          ((Complex.I - (s : ℂ) / (c : ℂ)) / 2) * (4 * (c : ℂ) ^ 2) =
          -((s : ℂ) - (c : ℂ) * Complex.I) ^ 2 := by
        field_simp [hcC]
        ring
      rw [hstep]
      linear_combination -(c : ℂ) ^ 2 * hI - hcsC
    have hone_sub_e_ne : (1 : ℂ) - Complex.exp (Complex.I * (psi : ℂ)) ≠ 0 := by
      intro h0
      have h1 : Complex.exp (Complex.I * (psi : ℂ)) = 1 := sub_eq_zero.mp h0 |>.symm
      rw [he_eq] at h1
      have him := congrArg Complex.im h1
      simp at him
      exact hsin him
    have hre_term :
        (((1 - 2 * Complex.exp (Complex.I * (psi : ℂ))) *
          Complex.exp (-2 * Complex.I * (psi : ℂ)) *
          coeffC20 psi * coeffC11 psi) /
          (2 * (1 - Complex.exp (Complex.I * (psi : ℂ))))).re =
        (4 * c ^ 2 - 3) / (16 * c ^ 2) := by
      set e := Complex.exp (Complex.I * (psi : ℂ))
      set em1 : ℂ := (Real.cos psi : ℂ) - (Real.sin psi : ℂ) * Complex.I
      have hnum_eq :
          (1 - 2 * e) * Complex.exp (-2 * Complex.I * (psi : ℂ)) * coeffC20 psi * coeffC11 psi =
          ((1 - 2 * e) * em1) / ((4 * c ^ 2 : ℝ) : ℂ) := by
        calc (1 - 2 * e) * Complex.exp (-2 * Complex.I * (psi : ℂ)) * coeffC20 psi * coeffC11 psi
            = (1 - 2 * e) * Complex.exp (-2 * Complex.I * (psi : ℂ)) * (coeffC20 psi * coeffC11 psi) := by ring
          _ = (1 - 2 * e) * (Complex.exp (-2 * Complex.I * (psi : ℂ)) * e) / ((4 * c ^ 2 : ℝ) : ℂ) := by
              rw [hc20c11]; ring
          _ = ((1 - 2 * e) * em1) / ((4 * c ^ 2 : ℝ) : ℂ) := by rw [hem2_eq]
      have hfrac :
          ((1 - 2 * e) * Complex.exp (-2 * Complex.I * (psi : ℂ)) * coeffC20 psi * coeffC11 psi) /
            (2 * (1 - e)) =
          ((1 - 2 * e) * em1 * (1 - em1)) /
            (((8 * c ^ 2 : ℝ) : ℂ) * ((1 - e) * (1 - em1))) := by
        rw [hnum_eq]
        have h1em1 : (1 : ℂ) - em1 ≠ 0 := by
          intro h0
          have him := congrArg Complex.im h0
          simp [em1] at him
          exact hsin him
        have h4c : ((4 * c ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        have h8c : ((8 * c ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        have h2e : (2 : ℂ) * (1 - e) ≠ 0 := mul_ne_zero (by norm_num) hone_sub_e_ne
        rw [div_div, div_eq_div_iff (mul_ne_zero h4c h2e) (mul_ne_zero h8c (mul_ne_zero hone_sub_e_ne h1em1))]
        push_cast
        ring
      have hden_real : (1 - e) * (1 - em1) = ((4 * s ^ 2 : ℝ) : ℂ) := by
        rw [he_eq]
        dsimp only [em1]
        have hcs := Real.cos_sq_add_sin_sq psi
        apply Complex.ext
        · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_pow,
            -Complex.ofReal_mul, -Complex.ofReal_ofNat]
          rw [hcos_eq]
          nlinarith
        · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_pow,
            -Complex.ofReal_mul, -Complex.ofReal_ofNat]
          ring
      have hnum_re : ((1 - 2 * e) * em1 * (1 - em1)).re = 2 * s ^ 2 * (4 * c ^ 2 - 3) := by
        rw [he_eq]
        dsimp only [em1]
        have hcs := Real.cos_sq_add_sin_sq psi
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_pow,
          -Complex.ofReal_mul, -Complex.ofReal_ofNat]
        have hstep :
            ((1 - 2 * Real.cos psi) * Real.cos psi - 2 * Real.sin psi * Real.sin psi) *
                (1 - Real.cos psi) -
              (-((1 - 2 * Real.cos psi) * Real.sin psi) +
                  -(2 * Real.sin psi * Real.cos psi)) *
                Real.sin psi =
              (1 - Real.cos psi) * (2 * Real.cos psi - 1) := by
          linear_combination (-2 * (1 - Real.cos psi) + 1) * hcs
        rw [hstep, hcos_eq]
        linear_combination -(2 * (4 * c ^ 2 - 3)) * hcs2
      rw [hfrac, hden_real]
      have hmul_c : ((8 * c ^ 2 : ℝ) : ℂ) * ((4 * s ^ 2 : ℝ) : ℂ) =
          ((32 * c ^ 2 * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hmul_c, Complex.div_ofReal_re, hnum_re]
      field_simp [hcne, hsne]
      ring
    have hL329 : lyapunovL329 psi = -(1 / 4 : ℝ) := by
      unfold lyapunovL329
      dsimp only
      rw [hre_term, hnorm11, hnorm02]
      field_simp [hcne]
      ring
    have h4mu : 4 - 2 * (1 - Real.cos psi) = 2 * (Real.cos psi + 1) := by ring
    have hcos_add_ne : Real.cos psi + 1 ≠ 0 := by
      intro h0; exact hcos_ne (by linarith)
    have h4mu_ne : 4 - 2 * (1 - Real.cos psi) ≠ 0 := by
      rw [h4mu]; exact mul_ne_zero (by norm_num) hcos_add_ne
    have hL335 : lyapunovPrintedL335 (2 * (1 - Real.cos psi)) =
        -(1 / 4 : ℝ) * Real.cos psi / (Real.cos psi + 1) := by
      unfold lyapunovPrintedL335
      field_simp [h4mu_ne, hcos_add_ne]
      ring
    refine ⟨hL329, hL335, ?_, ?_⟩
    · rw [hL329, hL335, h4mu]
      field_simp [hcos_add_ne]
      ring
    · rw [hL329, hL335]
      intro hEq
      have h1 : -(1 / 4 : ℝ) * (Real.cos psi + 1) = -(1 / 4 : ℝ) * Real.cos psi := by
        have := congrArg (fun v => v * (Real.cos psi + 1)) hEq
        field_simp [hcos_add_ne] at this
        linarith
      linarith
  · unfold lyapunovPrintedL335
    norm_num
  · intro alpha ha hEq
    have hsq : alpha ^ 2 = 0 := by linarith
    exact ha (sq_eq_zero_iff.mp hsq)

theorem solution_inverse_map_branch_recovery :
    StatementInverseMapRecovery := by
  intro alpha beta mu sigma x y hx
  unfold fastParabola slowMap inverseMapX
  refine ⟨by ring, ?_⟩
  have hrad : (2 + alpha + mu) ^ 2 / 4 -
      (1 + beta + mu * (1 - sigma) - (alpha * x + (x + 1) ^ 2 + y + beta) +
        (y - mu * (x + 1 - sigma))) =
      (x + (2 + alpha + mu) / 2) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by linarith)]
  ring

end BioProblems.ShilnikovRulkovMapNeuronBifurcation
