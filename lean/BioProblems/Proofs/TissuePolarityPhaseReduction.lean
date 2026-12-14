import BioProblems.Statements.TissuePolarityPhaseReduction

/-!
# Verified Proofs: Cell-Based Phase Reduction for Planar Cell Polarity Alignment

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.TissuePolarityPhaseReduction` for Sugimura & Kori (2017),
*Scientific Reports* 7:17466 (`PMC5727141`).
-/

namespace BioProblems.Proofs.TissuePolarityPhaseReduction

open BioProblems.Statements.TissuePolarityPhaseReduction

/-- Proof of Target 1: Exact GLE standing-polarity solution, biorthogonal zero eigenfunctions,
and strict coupling dominance `0 < a(d) = b(d) < c(d)` on `(0, π)`. -/
theorem solution_gle_wave_solution_and_phase_reduction_coefficients :
    TargetGLEWaveSolutionAndPhaseReductionCoefficients := by
  constructor
  · intro D0 θ _hD0 hD1
    have h1D : 0 < 1 - D0 := by linarith
    have hsq : Real.sqrt (1 - D0) ^ 2 = 1 - D0 := Real.sq_sqrt (le_of_lt h1D)
    have hsqrt_pos : 0 < Real.sqrt (1 - D0) := Real.sqrt_pos.mpr h1D
    have hsqrt_ne : Real.sqrt (1 - D0) ≠ 0 := ne_of_gt hsqrt_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold uWave y0U
      have h := (Real.hasDerivAt_cos θ).const_mul (Real.sqrt (1 - D0))
      have hEq : Real.sqrt (1 - D0) * -Real.sin θ = -(Real.sqrt (1 - D0) * Real.sin θ) := by ring
      simpa only [hEq] using h
    · unfold vWave y0V
      have h := (Real.hasDerivAt_sin θ).const_mul (Real.sqrt (1 - D0))
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    · unfold y0U uWave
      have h := ((Real.hasDerivAt_sin θ).const_mul (Real.sqrt (1 - D0))).neg
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    · unfold y0V vWave
      have h := ((Real.hasDerivAt_cos θ).const_mul (Real.sqrt (1 - D0))).neg.neg
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    · unfold uWave vWave
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hr2 : (Real.sqrt (1 - D0) * Real.cos θ) ^ 2 + (Real.sqrt (1 - D0) * Real.sin θ) ^ 2 =
          1 - D0 := by
        calc
          (Real.sqrt (1 - D0) * Real.cos θ) ^ 2 + (Real.sqrt (1 - D0) * Real.sin θ) ^ 2
            = Real.sqrt (1 - D0) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (1 - D0) * 1 := by rw [hsq, hsc]
          _ = 1 - D0 := mul_one _
      rw [hr2]
      ring
    · unfold uWave vWave
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hr2 : (Real.sqrt (1 - D0) * Real.cos θ) ^ 2 + (Real.sqrt (1 - D0) * Real.sin θ) ^ 2 =
          1 - D0 := by
        calc
          (Real.sqrt (1 - D0) * Real.cos θ) ^ 2 + (Real.sqrt (1 - D0) * Real.sin θ) ^ 2
            = Real.sqrt (1 - D0) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (1 - D0) * 1 := by rw [hsq, hsc]
          _ = 1 - D0 := mul_one _
      rw [hr2]
      ring
    · unfold z0U y0U z0V y0V
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      field_simp [hpi_ne, hsqrt_ne]
      linarith
  · intro d ε hd0 hdpi hε
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hdpi
    have hsin_lt : Real.sin d < d := Real.sin_lt hd0
    have hab_pos : 0 < coeffAB d := by
      unfold coeffAB; positivity
    have hab_lt_c : coeffAB d < coeffC d := by
      unfold coeffAB coeffC
      exact div_lt_div_of_pos_right hsin_lt (by positivity)
    exact ⟨hab_pos, hab_lt_c, by nlinarith, by nlinarith⟩

/-- Proof of Target 2: Exact two-cell `(ξ, ζ)` reduction, linearization & stability criteria,
neutral shear mode at `φ* = π/2` for `a = b`, and global gradient-flow Lyapunov potential. -/
theorem solution_two_cell_reduction_stability_and_lyapunov :
    TargetTwoCellReductionStabilityAndLyapunov := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε a b c φ1 φ2
    have hsum_sin : Real.sin (2 * φ1) + Real.sin (2 * φ2) =
        2 * Real.sin (φ1 + φ2) * Real.cos (φ1 - φ2) := by
      have h1 : Real.sin (2 * φ1) = Real.sin ((φ1 + φ2) + (φ1 - φ2)) := congrArg Real.sin (by ring)
      have h2 : Real.sin (2 * φ2) = Real.sin ((φ1 + φ2) - (φ1 - φ2)) := congrArg Real.sin (by ring)
      rw [h1, h2, Real.sin_add (φ1 + φ2) (φ1 - φ2), Real.sin_sub (φ1 + φ2) (φ1 - φ2)]
      ring
    have hdiff_sin : Real.sin (2 * φ1) - Real.sin (2 * φ2) =
        2 * Real.cos (φ1 + φ2) * Real.sin (φ1 - φ2) := by
      have h1 : Real.sin (2 * φ1) = Real.sin ((φ1 + φ2) + (φ1 - φ2)) := congrArg Real.sin (by ring)
      have h2 : Real.sin (2 * φ2) = Real.sin ((φ1 + φ2) - (φ1 - φ2)) := congrArg Real.sin (by ring)
      rw [h1, h2, Real.sin_add (φ1 + φ2) (φ1 - φ2), Real.sin_sub (φ1 + φ2) (φ1 - φ2)]
      ring
    have hodd : Real.sin (φ2 - φ1) = -Real.sin (φ1 - φ2) := by
      have : φ2 - φ1 = -(φ1 - φ2) := by ring
      rw [this, Real.sin_neg]
    constructor
    · unfold phi1Dot phi2Dot xiDot
      rw [hodd]
      linear_combination -ε * b * hsum_sin
    · unfold phi1Dot phi2Dot zetaDot
      rw [hodd]
      linear_combination -ε * b * hdiff_sin
  · intro ε a b c φs
    constructor
    · unfold xiDot
      rw [Real.cos_zero, mul_one]
      have h := (Real.hasDerivAt_sin (2 * φs)).const_mul (-2 * ε * (b + c))
      exact h
    · unfold zetaDot
      have h := (Real.hasDerivAt_sin 0).const_mul (-2 * ε * (a + b * Real.cos (2 * φs)))
      rw [Real.cos_zero, mul_one] at h
      exact h
  · intro ε a b c
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold phi1Dot; simp
      · unfold phi2Dot; simp
      · unfold phi1Dot
        have h2pi : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
        have hpi2 : Real.pi + Real.pi = 2 * Real.pi := by ring
        simp [hpi2, h2pi]
      · unfold phi2Dot
        have h2pi : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
        have hpi2 : Real.pi + Real.pi = 2 * Real.pi := by ring
        simp [hpi2, h2pi]
      · unfold phi1Dot
        have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
        have h2 : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
        simp [h1, h2, Real.sin_pi]
      · unfold phi2Dot
        have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
        have h2 : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
        simp [h1, h2, Real.sin_pi]
    · simp only [mul_zero, Real.cos_zero, mul_one]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · have h : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h, Real.cos_pi]; ring
    · have h : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h, Real.cos_pi]; ring
  · intro ε a b c φ1 φ2
    constructor
    · -- ∂V₂/∂φ₁ = -phi1Dot
      unfold lyapunovV2 phi1Dot
      have hd1 : HasDerivAt (fun x : ℝ => Real.cos (φ2 - x)) (-Real.sin (φ2 - φ1) * (-1)) φ1 := by
        have hin : HasDerivAt (fun x : ℝ => φ2 - x) (0 - 1) φ1 :=
          (hasDerivAt_const φ1 φ2).sub (hasDerivAt_id φ1)
        simp only [zero_sub] at hin
        exact (Real.hasDerivAt_cos (φ2 - φ1)).comp φ1 hin
      have hd2 : HasDerivAt (fun x : ℝ => Real.cos (x + φ2)) (-Real.sin (φ1 + φ2) * 1) φ1 := by
        have hin : HasDerivAt (fun x : ℝ => x + φ2) (1 + 0) φ1 :=
          (hasDerivAt_id φ1).add (hasDerivAt_const φ1 φ2)
        simp only [add_zero] at hin
        exact (Real.hasDerivAt_cos (φ1 + φ2)).comp φ1 hin
      have hd3 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * φ1) * 2) φ1 := by
        have hin : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) φ1 :=
          (hasDerivAt_id φ1).const_mul 2
        simp only [mul_one] at hin
        exact (Real.hasDerivAt_cos (2 * φ1)).comp φ1 hin
      have hcomb := (((hd1.const_mul a).add (hd2.const_mul c)).add
        ((hd3.add (hasDerivAt_const φ1 (Real.cos (2 * φ2)))).const_mul (b / 2))).const_mul (-ε)
      exact (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by ring)
    · -- ∂V₂/∂φ₂ = -phi2Dot
      unfold lyapunovV2 phi2Dot
      have hd1 : HasDerivAt (fun y : ℝ => Real.cos (y - φ1)) (-Real.sin (φ2 - φ1) * 1) φ2 := by
        have hin : HasDerivAt (fun y : ℝ => y - φ1) (1 - 0) φ2 :=
          (hasDerivAt_id φ2).sub (hasDerivAt_const φ2 φ1)
        simp only [sub_zero] at hin
        exact (Real.hasDerivAt_cos (φ2 - φ1)).comp φ2 hin
      have hd2 : HasDerivAt (fun y : ℝ => Real.cos (φ1 + y)) (-Real.sin (φ1 + φ2) * 1) φ2 := by
        have hin : HasDerivAt (fun y : ℝ => φ1 + y) (0 + 1) φ2 :=
          (hasDerivAt_const φ2 φ1).add (hasDerivAt_id φ2)
        simp only [zero_add] at hin
        exact (Real.hasDerivAt_cos (φ1 + φ2)).comp φ2 hin
      have hd3 : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-Real.sin (2 * φ2) * 2) φ2 := by
        have hin : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) φ2 :=
          (hasDerivAt_id φ2).const_mul 2
        simp only [mul_one] at hin
        exact (Real.hasDerivAt_cos (2 * φ2)).comp φ2 hin
      have hcomb := (((hd1.const_mul a).add (hd2.const_mul c)).add
        (((hasDerivAt_const φ2 (Real.cos (2 * φ1))).add hd3).const_mul (b / 2))).const_mul (-ε)
      have hodd : Real.sin (φ2 - φ1) = -Real.sin (φ1 - φ2) := by
        have : φ2 - φ1 = -(φ1 - φ2) := by ring
        rw [this, Real.sin_neg]
      exact (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by rw [hodd]; ring)

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_three]

/-- Proof of Target 3: Bulk square/hexagonal cancellation vs. flat-boundary parallel alignment. -/
theorem solution_bulk_lattice_cancellation_and_boundary_alignment :
    TargetBulkLatticeCancellationAndBoundaryAlignment := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Square bulk cos sum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : 2 * (((0 : ℕ) : ℝ) * Real.pi / 2) = 0 := by norm_num
    have h1 : 2 * (((1 : ℕ) : ℝ) * Real.pi / 2) = Real.pi := by push_cast; ring
    have h2 : 2 * (((2 : ℕ) : ℝ) * Real.pi / 2) = 2 * Real.pi := by push_cast; ring
    have h3 : 2 * (((3 : ℕ) : ℝ) * Real.pi / 2) = Real.pi + 2 * Real.pi := by push_cast; ring
    rw [h0, h1, h2, h3, Real.cos_zero, Real.cos_pi, Real.cos_two_pi, Real.cos_add_two_pi,
      Real.cos_pi]
    ring
  · -- Square bulk sin sum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : 2 * (((0 : ℕ) : ℝ) * Real.pi / 2) = 0 := by norm_num
    have h1 : 2 * (((1 : ℕ) : ℝ) * Real.pi / 2) = Real.pi := by push_cast; ring
    have h2 : 2 * (((2 : ℕ) : ℝ) * Real.pi / 2) = 2 * Real.pi := by push_cast; ring
    have h3 : 2 * (((3 : ℕ) : ℝ) * Real.pi / 2) = Real.pi + 2 * Real.pi := by push_cast; ring
    rw [h0, h1, h2, h3, Real.sin_zero, Real.sin_pi, Real.sin_two_pi, Real.sin_add_two_pi,
      Real.sin_pi]
    ring
  · -- Hexagonal bulk cos sum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : 2 * (((0 : ℕ) : ℝ) * Real.pi / 3) = 0 := by norm_num
    have h1 : 2 * (((1 : ℕ) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 := by push_cast; ring
    have h2 : 2 * (((2 : ℕ) : ℝ) * Real.pi / 3) = 4 * Real.pi / 3 := by push_cast; ring
    have h3 : 2 * (((3 : ℕ) : ℝ) * Real.pi / 3) = 2 * Real.pi := by push_cast; ring
    have h4 : 2 * (((4 : ℕ) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi := by
      push_cast; ring
    have h5 : 2 * (((5 : ℕ) : ℝ) * Real.pi / 3) = 4 * Real.pi / 3 + 2 * Real.pi := by
      push_cast; ring
    rw [h0, h1, h2, h3, h4, h5, Real.cos_zero, Real.cos_two_pi,
      Real.cos_add_two_pi, Real.cos_add_two_pi, cos_two_pi_div_three, cos_four_pi_div_three]
    ring
  · -- Hexagonal bulk sin sum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : 2 * (((0 : ℕ) : ℝ) * Real.pi / 3) = 0 := by norm_num
    have h1 : 2 * (((1 : ℕ) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 := by push_cast; ring
    have h2 : 2 * (((2 : ℕ) : ℝ) * Real.pi / 3) = 4 * Real.pi / 3 := by push_cast; ring
    have h3 : 2 * (((3 : ℕ) : ℝ) * Real.pi / 3) = 2 * Real.pi := by push_cast; ring
    have h4 : 2 * (((4 : ℕ) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi := by
      push_cast; ring
    have h5 : 2 * (((5 : ℕ) : ℝ) * Real.pi / 3) = 4 * Real.pi / 3 + 2 * Real.pi := by
      push_cast; ring
    rw [h0, h1, h2, h3, h4, h5, Real.sin_zero, Real.sin_two_pi,
      Real.sin_add_two_pi, Real.sin_add_two_pi, sin_two_pi_div_three, sin_four_pi_div_three]
    ring
  · -- Square flat boundary cos sum = 1
    have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [mul_zero, h1, Real.cos_zero, Real.cos_pi, Real.cos_two_pi]; ring
  · -- Square flat boundary sin sum = 0
    have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [mul_zero, h1, Real.sin_zero, Real.sin_pi, Real.sin_two_pi]; ring
  · -- Hexagonal flat boundary cos sum = 1
    have h1 : 2 * (Real.pi / 3) = 2 * Real.pi / 3 := by ring
    have h2 : 2 * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    rw [mul_zero, h1, h2, Real.cos_zero, cos_two_pi_div_three, cos_four_pi_div_three,
      Real.cos_two_pi]
    ring
  · -- Hexagonal flat boundary sin sum = 0
    have h1 : 2 * (Real.pi / 3) = 2 * Real.pi / 3 := by ring
    have h2 : 2 * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    rw [mul_zero, h1, h2, Real.sin_zero, sin_two_pi_div_three, sin_four_pi_div_three,
      Real.sin_two_pi]
    ring

end BioProblems.Proofs.TissuePolarityPhaseReduction
