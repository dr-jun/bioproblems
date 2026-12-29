import BioProblems.Statements.NoiseInducedCRNStabilization

/-!
# Proofs for Noise-Induced Stabilization in a Chemical Reaction Network Without Boundary Effects

Complete machine-checked Lean 4 proofs for Agazzi and Laurence (2025),
arXiv:2506.12163.
-/

namespace BioProblems.NoiseInducedCRNStabilization

theorem solution_diagonal_invariant_and_finite_time_blowup_ode :
    StatementDiagonalInvarianceAndSuperlinearDrift := by
  constructor
  · intro x
    unfold drift1 drift2 diagPoly
    exact ⟨by ring, by ring⟩
  · intro x hx
    unfold diagPoly
    have hx4 : 0 < x ^ 4 := by positivity
    have hfac : x ^ 5 - 4 * x ^ 4 = (x - 4) * x ^ 4 := by ring
    have hpos : 0 < (x - 4) * x ^ 4 := mul_pos (by linarith) hx4
    constructor <;> linarith

theorem solution_explicit_blowup_comparison_solution :
    StatementExplicitBlowupComparison := by
  intro x0 t hx0
  dsimp only
  intro ht0 ht1
  set c := (x0 - 4) * x0 ^ 2
  have hx0_pos : 0 < x0 := by linarith
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hcx0_pos : 0 < c * x0 := mul_pos hc_pos hx0_pos
  have hden_pos : 0 < 1 - c * x0 * t := by
    have hlt : c * x0 * t < 1 := by
      have := (lt_div_iff₀ hcx0_pos).mp ht1
      linarith
    linarith
  have hden_le : 1 - c * x0 * t ≤ 1 := by nlinarith
  have hy_ge : x0 ≤ blowupRef x0 c t := by
    unfold blowupRef
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hd : deriv (blowupRef x0 c) t = c * (blowupRef x0 c t) ^ 2 := by
    have h1 : HasDerivAt (fun s => 1 - c * x0 * s) (-c * x0) t := by
      have hmul : HasDerivAt (fun s => c * x0 * s) (c * x0) t := by
        simpa using (hasDerivAt_id t).const_mul (c * x0)
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub hmul
      change HasDerivAt (fun s => 1 - c * x0 * s) _ t at hsub
      convert hsub using 1
      ring
    have hinv := h1.inv (ne_of_gt hden_pos)
    change HasDerivAt (fun s => (1 - c * x0 * s)⁻¹) _ t at hinv
    have hmul := hinv.const_mul x0
    have hEq : blowupRef x0 c = fun s => x0 * (1 - c * x0 * s)⁻¹ := by
      ext s; unfold blowupRef; rw [div_eq_mul_inv]
    rw [hEq, hmul.deriv]
    dsimp only
    field_simp [ne_of_gt hden_pos]
  refine ⟨hc_pos, hy_ge, hd, ?_⟩
  set y := blowupRef x0 c t
  unfold diagPoly
  have hy_gt4 : 4 < y := lt_of_lt_of_le hx0 hy_ge
  have hy_pos : 0 < y := by linarith
  have hc_le : c ≤ (y - 4) * y ^ 2 := by
    dsimp only [c]
    have hsq : x0 ^ 2 ≤ y ^ 2 := by nlinarith
    have hsub : x0 - 4 ≤ y - 4 := by linarith
    have hsub_nn : 0 ≤ x0 - 4 := by linarith
    nlinarith
  have hmul : c * y ^ 2 ≤ (y - 4) * y ^ 4 := by
    have : ((y - 4) * y ^ 2) * y ^ 2 = (y - 4) * y ^ 4 := by ring
    nlinarith [sq_nonneg y]
  have hfac : y ^ 5 - 4 * y ^ 4 = (y - 4) * y ^ 4 := by ring
  linarith

theorem solution_off_diagonal_superlinear_dissipation :
    StatementOffDiagonalQuarticDissipation := by
  intro x1 x2 hx1 hx2 hpar
  unfold drift1
  have h1 : 2 * x1 ^ 3 * x2 ^ 2 ≤ 2 * x1 ^ 4 := by
    have hx1_pos : 0 ≤ x1 ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hpar hx1_pos
    nlinarith
  have h2 : 0 ≤ x1 ^ 2 * x2 ^ 3 := by positivity
  have hsq : 1 ≤ x1 ^ 2 := by nlinarith
  have h3 : 1 ≤ x1 ^ 4 := by nlinarith
  constructor <;> linarith

theorem solution_falling_factorial_propensity_and_diagonal_drift :
    StatementCTMCDiagonalSymmetryAndVariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold rateQ1 rateQ2 rateD1 rateD2
    exact ⟨Nat.mul_comm _ _, rfl⟩
  · intro k hk
    unfold rateQ1 fallFact
    simp only [fallFact]
    have h1 : 0 < k := by omega
    have h2 : 0 < k - 1 := by omega
    have h3 : 0 < k - 2 := by omega
    positivity
  · intro k
    refine ⟨by ring, by ring, ?_⟩
    intro hk
    have hq : 0 < rateQ1 k k := by
      unfold rateQ1 fallFact
      simp only [fallFact]
      have h1 : 0 < k := by omega
      have h2 : 0 < k - 1 := by omega
      have h3 : 0 < k - 2 := by omega
      positivity
    have hqZ : (0 : ℤ) < (rateQ1 k k : ℤ) := Int.natCast_pos.mpr hq
    have hdZ : (0 : ℤ) ≤ (rateD1 k : ℤ) := Int.natCast_nonneg _
    linarith

theorem solution_positive_diagonal_equilibrium_existence :
    StatementDiagonalEquilibria := by
  have hcont : Continuous diagPoly := by
    unfold diagPoly
    continuity
  refine ⟨?_, ?_, ?_⟩
  · have h0 : diagPoly 0 = 1 := by unfold diagPoly; norm_num
    have h1 : diagPoly 1 = -2 := by unfold diagPoly; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (diagPoly 1) (diagPoly 0) := by
      rw [h0, h1]; constructor <;> norm_num
    rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hmem with
      ⟨r1, ⟨hr1_0, hr1_1⟩, hr1_eq⟩
    have hne0 : r1 ≠ 0 := by intro h; rw [h, h0] at hr1_eq; norm_num at hr1_eq
    have hne1 : r1 ≠ 1 := by intro h; rw [h, h1] at hr1_eq; norm_num at hr1_eq
    exact ⟨r1, lt_of_le_of_ne hr1_0 hne0.symm, lt_of_le_of_ne hr1_1 hne1, hr1_eq⟩
  · have h3 : diagPoly 3 = -80 := by unfold diagPoly; norm_num
    have h4 : diagPoly 4 = 1 := by unfold diagPoly; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (diagPoly 3) (diagPoly 4) := by
      rw [h3, h4]; constructor <;> norm_num
    rcases intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn hmem with
      ⟨r2, ⟨hr2_3, hr2_4⟩, hr2_eq⟩
    have hne3 : r2 ≠ 3 := by intro h; rw [h, h3] at hr2_eq; norm_num at hr2_eq
    have hne4 : r2 ≠ 4 := by intro h; rw [h, h4] at hr2_eq; norm_num at hr2_eq
    exact ⟨r2, lt_of_le_of_ne hr2_3 hne3.symm, lt_of_le_of_ne hr2_4 hne4, hr2_eq⟩
  · intro x hx
    have h5 : HasDerivAt (fun u : ℝ => u ^ 5) (5 * x ^ 4) x := by
      simpa using hasDerivAt_pow 5 x
    have h4 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have hd := (h5.sub (h4.const_mul 4)).add (hasDerivAt_const x (1 : ℝ))
    change HasDerivAt diagPoly _ x at hd
    rw [hd.deriv]
    have hx3 : 0 < x ^ 3 := by positivity
    have hfac : 5 * x ^ 4 - 4 * (4 * x ^ 3) + 0 = x ^ 3 * (5 * x - 16) := by ring
    rw [hfac]
    exact mul_pos hx3 (by linarith)

end BioProblems.NoiseInducedCRNStabilization
