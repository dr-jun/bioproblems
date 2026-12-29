import BioProblems.Statements.SaddleNodeLoopNeuralCoding

/-!
# Proofs for Qualitative Changes in Spike-Based Neural Coding and Synchronization at the Saddle-Node Loop Bifurcation

Complete machine-checked Lean 4 proofs for Hesse, Schleimer, and Schreiber (2016/2017),
Phys. Rev. E 95:052203, arXiv:1606.07398.
-/

namespace BioProblems.SaddleNodeLoopNeuralCoding

theorem solution_snic_normal_form_solution_and_period :
    StatementSNICNormalForm := by
  intro s t hs hcos
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have hrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun u => Real.sqrt s * u) (Real.sqrt s) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt s)
    have htan := (Real.hasDerivAt_tan hcos).comp t h1
    have hmul := htan.const_mul (Real.sqrt s)
    change HasDerivAt (snicOrbit s) _ t at hmul
    rw [hmul.deriv]
    unfold snicOrbit
    rw [Real.tan_eq_sin_div_cos]
    have hcs := Real.sin_sq_add_cos_sq (Real.sqrt s * t)
    field_simp [hcos]
    rw [hsq]
    nlinarith [Real.mul_self_sqrt (le_of_lt hs)]
  · unfold snicOrbit
    rw [mul_neg, Real.tan_neg]
    ring
  · ring
  · field_simp [hrt_ne, hpi_ne]

theorem solution_snic_adjoint_prc_reflection_symmetry :
    StatementSNICAdjointPRC := by
  intro s c t hs hc hcos
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun u => Real.sqrt s * u) (Real.sqrt s) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt s)
    have hcos_d := h1.cos
    have hpow := hcos_d.pow 2
    change HasDerivAt (fun u => (Real.cos (Real.sqrt s * u)) ^ 2) _ t at hpow
    have hmul := hpow.const_mul c
    change HasDerivAt (snicPRC s c) _ t at hmul
    rw [hmul.deriv]
    unfold snicOrbit snicPRC
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  · unfold snicPRC
    exact mul_pos hc (sq_pos_of_ne_zero hcos)
  · unfold snicPRC
    rw [mul_neg, Real.cos_neg]
  · unfold snicPRC
    rw [mul_zero, Real.cos_zero, one_pow, mul_one]
    have hle : Real.cos (Real.sqrt s * t) ^ 2 ≤ 1 := Real.cos_sq_le_one (Real.sqrt s * t)
    nlinarith
  · unfold snicPRC
    simp

theorem solution_phase_locking_odd_interaction_and_synchrony :
    StatementPhaseLockingOddInteraction := by
  intro Q psi df M
  unfold oddInteraction
  refine ⟨by ring, by simp, ?_⟩
  intro hbound hzero
  have hEq : df = -oddInteraction Q psi := by
    unfold oddInteraction; linarith
  rw [hEq, abs_neg]
  exact hbound psi

theorem solution_lyapunov_reliability_nonpositivity :
    StatementReliabilityLyapunov := by
  intro N eps c w zp hw
  have hsum_nn : 0 ≤ ∑ k : Fin N, w k * (zp k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (sq_nonneg (zp k)))
  refine ⟨?_, ?_, ?_⟩
  · unfold discreteLyapunov
    nlinarith [sq_nonneg eps]
  · rintro ⟨heps, k0, hwk0, hzk0⟩
    unfold discreteLyapunov
    have hterm_pos : 0 < w k0 * (zp k0) ^ 2 := mul_pos hwk0 (sq_pos_of_ne_zero hzk0)
    have hle : w k0 * (zp k0) ^ 2 ≤ ∑ k : Fin N, w k * (zp k) ^ 2 :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hw k) (sq_nonneg (zp k))) (Finset.mem_univ k0)
    have hsum_pos : 0 < ∑ k : Fin N, w k * (zp k) ^ 2 := lt_of_lt_of_le hterm_pos hle
    have heps_sq : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    nlinarith
  · unfold discreteLyapunov
    ring

theorem solution_wang_buzsaki_gating_invariance_and_bounds :
    StatementWangBuzsakiGating := by
  constructor
  · intro alpha beta g ha hb
    have hab : 0 < alpha + beta := by linarith
    refine ⟨div_pos ha hab, (div_lt_one hab).mpr (by linarith), ?_, ?_, ?_⟩
    · unfold wbGatingRhs; linarith
    · unfold wbGatingRhs; linarith
    · unfold wbGatingRhs
      constructor
      · intro h0
        exact (eq_div_iff (ne_of_gt hab)).mpr (by linarith)
      · intro heq
        rw [heq]
        field_simp [ne_of_gt hab]
        ring
  · intro u betaRaw hu hb
    unfold wbMInfPrinted wbMInfStandard
    have hden1 : u - betaRaw < 0 := by linarith
    have hden2 : -(1 / 10 : ℝ) * u + (1 / 10 : ℝ) * betaRaw > 0 := by linarith
    have hden3 : -u + betaRaw ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · field_simp [ne_of_lt hden1, ne_of_gt hden2, hden3]
      ring
    · exact div_pos_of_neg_of_neg hu hden1
    · rw [div_lt_one_of_neg hden1]
      linarith

end BioProblems.SaddleNodeLoopNeuralCoding
