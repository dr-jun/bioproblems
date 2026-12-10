import BioProblems.Statements.GeneDriveLinearSpeed

/-!
# BioProblems Proof: Gene-Drive Pulled Wave Linear Speed Threshold (H1)
Problem ID: `gene-drive-spatial-spread-critical-wave`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.GeneDriveLinearSpeed

open BioProblems.Statements.GeneDriveLinearSpeed

theorem solution_H1 : TargetH1 := by
  intro D r hD hr
  have hDr : 0 < D * r := mul_pos hD hr
  have hDne : D ≠ 0 := ne_of_gt hD
  have hvlin_sq : (vLin D r) ^ 2 = 4 * D * r := by
    unfold vLin
    rw [mul_pow, Real.sq_sqrt (le_of_lt hDr)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro v lam hv0 hvlt
    unfold charPoly
    have hvsq : v ^ 2 < 4 * D * r := by
      rw [← hvlin_sq]
      nlinarith
    have hcomp : 4 * D * (D * lam ^ 2 - v * lam + r) = (2 * D * lam - v) ^ 2 + (4 * D * r - v ^ 2) := by
      ring
    have hpos : 0 < 4 * D * (D * lam ^ 2 - v * lam + r) := by
      rw [hcomp]
      have hsq : 0 ≤ (2 * D * lam - v) ^ 2 := sq_nonneg _
      linarith
    nlinarith
  · constructor
    · exact Real.sqrt_pos.mpr (div_pos hr hD)
    · unfold charPoly vLin
      have hrD : 0 ≤ r / D := le_of_lt (div_pos hr hD)
      rw [Real.sq_sqrt hrD]
      have hprod : Real.sqrt (D * r) * Real.sqrt (r / D) = r := by
        rw [← Real.sqrt_mul (le_of_lt hDr)]
        have heq : D * r * (r / D) = r ^ 2 := by field_simp [hDne]
        rw [heq, Real.sqrt_sq (le_of_lt hr)]
      have h1 : D * (r / D) = r := by field_simp [hDne]
      rw [h1]
      linarith
  · intro v hvge
    have hvpos : 0 < v := lt_of_lt_of_le (by unfold vLin; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hDr)) hvge
    have hdisc_nn : 0 ≤ v ^ 2 - 4 * D * r := by
      have hvsq : 4 * D * r ≤ v ^ 2 := by
        rw [← hvlin_sq]
        nlinarith [show 0 ≤ vLin D r by unfold vLin; positivity]
      linarith
    set s : ℝ := Real.sqrt (v ^ 2 - 4 * D * r)
    let lam : ℝ := (v + s) / (2 * D)
    refine ⟨lam, ?_, ?_⟩
    · dsimp [lam]
      have hsqnn : 0 ≤ s := Real.sqrt_nonneg _
      exact div_pos (by linarith) (by linarith)
    · unfold charPoly
      dsimp [lam]
      have h2D : 2 * D ≠ 0 := ne_of_gt (by linarith)
      have hsqrt_sq : s ^ 2 = v ^ 2 - 4 * D * r := Real.sq_sqrt hdisc_nn
      field_simp [h2D]
      nlinarith [hsqrt_sq]

end BioProblems.Proofs.GeneDriveLinearSpeed
