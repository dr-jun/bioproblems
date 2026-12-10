import BioProblems.Statements.RNAMotzkinPathsA190160

/-!
# BioProblems Clean-Room Proof: RNA Secondary Structure Recurrence (OEIS A190160)
Proven independently from scratch via algebraic differentiation in `ℚ⟦X⟧` without consulting
any third-party proof.
-/

namespace BioProblems.Proofs.RNAMotzkinPathsA190160

open PowerSeries BioProblems.Statements.RNAMotzkinPathsA190160

theorem solution_main : Target := by
  intro G hG n hn
  let D := d⁄dX ℚ
  let A : ℚ⟦X⟧ := -(X ^ 2) * (X - 1) ^ 3
  let B : ℚ⟦X⟧ := -X ^ 4 + 3 * X ^ 3 - 2 * X ^ 2 + 2 * X - 1
  let Cc : ℚ⟦X⟧ := 1 - X
  have h0 : A * G ^ 2 + B * G + Cc = 0 := by
    dsimp [A, B, Cc]
    linear_combination -hG
  have h1 := congrArg D h0
  simp [D, A, B, Cc, ← map_ofNat C] at h1
  simp [map_ofNat] at h1
  let P0 : ℚ⟦X⟧ := -X ^ 9 + 7 * X ^ 8 - 9 * X ^ 7 - 9 * X ^ 6 + 18 * X ^ 5 -
    7 * X ^ 4 - 15 * X ^ 3 + 22 * X ^ 2 - 11 * X + 2
  let P1 : ℚ⟦X⟧ := -X ^ 10 + 7 * X ^ 9 - 15 * X ^ 8 + 9 * X ^ 7 + 6 * X ^ 6 -
    8 * X ^ 5 - 2 * X ^ 4 + 8 * X ^ 3 - 5 * X ^ 2 + X
  let R160 : ℚ⟦X⟧ := -C 2 * X ^ 6 + C 8 * X ^ 5 - C 14 * X ^ 4 + C 4 * X ^ 3 +
    C 10 * X ^ 2 - C 8 * X + C 2
  let Q : ℚ⟦X⟧ := 3 * X ^ 9 - 18 * X ^ 8 + 39 * X ^ 7 - 36 * X ^ 6 + 6 * X ^ 5 +
    8 * X ^ 4 - 14 * X ^ 3 + 16 * X ^ 2 - 9 * X + 2
  have hmul : (2 * A * G + B) * (P1 * D G + P0 * G - R160) = 0 := by
    dsimp [A, B, P0, P1, R160, Q, D] at h0 h1 ⊢
    simp only [map_ofNat]
    linear_combination P1 * h1 + Q * h0
  have hS_ne : (2 * A * G + B : ℚ⟦X⟧) ≠ 0 := by
    intro hzero
    have hc := congrArg PowerSeries.constantCoeff hzero
    simp [A, B] at hc
  have hode : D G * P1 + G * P0 = R160 := by
    have h := sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hS_ne)
    linear_combination h
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have hc := congrArg (coeff (k + 9)) hode
  have hR0 : coeff (k + 9) R160 = 0 := by
    dsimp [R160]
    simp [coeff_X_pow, show k + 9 ≠ 6 by omega, show k + 9 ≠ 5 by omega,
      show k + 9 ≠ 4 by omega, show k + 9 ≠ 3 by omega, show k + 9 ≠ 2 by omega]
  rw [hR0] at hc
  have hrew : D G * P1 + G * P0 =
      -(D G * X ^ 10) + C 7 * (D G * X ^ 9) - C 15 * (D G * X ^ 8) + C 9 * (D G * X ^ 7) +
      C 6 * (D G * X ^ 6) - C 8 * (D G * X ^ 5) - C 2 * (D G * X ^ 4) + C 8 * (D G * X ^ 3) -
      C 5 * (D G * X ^ 2) + D G * X ^ 1 -
      G * X ^ 9 + C 7 * (G * X ^ 8) - C 9 * (G * X ^ 7) - C 9 * (G * X ^ 6) +
      C 18 * (G * X ^ 5) - C 7 * (G * X ^ 4) - C 15 * (G * X ^ 3) + C 22 * (G * X ^ 2) -
      C 11 * (G * X ^ 1) + C 2 * G := by
    dsimp [P1, P0]
    simp only [map_ofNat]
    ring
  rw [hrew] at hc
  rcases k with _ | k <;>
    simp [D, coeff_mul_X_pow', coeff_derivative] at hc ⊢ <;>
    linear_combination hc

end BioProblems.Proofs.RNAMotzkinPathsA190160
