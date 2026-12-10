import BioProblems.Statements.RNAMotzkinSubwordsA190163

/-!
# BioProblems Clean-Room Proof: RNA Secondary Structure Subwords Recurrence (OEIS A190163)
Proven independently from scratch via algebraic radical elimination and formal differentiation
in `ℚ⟦X⟧` without consulting any third-party proof.
-/

namespace BioProblems.Proofs.RNAMotzkinSubwordsA190163

open PowerSeries BioProblems.Statements.RNAMotzkinSubwordsA190163

theorem solution_main : Target := by
  intro T G hT hG n hn
  let D := d⁄dX ℚ
  let R : ℚ⟦X⟧ := X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1
  let R1 : ℚ⟦X⟧ := 4 * X ^ 3 - 6 * X ^ 2 - 2 * X - 2
  let R2 : ℚ⟦X⟧ := 12 * X ^ 2 - 12 * X - 2
  let S : ℚ⟦X⟧ := 1 - X + X ^ 2 - 2 * X ^ 2 * T
  have hT0 : X ^ 2 * T ^ 2 + (X - X ^ 2 - 1) * T + 1 = 0 := by linear_combination -hT
  have hS2 : S ^ 2 = R := by
    dsimp [S, R]
    linear_combination 4 * X ^ 2 * hT0
  let invN : ℚ⟦X⟧ := -T * X ^ 4 + T * X ^ 3 - T * X ^ 2 + X ^ 4 - 2 * X ^ 3 + X ^ 2 - 2 * X + 1
  let q1 : ℚ⟦X⟧ := T * X ^ 4 - T * X ^ 3 + T * X ^ 2 + 2 * X ^ 2
  let qN : ℚ⟦X⟧ := 2 * X ^ 2 * (T ^ 3 * X ^ 4 * (-X ^ 2 + X - 1) +
    2 * T ^ 2 * X ^ 5 * (X - 1) + T * X ^ 2 * (-X ^ 4 + X ^ 3 + 2 * X ^ 2 + X - 1) -
    X ^ 4 + X ^ 2 + 2 * X - 1)
  let Dp : ℚ⟦X⟧ := 2 * X * (1 - X) * R
  let A : ℚ⟦X⟧ := 2 * X ^ 5 - 5 * X ^ 4 - 3 * X ^ 2 + 4 * X - 1
  let B : ℚ⟦X⟧ := 2 * X ^ 4 + X ^ 2 - 3 * X + 1
  have hG0 : Dp * G = A + B * S := by
    dsimp [Dp, A, B, S, R, invN, q1, qN]
    linear_combination 2 * X * invN * hG + (qN - 2 * X * (1 - X) * G * q1) * hT0
  have hDS_raw := congrArg D hS2
  simp [D, R, ← map_ofNat C] at hDS_raw
  simp [map_ofNat] at hDS_raw
  have hDS : 2 * R * D S = R1 * S := by
    have hmul := congrArg (S * ·) hDS_raw
    dsimp [D, R, R1] at hmul ⊢
    linear_combination hmul - 2 * (D S) * hS2
  have hD2S_raw := congrArg D hDS
  simp [D, R, R1, ← map_ofNat C] at hD2S_raw
  simp [map_ofNat] at hD2S_raw
  have hD2S : 4 * R ^ 2 * D (D S) = (2 * R * R2 - R1 ^ 2) * S := by
    dsimp [D, R, R1, R2] at hD2S_raw hDS ⊢
    linear_combination 2 * R * hD2S_raw - R1 * hDS
  let D1 : ℚ⟦X⟧ := -12 * X ^ 5 + 30 * X ^ 4 - 8 * X ^ 3 + 6 * X ^ 2 - 12 * X + 2
  let D2 : ℚ⟦X⟧ := -60 * X ^ 4 + 120 * X ^ 3 - 24 * X ^ 2 + 12 * X - 12
  let A1 : ℚ⟦X⟧ := 10 * X ^ 4 - 20 * X ^ 3 - 6 * X + 4
  let A2 : ℚ⟦X⟧ := 40 * X ^ 3 - 60 * X ^ 2 - 6
  let B1 : ℚ⟦X⟧ := 8 * X ^ 3 + 2 * X - 3
  let B2 : ℚ⟦X⟧ := 24 * X ^ 2 + 2
  have hDG1 := congrArg D hG0
  simp [D, Dp, R, A, B, ← map_ofNat C] at hDG1
  simp [map_ofNat] at hDG1
  have hE1 : Dp * D G + D1 * G = A1 + B1 * S + B * D S := by
    dsimp [Dp, D1, A1, B1, B, R, D] at hDG1 ⊢
    linear_combination hDG1
  have hDG2 := congrArg D hE1
  simp [D, Dp, D1, R, A1, B1, B, ← map_ofNat C] at hDG2
  simp [map_ofNat] at hDG2
  have hE2 : Dp * D (D G) + 2 * D1 * D G + D2 * G = A2 + B2 * S + 2 * B1 * D S + B * D (D S) := by
    dsimp [Dp, D1, D2, A2, B1, B2, B, R, D] at hDG2 ⊢
    linear_combination hDG2
  have hG1 : 2 * R * Dp ^ 2 * D G =
      2 * R * Dp * (A1 + B1 * S) + Dp * B * R1 * S - 2 * R * D1 * (A + B * S) := by
    linear_combination 2 * R * Dp * hE1 - 2 * R * D1 * hG0 + Dp * B * hDS
  have hG2 : 4 * R ^ 2 * Dp ^ 3 * D (D G) =
      4 * R ^ 2 * Dp ^ 2 * (A2 + B2 * S) + 4 * R * Dp ^ 2 * B1 * R1 * S +
      Dp ^ 2 * B * (2 * R * R2 - R1 ^ 2) * S -
      4 * R * D1 * (2 * R * Dp * (A1 + B1 * S) + Dp * B * R1 * S - 2 * R * D1 * (A + B * S)) -
      4 * R ^ 2 * Dp * D2 * (A + B * S) := by
    linear_combination 4 * R ^ 2 * Dp ^ 2 * hE2 - 4 * R * D1 * hG1 -
      4 * R ^ 2 * Dp * D2 * hG0 + 4 * R * Dp ^ 2 * B1 * hDS + Dp ^ 2 * B * hD2S
  let P0 : ℚ⟦X⟧ := 7 * X ^ 4 - 11 * X ^ 3 + 35 * X ^ 2 - 44 * X + 28
  let P1 : ℚ⟦X⟧ := -2 * X ^ 7 + 13 * X ^ 6 - 14 * X ^ 5 - 6 * X ^ 4 + 17 * X ^ 3 - 46 * X ^ 2 + 20 * X
  let P2 : ℚ⟦X⟧ := -X ^ 8 + 7 * X ^ 7 - 13 * X ^ 6 + 5 * X ^ 5 - 7 * X ^ 4 + 13 * X ^ 3 - 4 * X ^ 2
  have hmul : 4 * R ^ 2 * Dp ^ 3 * (P2 * D (D G) + P1 * D G + P0 * G) = 0 := by
    have hcomb : 4 * R ^ 2 * Dp ^ 3 * (P2 * D (D G) + P1 * D G + P0 * G) =
        P2 * (4 * R ^ 2 * Dp ^ 3 * D (D G)) +
        2 * R * Dp * P1 * (2 * R * Dp ^ 2 * D G) +
        4 * R ^ 2 * Dp ^ 2 * P0 * (Dp * G) := by ring
    rw [hcomb, hG2, hG1, hG0]
    dsimp [R, R1, R2, Dp, D1, D2, A, A1, A2, B, B1, B2, P0, P1, P2]
    ring
  have h2_ne : (2 : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [map_ofNat] at hc
  have h4_ne : (4 : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [map_ofNat] at hc
  have hR_ne : (R : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [R] at hc
  have h1X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp at hc
  have hDp_ne : (Dp : ℚ⟦X⟧) ≠ 0 := by
    dsimp [Dp]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne X_ne_zero) h1X_ne) hR_ne
  have hM_ne : (4 * R ^ 2 * Dp ^ 3 : ℚ⟦X⟧) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4_ne (pow_ne_zero 2 hR_ne)) (pow_ne_zero 3 hDp_ne)
  have hode : D (D G) * P2 + D G * P1 + G * P0 = 0 := by
    have h := (mul_eq_zero.1 hmul).resolve_left hM_ne
    linear_combination h
  have hrew : D (D G) * P2 + D G * P1 + G * P0 =
      -(D (D G) * X ^ 8) + C 7 * (D (D G) * X ^ 7) - C 13 * (D (D G) * X ^ 6) +
      C 5 * (D (D G) * X ^ 5) - C 7 * (D (D G) * X ^ 4) + C 13 * (D (D G) * X ^ 3) -
      C 4 * (D (D G) * X ^ 2) -
      C 2 * (D G * X ^ 7) + C 13 * (D G * X ^ 6) - C 14 * (D G * X ^ 5) -
      C 6 * (D G * X ^ 4) + C 17 * (D G * X ^ 3) - C 46 * (D G * X ^ 2) + C 20 * (D G * X ^ 1) +
      C 7 * (G * X ^ 4) - C 11 * (G * X ^ 3) + C 35 * (G * X ^ 2) - C 44 * (G * X ^ 1) +
      C 28 * G := by
    dsimp [P2, P1, P0]
    simp only [map_ofNat]
    ring
  rw [hrew] at hode
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have hc := congrArg (coeff (k + 6)) hode
  rcases k with _ | _ | k <;>
    simp [D, coeff_mul_X_pow', coeff_derivative] at hc ⊢ <;>
    linear_combination hc

end BioProblems.Proofs.RNAMotzkinSubwordsA190163
