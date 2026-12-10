import BioProblems.Statements.RNAMotzkinMotifsA187259

/-!
# BioProblems Clean-Room Proof: RNA Secondary Structure Loop Motifs Recurrence (OEIS A187259)
Proven independently from scratch via algebraic radical elimination and formal differentiation
in `ℚ⟦X⟧` without consulting any third-party proof.
-/

namespace BioProblems.Proofs.RNAMotzkinMotifsA187259

open PowerSeries BioProblems.Statements.RNAMotzkinMotifsA187259

noncomputable section

private def Rpoly : ℚ⟦X⟧ := X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1
private def R1poly : ℚ⟦X⟧ := 4 * X ^ 3 - 6 * X ^ 2 - 2 * X - 2
private def R2poly : ℚ⟦X⟧ := 12 * X ^ 2 - 12 * X - 2
private def Dppoly : ℚ⟦X⟧ := 2 * X * (1 - X) * Rpoly
private def D1poly : ℚ⟦X⟧ := -12 * X ^ 5 + 30 * X ^ 4 - 8 * X ^ 3 + 6 * X ^ 2 - 12 * X + 2
private def D2poly : ℚ⟦X⟧ := -60 * X ^ 4 + 120 * X ^ 3 - 24 * X ^ 2 + 12 * X - 12
private def Apoly : ℚ⟦X⟧ := 2 * X ^ 7 - 6 * X ^ 6 + 8 * X ^ 5 - 17 * X ^ 4 + 6 * X ^ 3 - 11 * X ^ 2 + 12 * X - 3
private def A1poly : ℚ⟦X⟧ := 14 * X ^ 6 - 36 * X ^ 5 + 40 * X ^ 4 - 68 * X ^ 3 + 18 * X ^ 2 - 22 * X + 12
private def A2poly : ℚ⟦X⟧ := 84 * X ^ 5 - 180 * X ^ 4 + 160 * X ^ 3 - 204 * X ^ 2 + 36 * X - 22
private def Bpoly : ℚ⟦X⟧ := -2 * X ^ 5 + 6 * X ^ 4 - 4 * X ^ 3 + 5 * X ^ 2 - 9 * X + 3
private def B1poly : ℚ⟦X⟧ := -10 * X ^ 4 + 24 * X ^ 3 - 12 * X ^ 2 + 10 * X - 9
private def B2poly : ℚ⟦X⟧ := -40 * X ^ 3 + 72 * X ^ 2 - 24 * X + 10
private def P0poly : ℚ⟦X⟧ := 384922 * X ^ 7 - 471028 * X ^ 6 - 456912 * X ^ 5 + 913280 * X ^ 4 +
  1193176 * X ^ 3 - 2694921 * X ^ 2 + 1042699 * X + 187991
private def P1poly : ℚ⟦X⟧ := -384922 * X ^ 8 + 855950 * X ^ 7 - 14116 * X ^ 6 - 929642 * X ^ 5 +
  1872053 * X ^ 4 - 2659668 * X ^ 3 + 788000 * X ^ 2 + 102055 * X
private def P2poly : ℚ⟦X⟧ := -143511 * X ^ 9 + 592791 * X ^ 8 - 587317 * X ^ 7 + 176865 * X ^ 6 -
  549823 * X ^ 5 + 587317 * X ^ 4 - 33354 * X ^ 3 - 42968 * X ^ 2
private def RHSpoly : ℚ⟦X⟧ := -C 384922 * X ^ 7 - C 977438 * X ^ 6
private def u1poly : ℚ⟦X⟧ := -4 * X ^ 12 + 24 * X ^ 11 - 32 * X ^ 10 - 28 * X ^ 9 + 26 * X ^ 8 +
  40 * X ^ 7 + 92 * X ^ 6 - 100 * X ^ 5 + 46 * X ^ 4 - 48 * X ^ 3 + 68 * X ^ 2 - 36 * X + 6
private def u2poly : ℚ⟦X⟧ := 48 * X ^ 15 - 360 * X ^ 14 + 936 * X ^ 13 - 1200 * X ^ 12 + 1800 * X ^ 11 -
  3096 * X ^ 10 + 3168 * X ^ 9 - 3528 * X ^ 8 + 3240 * X ^ 7 - 3384 * X ^ 6 + 2592 * X ^ 5 -
  1512 * X ^ 4 + 1176 * X ^ 3 - 720 * X ^ 2 + 216 * X - 24
private def v1poly : ℚ⟦X⟧ := 8 * X ^ 10 - 40 * X ^ 9 + 56 * X ^ 8 - 8 * X ^ 7 - 68 * X ^ 6 +
  100 * X ^ 5 - 40 * X ^ 4 + 44 * X ^ 3 - 88 * X ^ 2 + 60 * X - 12
private def v2poly : ℚ⟦X⟧ := 288 * X ^ 12 - 2496 * X ^ 11 + 7200 * X ^ 10 - 9024 * X ^ 9 + 5376 * X ^ 8 -
  4608 * X ^ 7 + 7008 * X ^ 6 - 6336 * X ^ 5 + 3840 * X ^ 4 - 3072 * X ^ 3 + 2208 * X ^ 2 -
  768 * X + 96

private lemma hu1_eq : Dppoly * A1poly - D1poly * Apoly = u1poly := by
  unfold Dppoly Rpoly D1poly Apoly A1poly u1poly; ring

private lemma hu2_eq : Dppoly ^ 2 * A2poly - 2 * D1poly * u1poly - Dppoly * D2poly * Apoly = u2poly := by
  unfold Dppoly Rpoly D1poly D2poly Apoly A2poly u1poly u2poly; ring

private lemma hv1_eq : 2 * Rpoly * Dppoly * B1poly + Dppoly * Bpoly * R1poly - 2 * Rpoly * D1poly * Bpoly =
    Rpoly * v1poly := by
  unfold Dppoly Rpoly R1poly D1poly Bpoly B1poly v1poly; ring

private lemma hv2_eq : 4 * Rpoly ^ 2 * Dppoly ^ 2 * B2poly + 4 * Rpoly * Dppoly ^ 2 * B1poly * R1poly +
    Dppoly ^ 2 * Bpoly * (2 * Rpoly * R2poly - R1poly ^ 2) - 4 * Rpoly * D1poly * (Rpoly * v1poly) -
    4 * Rpoly ^ 2 * Dppoly * D2poly * Bpoly = Rpoly ^ 2 * v2poly := by
  unfold Dppoly Rpoly R1poly R2poly D1poly D2poly Bpoly B1poly B2poly v1poly v2poly; ring

private lemma hU_zero : P2poly * u2poly + Dppoly * P1poly * u1poly +
    Dppoly ^ 2 * P0poly * Apoly - Dppoly ^ 3 * RHSpoly = 0 := by
  unfold Dppoly Rpoly Apoly P0poly P1poly P2poly RHSpoly u1poly u2poly
  simp only [map_ofNat]
  ring

private lemma hV_zero : P2poly * v2poly + 2 * Dppoly * P1poly * v1poly +
    4 * Dppoly ^ 2 * P0poly * Bpoly = 0 := by
  unfold Dppoly Rpoly Bpoly P0poly P1poly P2poly v1poly v2poly
  ring

private lemma hode_eq (T G : ℚ⟦X⟧)
    (hT : T = 1 + X * T + X ^ 2 * T * (T - 1))
    (hG : G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1)) :
    (d⁄dX ℚ) ((d⁄dX ℚ) G) * P2poly + (d⁄dX ℚ) G * P1poly + G * P0poly = RHSpoly := by
  let D := d⁄dX ℚ
  let S : ℚ⟦X⟧ := 1 - X + X ^ 2 - 2 * X ^ 2 * T
  have hT0 : X ^ 2 * T ^ 2 + (X - X ^ 2 - 1) * T + 1 = 0 := by linear_combination -hT
  have hS2 : S ^ 2 = Rpoly := by
    dsimp [S]; unfold Rpoly; linear_combination 4 * X ^ 2 * hT0
  let invN : ℚ⟦X⟧ := -T * X ^ 4 + T * X ^ 3 - T * X ^ 2 + X ^ 4 - 2 * X ^ 3 + X ^ 2 - 2 * X + 1
  let q1 : ℚ⟦X⟧ := T * X ^ 4 - T * X ^ 3 + T * X ^ 2 + 2 * X ^ 2
  let qN : ℚ⟦X⟧ := 2 * X ^ 2 * (3 * T ^ 3 * X ^ 4 * (-X ^ 2 + X - 1) +
    2 * T ^ 2 * X ^ 4 * (2 * X ^ 2 - 2 * X - 1) +
    T * X ^ 2 * (-X ^ 4 + X ^ 3 + 4 * X ^ 2 + 3 * X - 3) -
    X ^ 4 + 2 * X ^ 3 + X ^ 2 + 6 * X - 3)
  have hG0 : Dppoly * G = Apoly + Bpoly * S := by
    dsimp [S, invN, q1, qN]; unfold Dppoly Apoly Bpoly Rpoly
    linear_combination 2 * X * invN * hG + (qN - 2 * X * (1 - X) * G * q1) * hT0
  have hDS_raw := congrArg D hS2
  simp [D, Rpoly, ← map_ofNat C] at hDS_raw
  simp [map_ofNat] at hDS_raw
  have hDS : 2 * Rpoly * D S = R1poly * S := by
    have hmul := congrArg (S * ·) hDS_raw
    dsimp [D] at hmul ⊢
    unfold Rpoly at hS2
    unfold Rpoly R1poly
    linear_combination hmul - 2 * (D S) * hS2
  have hD2S_raw := congrArg D hDS
  simp [D, Rpoly, R1poly, ← map_ofNat C] at hD2S_raw
  simp [map_ofNat] at hD2S_raw
  have hD2S : 4 * Rpoly ^ 2 * D (D S) = (2 * Rpoly * R2poly - R1poly ^ 2) * S := by
    dsimp [D] at hD2S_raw hDS ⊢
    unfold Rpoly R1poly at hDS
    unfold Rpoly R1poly R2poly
    linear_combination 2 * (X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1) * hD2S_raw -
      (4 * X ^ 3 - 6 * X ^ 2 - 2 * X - 2) * hDS
  have hDG1 := congrArg D hG0
  simp [D, Dppoly, Rpoly, Apoly, Bpoly, ← map_ofNat C] at hDG1
  simp [map_ofNat] at hDG1
  have hE1 : Dppoly * D G + D1poly * G = A1poly + B1poly * S + Bpoly * D S := by
    dsimp [D] at hDG1 ⊢
    unfold Dppoly D1poly A1poly B1poly Bpoly Rpoly
    linear_combination hDG1
  have hDG2 := congrArg D hE1
  simp [D, Dppoly, D1poly, Rpoly, A1poly, B1poly, Bpoly, ← map_ofNat C] at hDG2
  simp [map_ofNat] at hDG2
  have hE2 : Dppoly * D (D G) + 2 * D1poly * D G + D2poly * G =
      A2poly + B2poly * S + 2 * B1poly * D S + Bpoly * D (D S) := by
    dsimp [D] at hDG2 ⊢
    unfold Dppoly D1poly D2poly A2poly B1poly B2poly Bpoly Rpoly
    linear_combination hDG2
  have hG1 : 2 * Rpoly * Dppoly ^ 2 * D G = 2 * Rpoly * u1poly + Rpoly * v1poly * S := by
    linear_combination 2 * Rpoly * Dppoly * hE1 - 2 * Rpoly * D1poly * hG0 +
      Dppoly * Bpoly * hDS + 2 * Rpoly * hu1_eq + S * hv1_eq
  have hG2 : 4 * Rpoly ^ 2 * Dppoly ^ 3 * D (D G) = 4 * Rpoly ^ 2 * u2poly + Rpoly ^ 2 * v2poly * S := by
    linear_combination 4 * Rpoly ^ 2 * Dppoly ^ 2 * hE2 - 4 * Rpoly * D1poly * hG1 -
      4 * Rpoly ^ 2 * Dppoly * D2poly * hG0 + 4 * Rpoly * Dppoly ^ 2 * B1poly * hDS +
      Dppoly ^ 2 * Bpoly * hD2S + 4 * Rpoly ^ 2 * hu2_eq + S * hv2_eq
  have hmul : 4 * Rpoly ^ 2 * Dppoly ^ 3 * (P2poly * D (D G) + P1poly * D G + P0poly * G - RHSpoly) = 0 := by
    have hcomb : 4 * Rpoly ^ 2 * Dppoly ^ 3 * (P2poly * D (D G) + P1poly * D G + P0poly * G - RHSpoly) =
        P2poly * (4 * Rpoly ^ 2 * Dppoly ^ 3 * D (D G)) +
        2 * Rpoly * Dppoly * P1poly * (2 * Rpoly * Dppoly ^ 2 * D G) +
        4 * Rpoly ^ 2 * Dppoly ^ 2 * P0poly * (Dppoly * G) -
        4 * Rpoly ^ 2 * Dppoly ^ 3 * RHSpoly := by ring
    rw [hcomb, hG2, hG1, hG0]
    linear_combination 4 * Rpoly ^ 2 * hU_zero + Rpoly ^ 2 * S * hV_zero
  have h2_ne : (2 : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [map_ofNat] at hc
  have h4_ne : (4 : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [map_ofNat] at hc
  have hR_ne : (Rpoly : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [Rpoly] at hc
  have h1X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h0 => by
    have hc := congrArg PowerSeries.constantCoeff h0; simp at hc
  have hDp_ne : (Dppoly : ℚ⟦X⟧) ≠ 0 := by
    unfold Dppoly
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne X_ne_zero) h1X_ne) hR_ne
  have hM_ne : (4 * Rpoly ^ 2 * Dppoly ^ 3 : ℚ⟦X⟧) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4_ne (pow_ne_zero 2 hR_ne)) (pow_ne_zero 3 hDp_ne)
  have h := sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hM_ne)
  linear_combination h

theorem solution_main : Target := by
  intro T G hT hG n hn
  let D := d⁄dX ℚ
  have hode := hode_eq T G hT hG
  have hrew : D (D G) * P2poly + D G * P1poly + G * P0poly =
      -C 143511 * (D (D G) * X ^ 9) + C 592791 * (D (D G) * X ^ 8) -
      C 587317 * (D (D G) * X ^ 7) + C 176865 * (D (D G) * X ^ 6) -
      C 549823 * (D (D G) * X ^ 5) + C 587317 * (D (D G) * X ^ 4) -
      C 33354 * (D (D G) * X ^ 3) - C 42968 * (D (D G) * X ^ 2) -
      C 384922 * (D G * X ^ 8) + C 855950 * (D G * X ^ 7) -
      C 14116 * (D G * X ^ 6) - C 929642 * (D G * X ^ 5) +
      C 1872053 * (D G * X ^ 4) - C 2659668 * (D G * X ^ 3) +
      C 788000 * (D G * X ^ 2) + C 102055 * (D G * X ^ 1) +
      C 384922 * (G * X ^ 7) - C 471028 * (G * X ^ 6) -
      C 456912 * (G * X ^ 5) + C 913280 * (G * X ^ 4) +
      C 1193176 * (G * X ^ 3) - C 2694921 * (G * X ^ 2) +
      C 1042699 * (G * X ^ 1) + C 187991 * G := by
    unfold P2poly P1poly P0poly
    simp only [map_ofNat]
    ring
  rw [hrew] at hode
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have hc := congrArg (coeff (k + 8)) hode
  have hR0 : coeff (k + 8) RHSpoly = 0 := by
    unfold RHSpoly
    simp [coeff_X_pow, show k + 8 ≠ 7 by omega, show k + 8 ≠ 6 by omega]
  rw [hR0] at hc
  rcases k with _ | k <;>
    simp [D, coeff_mul_X_pow', coeff_derivative] at hc ⊢ <;>
    linear_combination hc

end

end BioProblems.Proofs.RNAMotzkinMotifsA187259
