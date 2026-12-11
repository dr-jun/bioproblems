import BioProblems.Statements.CortexLandauGinzburg

/-!
# Verified Proofs for Landau–Ginzburg Mean-Field Theory of Cortex Dynamics

Machine-checked Lean 4 proofs for di Santo, Villegas, Burioni & Muñoz (2018), *PNAS*:
1. Synaptic-resource strip invariance and down-state stability threshold
   (`solution_down_state_and_invariance`).
2. Active-state cubic reduction and tricritical bistability criterion
   (`solution_active_cubic_and_tricriticality`).
3. Active-state Jacobian reduction and sharp necessary Hopf barrier `τ_R (b - 1/τ_D)² > 8`
   (`solution_hopf_synchronization_barrier`).
-/

namespace BioProblems.Proofs.CortexLandauGinzburg

open BioProblems.Statements.CortexLandauGinzburg

theorem solution_down_state_and_invariance : TargetDownStateAndInvariance := by
  refine ⟨?_, ?_⟩
  · intro p rho hrho
    constructor
    · unfold dR
      simp only [sub_zero, zero_mul, zero_div]
      exact div_pos p.h_xi p.h_tauR
    · unfold dR
      simp only [sub_self, zero_div, zero_sub]
      have hnonneg : 0 ≤ p.xi * rho / p.tauD :=
        div_nonneg (mul_nonneg (le_of_lt p.h_xi) hrho) (le_of_lt p.h_tauD)
      linarith
  · intro p
    have htr : 0 < 1 / p.tauR := div_pos one_pos p.h_tauR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold drho; ring
    · unfold dR; simp
    · unfold jac11; ring
    · rfl
    · unfold jac22; simp
    · intro hlt
      unfold jacTrace jacDet jac11 jac12 jac22
      constructor
      · simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_zero]
        linarith
      · have h1 : -p.a + p.xi + 2 * p.b * 0 - 3 * (0 : ℝ) ^ 2 = p.xi - p.a := by ring
        have h2 : -(1 / p.tauR + 0 / p.tauD) = -(1 / p.tauR) := by simp
        rw [h1, h2]
        nlinarith
    · intro hgt
      unfold jacDet jac11 jac12 jac22
      have h1 : -p.a + p.xi + 2 * p.b * 0 - 3 * (0 : ℝ) ^ 2 = p.xi - p.a := by ring
      have h2 : -(1 / p.tauR + 0 / p.tauD) = -(1 / p.tauR) := by simp
      rw [h1, h2]
      nlinarith

theorem solution_active_cubic_and_tricriticality : TargetActiveCubicAndTricriticality := by
  refine ⟨?_, ?_, ?_⟩
  · intro p rho hrho
    have hα_pos : 0 < alpha p := div_pos p.h_tauR p.h_tauD
    have hden_pos : 0 < 1 + alpha p * rho := by nlinarith
    have hden_ne : 1 + alpha p * rho ≠ 0 := ne_of_gt hden_pos
    have hd2_ne : p.tauD + p.tauR * rho ≠ 0 := by nlinarith [p.h_tauD, p.h_tauR]
    have hd3_ne : rho * p.tauR + p.tauD ≠ 0 := by nlinarith [p.h_tauD, p.h_tauR]
    have htR_ne : p.tauR ≠ 0 := ne_of_gt p.h_tauR
    have htD_ne : p.tauD ≠ 0 := ne_of_gt p.h_tauD
    constructor
    · unfold dR RNullcline alpha at *
      have hd' : 1 + p.tauR / p.tauD * rho ≠ 0 := hden_ne
      field_simp [htR_ne, htD_ne, hd', hd2_ne, hd3_ne]
      ring
    · unfold drho RNullcline activePoly alpha at *
      have hd' : 1 + p.tauR / p.tauD * rho ≠ 0 := hden_ne
      field_simp [htD_ne, hd', hd2_ne, hd3_ne]
      ring
  · intro p hxi hb
    set A : ℝ := alpha p
    set B : ℝ := 1 - A * p.b
    set C : ℝ := A * p.a - p.b
    have hA_pos : 0 < A := div_pos p.h_tauR p.h_tauD
    have hC_neg : C < 0 := by dsimp only [C]; linarith
    have hdisc_pos : 0 < B ^ 2 - 4 * A * C := by nlinarith [sq_nonneg B]
    set s : ℝ := Real.sqrt (B ^ 2 - 4 * A * C)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    have hs_sq : s ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hB_lt_s : |B| < s := by
      have hsq : B ^ 2 < s ^ 2 := by nlinarith
      have h1 : |B| ^ 2 < s ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg B, hs_pos]
    have hnum_pos : 0 < -B + s := by
      have hle : B ≤ |B| := le_abs_self B
      linarith
    set rhoStar : ℝ := (-B + s) / (2 * A)
    have hrho_pos : 0 < rhoStar := div_pos hnum_pos (by linarith)
    have hquad_zero : A * rhoStar ^ 2 + B * rhoStar + C = 0 := by
      have hA_ne : A ≠ 0 := ne_of_gt hA_pos
      dsimp only [rhoStar]
      field_simp [hA_ne]
      nlinarith [hs_sq]
    have hpoly_zero : activePoly p rhoStar = 0 := by
      unfold activePoly
      have : alpha p * rhoStar ^ 3 + (1 - alpha p * p.b) * rhoStar ^ 2 +
          (alpha p * p.a - p.b) * rhoStar + (p.a - p.xi) =
          rhoStar * (A * rhoStar ^ 2 + B * rhoStar + C) + (p.a - p.xi) := by
        dsimp only [A, B, C]
        ring
      rw [this, hquad_zero, hxi]
      ring
    have hden_pos : 0 < 1 + alpha p * rhoStar := by
      have : 0 < alpha p := div_pos p.h_tauR p.h_tauD
      nlinarith
    have hden_ne : 1 + alpha p * rhoStar ≠ 0 := ne_of_gt hden_pos
    have hd2_ne : p.tauD + p.tauR * rhoStar ≠ 0 := by nlinarith [p.h_tauD, p.h_tauR]
    have hd3_ne : rhoStar * p.tauR + p.tauD ≠ 0 := by nlinarith [p.h_tauD, p.h_tauR]
    have htR_ne : p.tauR ≠ 0 := ne_of_gt p.h_tauR
    have htD_ne : p.tauD ≠ 0 := ne_of_gt p.h_tauD
    refine ⟨rhoStar, hrho_pos, ?_, ?_⟩
    · have hrel : drho p 0 rhoStar (RNullcline p rhoStar) =
          -(rhoStar * activePoly p rhoStar) / (1 + alpha p * rhoStar) := by
        unfold drho RNullcline activePoly alpha at *
        have hd' : 1 + p.tauR / p.tauD * rhoStar ≠ 0 := hden_ne
        field_simp [htD_ne, hd', hd2_ne, hd3_ne]
        ring
      rw [hrel, hpoly_zero]
      simp
    · unfold dR RNullcline alpha at *
      have hd' : 1 + p.tauR / p.tauD * rhoStar ≠ 0 := hden_ne
      field_simp [htR_ne, htD_ne, hd', hd2_ne, hd3_ne]
      ring
  · intro p rho hxi hba hab hrho
    unfold activePoly
    have hα_pos : 0 < alpha p := div_pos p.h_tauR p.h_tauD
    have h1 : 0 < alpha p * rho ^ 3 := mul_pos hα_pos (pow_pos hrho 3)
    have h2 : 0 ≤ (1 - alpha p * p.b) * rho ^ 2 := mul_nonneg (by linarith) (sq_nonneg rho)
    have h3 : 0 ≤ (alpha p * p.a - p.b) * rho := mul_nonneg (by linarith) (le_of_lt hrho)
    linarith

theorem solution_hopf_synchronization_barrier : TargetHopfSynchronizationBarrier := by
  have hmain : ∀ (p : CortexLGParams) (rho R : ℝ),
      0 < rho → drho p 0 rho R = 0 →
      jacTrace p rho R =
        -2 * (rho - (p.b - 1 / p.tauD) / 4) ^ 2 + ((p.b - 1 / p.tauD) ^ 2 - 8 / p.tauR) / 8 ∧
      jacDet p rho R =
        (2 * rho ^ 2 - p.b * rho) * (1 / p.tauR + rho / p.tauD) + rho * R / p.tauD := by
    intro p rho R hrho hdr
    have hrho_ne : rho ≠ 0 := ne_of_gt hrho
    have hlin : -p.a + R = rho ^ 2 - p.b * rho := by
      unfold drho at hdr
      have hfac : rho * ((-p.a + R) + p.b * rho - rho ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact absurd h0 hrho_ne
      · linarith
    have hj11 : jac11 p rho R = p.b * rho - 2 * rho ^ 2 := by
      unfold jac11
      linarith
    constructor
    · unfold jacTrace jac22
      rw [hj11]
      ring
    · unfold jacDet jac12 jac21 jac22
      rw [hj11]
      ring
  refine ⟨hmain, ?_, ?_⟩
  · intro p rho R hrho hdr hbar
    have htr := (hmain p rho R hrho hdr).1
    have hdiv : (p.b - 1 / p.tauD) ^ 2 ≤ 8 / p.tauR := by
      rw [le_div_iff₀ p.h_tauR]
      linarith
    have hsq : 0 ≤ (rho - (p.b - 1 / p.tauD) / 4) ^ 2 := sq_nonneg _
    linarith
  · intro p rho R hrho hdr hble
    have htr := (hmain p rho R hrho hdr).1
    have htr2 : jacTrace p rho R = (p.b - 1 / p.tauD) * rho - 2 * rho ^ 2 - 1 / p.tauR := by
      rw [htr]
      ring
    have h1 : (p.b - 1 / p.tauD) * rho ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hrho)
    have h2 : 0 < 2 * rho ^ 2 := by positivity
    have h3 : 0 < 1 / p.tauR := div_pos one_pos p.h_tauR
    linarith

end BioProblems.Proofs.CortexLandauGinzburg
