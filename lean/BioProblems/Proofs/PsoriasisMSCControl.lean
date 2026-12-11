import BioProblems.Statements.PsoriasisMSCControl

/-!
# Verified Proofs for Psoriasis Mesenchymal Stem Cell Control

Machine-checked Lean 4 proofs of:
1. Exact positive invariance and inward boundary flow on `Γ` (`solution_invariant_box`).
2. Strict monotone keratinocyte plaque-cap suppression by MSC floor (`solution_msc_keratinocyte_suppression`).
3. Exact closed-form geometric recurrence and periodic ceiling for impulsive MSC dosing
   (`solution_impulsive_msc_periodic_ceiling`).
-/

namespace BioProblems.Proofs.PsoriasisMSCControl

open BioProblems.Statements.PsoriasisMSCControl

private lemma capB1_pos (p : PsoriasisParams) : 0 < capB1 p := by
  unfold capB1
  have h1 : 0 < p.alphaT / p.muT := div_pos p.h_alphaT p.h_muT
  have h2 : 0 < p.eta * p.Tmax / (4 * p.muT) :=
    div_pos (mul_pos p.h_eta p.h_Tmax) (by linarith [p.h_muT])
  linarith

private lemma capB2_pos (p : PsoriasisParams) : 0 < capB2 p := by
  unfold capB2
  exact div_pos p.h_alphaD p.h_muD

private lemma capB4_pos (p : PsoriasisParams) : 0 < capB4 p := by
  unfold capB4
  exact div_pos p.h_alphaSM p.h_muSM

private lemma logistic_upper (eta Tmax T : ℝ) (h_eta : 0 < eta) (h_Tmax : 0 < Tmax) :
    eta * T * (1 - T / Tmax) ≤ eta * Tmax / 4 := by
  have hT_ne : Tmax ≠ 0 := ne_of_gt h_Tmax
  have hsq : 0 ≤ eta / Tmax * (T - Tmax / 2) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos h_eta h_Tmax)) (sq_nonneg _)
  have hident : eta * Tmax / 4 - eta * T * (1 - T / Tmax) = eta / Tmax * (T - Tmax / 2) ^ 2 := by
    field_simp [hT_ne]
    ring
  linarith

theorem solution_invariant_box : TargetInvariantBox := by
  intro p T D K SM Smin hT0 hTB1 hD0 hDB2 hK0 _hKB3 hSmin0 hSminSM
  have hSM0 : 0 ≤ SM := le_trans hSmin0 hSminSM
  have hB1 : 0 < capB1 p := capB1_pos p
  have hB2 : 0 < capB2 p := capB2_pos p
  have hg1_SM : 0 < 1 + p.gamma1 * SM := by nlinarith [p.h_gamma1, hSM0]
  have hg2_SM : 0 < 1 + p.gamma2 * SM := by nlinarith [p.h_gamma2, hSM0]
  have hg1_min : 0 < 1 + p.gamma1 * Smin := by nlinarith [p.h_gamma1, hSmin0]
  have hg2_min : 0 < 1 + p.gamma2 * Smin := by nlinarith [p.h_gamma2, hSmin0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dT
    simp [p.h_alphaT]
  · unfold dT
    have hlog : p.eta * capB1 p * (1 - capB1 p / p.Tmax) ≤ p.eta * p.Tmax / 4 :=
      logistic_upper p.eta p.Tmax (capB1 p) p.h_eta p.h_Tmax
    have hkill1 : 0 ≤ p.beta1 * capB1 p * D / (1 + p.gamma1 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta1) (le_of_lt hB1)) hD0) (le_of_lt hg1_SM)
    have hkill2 : 0 ≤ p.xi * capB1 p * K :=
      mul_nonneg (mul_nonneg (le_of_lt p.h_xi) (le_of_lt hB1)) hK0
    have hmuB1 : p.muT * capB1 p = p.alphaT + p.eta * p.Tmax / 4 := by
      unfold capB1
      have hmu_ne : p.muT ≠ 0 := ne_of_gt p.h_muT
      field_simp [hmu_ne]
    linarith
  · unfold dD
    simp [p.h_alphaD]
  · unfold dD
    have hkill : 0 ≤ p.beta2 * T * capB2 p / (1 + p.gamma2 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta2) hT0) (le_of_lt hB2)) (le_of_lt hg2_SM)
    have hmuB2 : p.muD * capB2 p = p.alphaD := by
      unfold capB2
      exact mul_div_cancel₀ p.alphaD (ne_of_gt p.h_muD)
    linarith
  · unfold dK
    have ht1 : 0 ≤ p.beta1 * T * D / (1 + p.gamma1 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta1) hT0) hD0) (le_of_lt hg1_SM)
    have ht2 : 0 ≤ p.beta2 * T * D / (1 + p.gamma2 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta2) hT0) hD0) (le_of_lt hg2_SM)
    linarith [p.h_alphaK]
  · unfold dK
    have hTD : T * D ≤ capB1 p * capB2 p := mul_le_mul hTB1 hDB2 hD0 (le_of_lt hB1)
    have hden1 : 1 + p.gamma1 * Smin ≤ 1 + p.gamma1 * SM := by nlinarith [p.h_gamma1, hSminSM]
    have hden2 : 1 + p.gamma2 * Smin ≤ 1 + p.gamma2 * SM := by nlinarith [p.h_gamma2, hSminSM]
    have ht1 : p.beta1 * T * D / (1 + p.gamma1 * SM) ≤
        p.beta1 * capB1 p * capB2 p / (1 + p.gamma1 * Smin) := by
      calc p.beta1 * T * D / (1 + p.gamma1 * SM)
          ≤ p.beta1 * T * D / (1 + p.gamma1 * Smin) := by
            exact div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (le_of_lt p.h_beta1) hT0) hD0) hg1_min hden1
        _ ≤ p.beta1 * capB1 p * capB2 p / (1 + p.gamma1 * Smin) := by
            have : p.beta1 * T * D ≤ p.beta1 * capB1 p * capB2 p := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hTD (le_of_lt p.h_beta1)
            exact div_le_div_of_nonneg_right this (le_of_lt hg1_min)
    have ht2 : p.beta2 * T * D / (1 + p.gamma2 * SM) ≤
        p.beta2 * capB1 p * capB2 p / (1 + p.gamma2 * Smin) := by
      calc p.beta2 * T * D / (1 + p.gamma2 * SM)
          ≤ p.beta2 * T * D / (1 + p.gamma2 * Smin) := by
            exact div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (le_of_lt p.h_beta2) hT0) hD0) hg2_min hden2
        _ ≤ p.beta2 * capB1 p * capB2 p / (1 + p.gamma2 * Smin) := by
            have : p.beta2 * T * D ≤ p.beta2 * capB1 p * capB2 p := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hTD (le_of_lt p.h_beta2)
            exact div_le_div_of_nonneg_right this (le_of_lt hg2_min)
    have hmuB3 : p.muK * capB3 p Smin =
        p.alphaK + p.beta1 * capB1 p * capB2 p / (1 + p.gamma1 * Smin) +
          p.beta2 * capB1 p * capB2 p / (1 + p.gamma2 * Smin) := by
      unfold capB3
      have hmu_ne : p.muK ≠ 0 := ne_of_gt p.h_muK
      have hg1_ne : 1 + p.gamma1 * Smin ≠ 0 := ne_of_gt hg1_min
      have hg2_ne : 1 + p.gamma2 * Smin ≠ 0 := ne_of_gt hg2_min
      field_simp [hmu_ne, hg1_ne, hg2_ne]
    linarith
  · unfold dSM
    simp [p.h_alphaSM]
  · unfold dSM capB4
    rw [mul_div_cancel₀ p.alphaSM (ne_of_gt p.h_muSM), sub_self]

theorem solution_msc_keratinocyte_suppression : TargetMSCKeratinocyteSuppression := by
  intro p S1 S2 hS1 hlt
  unfold capB3
  have hB12 : 0 < capB1 p * capB2 p := mul_pos (capB1_pos p) (capB2_pos p)
  have hnum1 : 0 < p.beta1 * capB1 p * capB2 p := by
    simpa [mul_assoc] using mul_pos p.h_beta1 hB12
  have hnum2 : 0 < p.beta2 * capB1 p * capB2 p := by
    simpa [mul_assoc] using mul_pos p.h_beta2 hB12
  have hden1_pos : 0 < p.muK * (1 + p.gamma1 * S1) :=
    mul_pos p.h_muK (by nlinarith [p.h_gamma1, hS1])
  have hden2_pos : 0 < p.muK * (1 + p.gamma2 * S1) :=
    mul_pos p.h_muK (by nlinarith [p.h_gamma2, hS1])
  have hden1_lt : p.muK * (1 + p.gamma1 * S1) < p.muK * (1 + p.gamma1 * S2) :=
    mul_lt_mul_of_pos_left (by nlinarith [p.h_gamma1, hlt]) p.h_muK
  have hden2_lt : p.muK * (1 + p.gamma2 * S1) < p.muK * (1 + p.gamma2 * S2) :=
    mul_lt_mul_of_pos_left (by nlinarith [p.h_gamma2, hlt]) p.h_muK
  have ht1 : p.beta1 * capB1 p * capB2 p / (p.muK * (1 + p.gamma1 * S2)) <
      p.beta1 * capB1 p * capB2 p / (p.muK * (1 + p.gamma1 * S1)) :=
    div_lt_div_of_pos_left hnum1 hden1_pos hden1_lt
  have ht2 : p.beta2 * capB1 p * capB2 p / (p.muK * (1 + p.gamma2 * S2)) <
      p.beta2 * capB1 p * capB2 p / (p.muK * (1 + p.gamma2 * S1)) :=
    div_lt_div_of_pos_left hnum2 hden2_pos hden2_lt
  linarith

theorem solution_impulsive_msc_periodic_ceiling : TargetImpulsiveMSCPeriodicCeiling := by
  intro p delta tau hdelta htau
  set r : ℝ := Real.exp (-p.muSM * tau)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [p.h_muSM, htau]
  have h1mr : 0 < 1 - r := by linarith
  have h1mr_ne : 1 - r ≠ 0 := ne_of_gt h1mr
  have hclosed : ∀ n : ℕ,
      impulsiveMSC p delta tau n =
        capB4 p * (1 - r ^ n) + delta * (1 - r ^ (n + 1)) / (1 - r) := by
    intro n
    induction n with
    | zero =>
      simp only [impulsiveMSC, pow_zero, sub_self, mul_zero, zero_add, pow_one]
      field_simp [h1mr_ne]
    | succ n ih =>
      simp only [impulsiveMSC]
      change capB4 p + (impulsiveMSC p delta tau n - capB4 p) * r + delta =
        capB4 p * (1 - r ^ (n + 1)) + delta * (1 - r ^ (n + 1 + 1)) / (1 - r)
      rw [ih]
      field_simp [h1mr_ne]
      ring
  refine ⟨hclosed, ?_, ?_⟩
  · intro n
    rw [hclosed n]
    unfold impulsiveCeiling
    change capB4 p * (1 - r ^ n) + delta * (1 - r ^ (n + 1)) / (1 - r) <
      capB4 p + delta / (1 - r)
    have hB4 : 0 < capB4 p := capB4_pos p
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hrn1_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
    have hterm1 : capB4 p * (1 - r ^ n) < capB4 p := by nlinarith
    have hterm2 : delta * (1 - r ^ (n + 1)) / (1 - r) < delta / (1 - r) :=
      div_lt_div_of_pos_right (by nlinarith) h1mr
    linarith
  · unfold impulsiveCeiling
    have hpos : 0 < delta / (1 - r) := div_pos hdelta h1mr
    change capB4 p < capB4 p + delta / (1 - r)
    linarith

end BioProblems.Proofs.PsoriasisMSCControl
