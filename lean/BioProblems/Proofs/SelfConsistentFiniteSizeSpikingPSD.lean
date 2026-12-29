import BioProblems.Statements.SelfConsistentFiniteSizeSpikingPSD

/-!
# Formal Proofs for Self-Consistent Stochastic Dynamics of Finite-Size Spiking Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
the verbatim published erratum in *Phys. Rev. Lett.* 130:097402 (`Eq. eq:PSDofNuFromSE`, L176
omitting the square `^2` on the transfer modulus) for Vinci, Benzi, and Mattia (2021, `arXiv:2112.14867`).
-/

namespace BioProblems.SelfConsistentFiniteSizeSpikingPSD

noncomputable section

/-! ### Suite 1: Diffusion-Approximation Input Moments & Variance Floor (`Eq. eq:MuSigma`) -/

theorem solution_input_moment_linearity_and_variance_floor :
    (∀ K J nu muExt sigExtSq : ℝ,
      inputVar K J nu sigExtSq - sigExtSq = J * (inputMean K J nu muExt - muExt)) ∧
    (∀ K J nu sigExtSq : ℝ, 0 ≤ K → 0 ≤ nu →
      sigExtSq ≤ inputVar K J nu sigExtSq) := by
  refine ⟨fun _ _ _ _ _ => by unfold inputVar inputMean; ring, ?_⟩
  intro K J nu sigExtSq hK hnu
  unfold inputVar
  have : 0 ≤ K * J ^ 2 * nu := by positivity
  linarith

/-! ### Suite 2: Renewal-Theory PSD Cayley-Transform Strict Positivity (`Eq. eq:PSDofNuFromRT`) -/

theorem solution_renewal_psd_cayley_positivity :
    (∀ a b : ℝ, a ^ 2 + b ^ 2 < 1 → 0 < renewalFactor a b) ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a ≠ 1 → renewalFactor a b = 0) := by
  refine ⟨?_, ?_⟩
  · intro a b hlt
    unfold renewalFactor
    have hden : 0 < (1 - a) ^ 2 + b ^ 2 := by nlinarith
    exact div_pos (by linarith) hden
  · intro a b heq _
    unfold renewalFactor
    have hnum : 1 - a ^ 2 - b ^ 2 = 0 := by linarith
    rw [hnum, zero_div]

/-! ### Suite 3: Exact Complex Self-Consistency Identity `|T(w)|^2 * etaNoiseFactor = renewalFactor` (`Eqs. eq:PSDofNuFromRT, eq:HofS, eq:PSDofEta`) -/

theorem solution_exact_self_consistent_noise_psd_identity :
    ∀ a b w nu0 : ℝ, w ≠ 0 → (1 - a) ^ 2 + b ^ 2 ≠ 0 →
      (nu0 * (a - 1)) ^ 2 + (w + nu0 * b) ^ 2 ≠ 0 →
      transferModSq a b w nu0 * etaNoiseFactor a b w nu0 = renewalFactor a b := by
  intro a b w nu0 hw hD1 hD2
  unfold transferModSq etaNoiseFactor renewalFactor
  set D1 := (1 - a) ^ 2 + b ^ 2
  set D2 := (nu0 * (a - 1)) ^ 2 + (w + nu0 * b) ^ 2
  have hT : ((1 - a) / D1) ^ 2 + (b / D1 + nu0 / w) ^ 2 = D2 / (w ^ 2 * D1) := by
    have hnum : (1 - a) ^ 2 * w ^ 2 + (b * w + nu0 * D1) ^ 2 = D1 * D2 := by
      dsimp only [D1, D2]; ring
    field_simp [hw, hD1]
    linarith
  have hE : 1 - ((nu0 * (a - 1) - w * b) ^ 2 + (w * a + nu0 * b) ^ 2) / D2 =
      w ^ 2 * (1 - a ^ 2 - b ^ 2) / D2 := by
    have hnum : D2 - ((nu0 * (a - 1) - w * b) ^ 2 + (w * a + nu0 * b) ^ 2) =
        w ^ 2 * (1 - a ^ 2 - b ^ 2) := by
      dsimp only [D2]; ring
    rw [one_sub_div hD2, hnum]
  rw [hT, hE]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  field_simp [hw2, hD1, hD2]

/-! ### Suite 4: Zero-Frequency Universal CV Bound & Poisson Optimality (`L216`) -/

theorem solution_zero_frequency_noise_cv_universal_bound :
    (∀ nu0 N cv : ℝ, 0 < nu0 → 0 < N →
      0 ≤ etaZeroFreq nu0 N cv ∧ etaZeroFreq nu0 N cv ≤ nu0 / N) ∧
    (∀ nu0 N cv : ℝ, 0 < nu0 → 0 < N → 0 ≤ cv →
      (etaZeroFreq nu0 N cv = nu0 / N ↔ cv = 1)) ∧
    -- Exact inversion duality `CV -> 1 / CV`
    (∀ nu0 N cv : ℝ, cv ≠ 0 → etaZeroFreq nu0 N (1 / cv) = etaZeroFreq nu0 N cv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nu0 N cv hnu hN
    unfold etaZeroFreq
    have hpos : 0 < nu0 / N := div_pos hnu hN
    have hden : 0 < (1 + cv ^ 2) ^ 2 := by positivity
    have hle1 : 4 * cv ^ 2 / (1 + cv ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_one hden]; nlinarith [sq_nonneg (1 - cv ^ 2)]
    exact ⟨by positivity, by nlinarith⟩
  · intro nu0 N cv hnu hN hcv
    unfold etaZeroFreq
    have hpos : 0 < nu0 / N := div_pos hnu hN
    have hden : 0 < (1 + cv ^ 2) ^ 2 := by positivity
    constructor
    · intro heq
      have hrat : 4 * cv ^ 2 / (1 + cv ^ 2) ^ 2 = 1 := by
        have hmul := congrArg (fun x => (N / nu0) * x) heq
        have hinv : (N / nu0) * (nu0 / N) = 1 := by field_simp [ne_of_gt hnu, ne_of_gt hN]
        rw [← mul_assoc, hinv, one_mul] at hmul
        exact hmul
      have hsq0 : (1 - cv ^ 2) ^ 2 = 0 := by
        have h1 := (div_eq_one_iff_eq (ne_of_gt hden)).mp hrat
        nlinarith
      have hcv2 : cv ^ 2 = 1 := by nlinarith [sq_eq_zero_iff.mp hsq0]
      nlinarith
    · intro h1; rw [h1]; ring
  · intro nu0 N cv hcv
    unfold etaZeroFreq
    have hcv2 : cv ^ 2 ≠ 0 := pow_ne_zero 2 hcv
    have h1 : 4 * (1 / cv) ^ 2 / (1 + (1 / cv) ^ 2) ^ 2 = 4 * cv ^ 2 / (1 + cv ^ 2) ^ 2 := by
      field_simp [hcv, hcv2]
      ring
    rw [h1]

/-! ### Suite 5: Verbatim Published Erratum in *PRL* 130:097402 (`Eq. eq:PSDofNuFromSE`, L176 Missing Square `^2`) -/

theorem solution_verbatim_erratum_eq7_missing_square_in_psd :
    -- True spectral-expansion PSD `|T|^2 |eta|^2` vs printed `|T| |eta|^2` (`L176`) differs by `|T| (|T| - 1) |eta|^2`
    (∀ absT etaSq : ℝ, absT ^ 2 * etaSq - absT * etaSq = absT * (absT - 1) * etaSq) ∧
    (∀ absT etaSq : ℝ, 0 < absT → absT ≠ 1 → 0 < etaSq →
      absT ^ 2 * etaSq ≠ absT * etaSq) ∧
    -- Concrete Poisson (`a = b = 0, w = 1, nu0 = 1`) witness: `|T|^2 = 2`, `|eta|^2 = 1/2`,
    -- so true `|T|^2 |eta|^2 = 1 = renewalFactor 0 0`, whereas printed `|T| |eta|^2 = sqrt(2)/2 < 1`!
    (transferModSq 0 0 1 1 = 2 ∧ etaNoiseFactor 0 0 1 1 = 1 / 2 ∧
      Real.sqrt 2 * (1 / 2) < 1) := by
  refine ⟨fun _ _ => by ring, ?_, ?_⟩
  · intro absT etaSq hT hT1 hE heq
    have h0 : absT * (absT - 1) * etaSq = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hA | hB
      · linarith
      · exact hT1 (by linarith)
    · linarith
  · refine ⟨by unfold transferModSq; norm_num, by unfold etaNoiseFactor; norm_num, ?_⟩
    have hlt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end

end BioProblems.SelfConsistentFiniteSizeSpikingPSD
