import BioProblems.Statements.ScaffoldGPTDrugOptimizationRL

/-!
# Formal Proofs for ScaffoldGPT Drug Optimization & Advantage-Preference RL

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim published `Eq. (11)` (`\label{eq:adv:preference}`) argument-order sign-flip erratum
(`R^{AP}(S, Y)` vs `Eq. 10`'s `R^{AP}(Y, S) = R_c(Y) - R_c(S)`) for `arXiv:2502.06891`
(`algorithm.tex`).
-/

namespace BioProblems.ScaffoldGPTDrugOptimizationRL

noncomputable section

open Finset

/-! ### Suite 1: Autoregressive NLL Nonnegativity & Chain-Rule Factorization (`Eq. 1`) -/

theorem solution_autoregressive_nll_nonnegativity_and_chain_rule :
    (∀ {T : ℕ} (p : Fin T → ℝ), (∀ t, 0 < p t ∧ p t ≤ 1) → 0 ≤ arNLL p) ∧
    (∀ {T : ℕ} (p : Fin T → ℝ), (∀ t, p t = 1) → arNLL p = 0) ∧
    (∀ {T : ℕ} (p : Fin T → ℝ), (∀ t, 0 < p t) →
      -Real.log (∏ t : Fin T, p t) = arNLL p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T p hp
    unfold arNLL
    have hle : ∑ t : Fin T, Real.log (p t) ≤ 0 :=
      Finset.sum_nonpos fun t _ => Real.log_nonpos (le_of_lt (hp t).1) (hp t).2
    linarith
  · intro T p hp
    unfold arNLL
    simp [hp]
  · intro T p hp
    unfold arNLL
    rw [Real.log_prod fun t _ => ne_of_gt (hp t)]

/-! ### Suite 2: Normalized Multi-Critic Reward Enclosure (`Eq. 5`) -/

theorem solution_normalized_multi_critic_reward_bounds :
    (∀ {K : ℕ} (lam rTan : ℝ) (r : Fin K → ℝ),
      0 ≤ lam → 0 ≤ rTan → rTan ≤ 1 → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      0 ≤ multiCriticReward lam rTan r ∧
      multiCriticReward lam rTan r ≤ ((K : ℝ) + 1) * lam) ∧
    (∀ {K : ℕ} (rTan : ℝ) (r : Fin K → ℝ),
      0 ≤ rTan → rTan ≤ 1 → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      0 ≤ multiCriticReward (1 / ((K : ℝ) + 1)) rTan r ∧
      multiCriticReward (1 / ((K : ℝ) + 1)) rTan r ≤ 1) := by
  have hmain : ∀ {K : ℕ} (lam rTan : ℝ) (r : Fin K → ℝ),
      0 ≤ lam → 0 ≤ rTan → rTan ≤ 1 → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      0 ≤ multiCriticReward lam rTan r ∧
      multiCriticReward lam rTan r ≤ ((K : ℝ) + 1) * lam := by
    intro K lam rTan r hlam ht0 ht1 hr
    unfold multiCriticReward
    constructor
    · have h1 : 0 ≤ lam * rTan := mul_nonneg hlam ht0
      have h2 : 0 ≤ ∑ i : Fin K, lam * r i := Finset.sum_nonneg fun i _ => mul_nonneg hlam (hr i).1
      linarith
    · have h1 : lam * rTan ≤ lam := by nlinarith
      have h2 : ∑ i : Fin K, lam * r i ≤ (K : ℝ) * lam := by
        calc ∑ i : Fin K, lam * r i ≤ ∑ _i : Fin K, lam :=
              Finset.sum_le_sum fun i _ => by nlinarith [(hr i).2]
          _ = (K : ℝ) * lam := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  refine ⟨hmain, ?_⟩
  intro K rTan r ht0 ht1 hr
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hb := hmain (1 / ((K : ℝ) + 1)) rTan r (by positivity) ht0 ht1 hr
  have heq : ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) = 1 := by field_simp [ne_of_gt hK]
  rw [heq] at hb
  exact hb

/-! ### Suite 3: Best-of-N (`BoN`) Selection Dominance over Mean Reward (`Eq. 6`) -/

theorem solution_best_of_n_dominance_over_mean :
    (∀ {N : ℕ} (R : Fin N → ℝ) (m : ℝ), 0 < N → (∀ j : Fin N, R j ≤ m) →
      (1 / (N : ℝ)) * ∑ j : Fin N, R j ≤ m) ∧
    (∀ {N : ℕ} (R : Fin N → ℝ) (jStar jLow : Fin N),
      (∀ j : Fin N, R j ≤ R jStar) → R jLow < R jStar →
      (1 / (N : ℝ)) * ∑ j : Fin N, R j < R jStar) := by
  refine ⟨?_, ?_⟩
  · intro N R m hN hle
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum : ∑ j : Fin N, R j ≤ (N : ℝ) * m := by
      calc ∑ j : Fin N, R j ≤ ∑ _j : Fin N, m := Finset.sum_le_sum fun j _ => hle j
        _ = (N : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have h2 : 1 / (N : ℝ) * ((N : ℝ) * m) = m := by field_simp [ne_of_gt hNpos]
    linarith
  · intro N R jStar jLow hle hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos jStar)
    have hsum : ∑ j : Fin N, R j < (N : ℝ) * R jStar := by
      calc ∑ j : Fin N, R j < ∑ _j : Fin N, R jStar :=
            Finset.sum_lt_sum (fun j _ => hle j) ⟨jLow, Finset.mem_univ _, hlt⟩
        _ = (N : ℝ) * R jStar := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_lt_mul_of_pos_left hsum (one_div_pos.mpr hNpos)
    have h2 : 1 / (N : ℝ) * ((N : ℝ) * R jStar) = R jStar := by field_simp [ne_of_gt hNpos]
    linarith

/-! ### Suite 4: Advantage Preference Antisymmetry & REINFORCE Baseline Unbiasedness (`Eqs. 10-11`) -/

theorem solution_advantage_preference_antisymmetry_and_baseline_unbiasedness :
    (∀ rS : ℝ, advantagePref rS rS = 0) ∧
    (∀ rY rS : ℝ, advantagePref rS rY = -advantagePref rY rS) ∧
    (∀ rX rY rZ : ℝ, advantagePref rZ rX = advantagePref rZ rY + advantagePref rY rX) ∧
    -- Baseline subtraction `R_c(S)` leaves REINFORCE policy gradient identically unbiased whenever `sum gradPi = 0`!
    (∀ {M : ℕ} (gradPi rY : Fin M → ℝ) (rS : ℝ),
      (∑ m : Fin M, gradPi m = 0) →
      policyGradSum gradPi (fun m => advantagePref (rY m) rS) = policyGradSum gradPi rY) := by
  refine ⟨fun rS => by unfold advantagePref; ring,
    fun rY rS => by unfold advantagePref; ring,
    fun rX rY rZ => by unfold advantagePref; ring, ?_⟩
  intro M gradPi rY rS hzero
  unfold policyGradSum advantagePref
  have hsp : ∀ m : Fin M, gradPi m * (rY m - rS) = gradPi m * rY m - gradPi m * rS := fun m => by ring
  simp_rw [hsp]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]

/-! ### Suite 5: Verbatim Published `Eq. (11)` Argument-Order Sign-Flip Erratum (`algorithm.tex`) -/

theorem solution_verbatim_erratum_eq11_argument_order_sign_flip :
    -- Passing reversed arguments `(S, Y)` in Eq. (11) into Eq. (10)'s `R^{AP}(Y, S) = R_c(Y) - R_c(S)`
    -- identically NEGATES the entire policy gradient (`gradPrinted = -gradCorrected`)!
    (∀ {M : ℕ} (gradPi rY : Fin M → ℝ) (rS : ℝ),
      policyGradSum gradPi (fun m => advantagePref rS (rY m)) =
        -policyGradSum gradPi (fun m => advantagePref (rY m) rS)) ∧
    -- For any improved molecule `R_c(Y) > R_c(S)`, corrected Eq. (10) reward is strictly positive,
    -- whereas printed Eq. (11) argument order gives a strictly NEGATIVE penalty!
    (∀ rY rS : ℝ, rS < rY →
      0 < advantagePref rY rS ∧ advantagePref rS rY < 0) ∧
    (advantagePref (4 / 5) (2 / 5) = 2 / 5 ∧ advantagePref (2 / 5) (4 / 5) = -(2 / 5)) := by
  refine ⟨?_, ?_, nonvacuous.2⟩
  · intro M gradPi rY rS
    unfold policyGradSum advantagePref
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  · intro rY rS hlt
    unfold advantagePref
    exact ⟨by linarith, by linarith⟩

end

end BioProblems.ScaffoldGPTDrugOptimizationRL
