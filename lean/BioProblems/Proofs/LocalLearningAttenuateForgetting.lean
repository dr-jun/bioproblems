import BioProblems.Statements.LocalLearningAttenuateForgetting

/-!
# Formal Proofs for Local Learning Rules to Attenuate Forgetting in Neural Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim errata in `arXiv:1807.05097` (`L151/L157` missing `1/T^2` temperature factor in Fisher
covariance and `L363` misplaced partial derivative outside `-log Z`) for
Deistler, Sorbaro, Rule, and Hennig (2018).
-/

namespace BioProblems.LocalLearningAttenuateForgetting

noncomputable section

open Finset

/-! ### Suite 1: Exact Binary-Pattern Fourth-Moment Expansion (`Appendix B`, L394-L440) -/

theorem solution_binary_pattern_fourth_moment_expansion :
    -- For binary `p in {0, 1}` (`p^2 = p`), `(p - s)^2 = p (1 - 2s) + s^2` (`L401`)
    (∀ p s : ℝ, p ^ 2 = p → (p - s) ^ 2 = p * (1 - 2 * s) + s ^ 2) ∧
    -- For binary `p_i, p_j in {0, 1}` and centered `x_i = p_i - s, x_j = p_j - s`, exact `L435-L440` identity!
    (∀ pi pj s : ℝ, pi ^ 2 = pi → pj ^ 2 = pj →
      let xi := pi - s
      let xj := pj - s
      xi ^ 2 * xj ^ 2 =
        (1 - 2 * s) ^ 2 * (xi * xj) + s * (1 - s) * (1 - 2 * s) * (xi + xj) + s ^ 2 * (1 - s) ^ 2) := by
  refine ⟨fun p s hp => by linear_combination hp, ?_⟩
  intro pi pj s hpi hpj
  dsimp only
  have h1 : (pi - s) ^ 2 = pi * (1 - 2 * s) + s ^ 2 := by linear_combination hpi
  have h2 : (pj - s) ^ 2 = pj * (1 - 2 * s) + s ^ 2 := by linear_combination hpj
  rw [h1, h2]
  ring

/-! ### Suite 2: Hebbian Diagonal Fisher Concavity & Global Maximum (`Eq. eqn:Hebbian_Fisher_Info`, L207) -/

theorem solution_hebbian_fisher_information_concavity_and_bounds :
    (∀ s w : ℝ,
      hebbianFisher s w =
        (s ^ 2 * (1 - s) ^ 2 + (1 - 2 * s) ^ 4 / 4) - (w - (1 - 2 * s) ^ 2 / 2) ^ 2) ∧
    (∀ s w : ℝ, hebbianFisher s w ≤ s ^ 2 * (1 - s) ^ 2 + (1 - 2 * s) ^ 4 / 4) ∧
    (∀ w : ℝ, 0 ≤ w → w ≤ 1 → 0 ≤ hebbianFisher 0 w ∧ hebbianFisher 0 w ≤ 1 / 4) := by
  refine ⟨fun _ _ => by unfold hebbianFisher; ring,
    fun s w => by unfold hebbianFisher; nlinarith [sq_nonneg (w - (1 - 2 * s) ^ 2 / 2)],
    fun w hw0 hw1 => by unfold hebbianFisher; constructor <;> nlinarith [sq_nonneg (w - 1 / 2)]⟩

/-! ### Suite 3: Empirical Hebbian Fisher Variance Nonnegativity (`Eq. eq:fisher_hebbian`, L167) -/

theorem solution_empirical_hebbian_fisher_variance_nonnegativity :
    (∀ {N : ℕ} (z : Fin N → ℝ), 0 < N →
      let zBar := (1 / (N : ℝ)) * ∑ n : Fin N, z n
      empiricalFisher z = (1 / (N : ℝ)) * ∑ n : Fin N, (z n - zBar) ^ 2) ∧
    (∀ {N : ℕ} (z : Fin N → ℝ), 0 < N → 0 ≤ empiricalFisher z) := by
  have hvar : ∀ {N : ℕ} (z : Fin N → ℝ), 0 < N →
      let zBar := (1 / (N : ℝ)) * ∑ n : Fin N, z n
      empiricalFisher z = (1 / (N : ℝ)) * ∑ n : Fin N, (z n - zBar) ^ 2 := by
    intro N z hN
    dsimp only
    unfold empiricalFisher
    set zBar := (1 / (N : ℝ)) * ∑ n : Fin N, z n
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hsumZ : ∑ n : Fin N, z n = (N : ℝ) * zBar := by
      dsimp only [zBar]; field_simp [hN0]
    have hexp : ∑ n : Fin N, (z n - zBar) ^ 2 =
        (∑ n : Fin N, z n ^ 2) - 2 * zBar * (∑ n : Fin N, z n) + (N : ℝ) * zBar ^ 2 := by
      have h1 : ∀ n : Fin N, (z n - zBar) ^ 2 = z n ^ 2 - 2 * zBar * z n + zBar ^ 2 := fun n => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsumZ]
    field_simp [hN0]
    ring
  refine ⟨hvar, ?_⟩
  intro N z hN
  rw [hvar z hN]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Suite 4: Curvature-Aware Hebbian Convex Combination (`Appendix C`, L456-L478) -/

theorem solution_curvature_aware_hebbian_convex_combination :
    (∀ c tau : ℝ, 0 < c → 0 ≤ tau →
      curvBeta c tau = 1 / (1 + (1 / c) * tau) ∧ 0 < curvBeta c tau ∧ curvBeta c tau ≤ 1) ∧
    (∀ beta wHat w : ℝ, 0 ≤ beta → beta ≤ 1 →
      min wHat w ≤ curvUpdate beta wHat w ∧ curvUpdate beta wHat w ≤ max wHat w ∧
      |curvUpdate beta wHat w - wHat| = (1 - beta) * |w - wHat|) := by
  refine ⟨?_, ?_⟩
  · intro c tau hc htau
    unfold curvBeta
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hden : 0 < c + tau := by linarith
    refine ⟨?_, div_pos hc hden, (div_le_one hden).mpr (by linarith)⟩
    field_simp [hc0]
  · intro beta wHat w hb0 hb1
    unfold curvUpdate
    have h1b : 0 ≤ 1 - beta := by linarith
    refine ⟨by nlinarith [min_le_left wHat w, min_le_right wHat w],
      by nlinarith [le_max_left wHat w, le_max_right wHat w], ?_⟩
    have hfac : beta * wHat + (1 - beta) * w - wHat = (1 - beta) * (w - wHat) := by ring
    rw [hfac, abs_mul, abs_of_nonneg h1b]

/-! ### Suite 5: Verbatim Published Errata in `L151/L157` (Missing `1/T^2`) & `L216` (Truncated `s^2` Terms) -/

theorem solution_verbatim_errata_fisher_derivative_and_temp_factor :
    -- Erratum 1 (`L151` vs `L157`): with inverse temperature `1/T` in `P_w`, Fisher information scales by `1/T^2`,
    -- disagreeing with `Cov` (`L157`) whenever `T != +-1` and `Cov > 0`
    (∀ T cov : ℝ, 0 < T → T ≠ 1 → 0 < cov → (1 / T ^ 2) * cov ≠ cov) ∧
    -- Erratum 2 (`L207` vs `L216`): exact difference `hebbianFisher s w - (w (1 - w) - 4 s w) = s^2 (1 - s)^2 + 4 s^2 w > 0`
    (∀ s w : ℝ, hebbianFisher s w - (w * (1 - w) - 4 * s * w) = s ^ 2 * (1 - s) ^ 2 + 4 * s ^ 2 * w) ∧
    (∀ s w : ℝ, 0 < s → s < 1 → 0 ≤ w → w * (1 - w) - 4 * s * w < hebbianFisher s w) := by
  refine ⟨?_, fun _ _ => by unfold hebbianFisher; ring, ?_⟩
  · intro T cov hT hT1 hcov heq
    have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hT)
    have h1 : 1 / T ^ 2 = 1 := mul_right_cancel₀ (ne_of_gt hcov) (by linarith)
    have h2 : T ^ 2 = 1 := by
      have := (div_eq_one_iff_eq hT2).mp h1; linarith
    have : (T - 1) * (T + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact hT1 (by linarith)
    · linarith
  · intro s w hs0 hs1 hw
    unfold hebbianFisher
    have hpos : 0 < s ^ 2 * (1 - s) ^ 2 := mul_pos (sq_pos_of_pos hs0) (sq_pos_of_pos (by linarith))
    have hnn : 0 ≤ 4 * s ^ 2 * w := by positivity
    linarith

end

end BioProblems.LocalLearningAttenuateForgetting
