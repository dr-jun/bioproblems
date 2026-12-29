import BioProblems.Statements.SmallWorldKuramotoOscillators

/-!
# Formal Proofs for Small-World Networks of Kuramoto Oscillators

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim errata in `sm3Revise-1Bib.tex` (`L573` repeated index `j_2` and `L1034` `p_{k+1}` vs `p_k`
marginal probability) for Medvedev (2013, `arXiv:1307.0798`, *Physica D*).
-/

namespace BioProblems.SmallWorldKuramotoOscillators

noncomputable section

open Finset

/-! ### Suite 1: Small-World Graphon Interpolation Bounds & Symmetry (`Eqs. GM, specialize-Kp`) -/

theorem solution_small_world_graphon_bounds_and_symmetry :
    (∀ p W : ℝ, swGraphon p W = p + (1 - 2 * p) * W) ∧
    (∀ p W : ℝ, swGraphon p (1 - W) = 1 - swGraphon p W) ∧
    (∀ p W : ℝ, 0 ≤ p → p ≤ 1 / 2 → 0 ≤ W → W ≤ 1 →
      0 ≤ swGraphon p W ∧ swGraphon p W ≤ 1) := by
  refine ⟨fun _ _ => by unfold swGraphon; ring,
    fun _ _ => by unfold swGraphon; ring, ?_⟩
  intro p W hp0 hp1 hW0 hW1
  unfold swGraphon
  constructor <;> nlinarith

/-! ### Suite 2: Twisted-State Stability Eigenvalue Decomposition & Shortcut Threshold (`Eqs. other-q, lambda-p, qq`) -/

theorem solution_twisted_state_stability_eigenvalue_decomposition :
    -- Synchronous (`q = 0`) mode is strictly stabilized by any small-world shortcut density `p in (0, 1/2]`
    (∀ p lam0 : ℝ, 0 < p → p ≤ 1 / 2 → lam0 ≤ 0 → lambdaSync p lam0 < 0) ∧
    -- Exact critical shortcut stability threshold for `q`-twisted states (`Eq. qq`, L823)
    (∀ p lam0 : ℝ, lam0 < 0 →
      (lambdaTwistedRes p lam0 < 0 ↔ p < -lam0 / (1 - 2 * lam0))) := by
  refine ⟨?_, ?_⟩
  · intro p lam0 hp0 hp1 hlam
    unfold lambdaSync
    nlinarith
  · intro p lam0 hlam
    unfold lambdaTwistedRes
    have hden : 0 < 1 - 2 * lam0 := by linarith
    rw [lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith

/-! ### Suite 3: Fourth-Moment Combinatorial Upper Bound & Markov Tail (`Eqs. S4, Markov`) -/

theorem solution_fourth_moment_and_markov_concentration_bound :
    (∀ n : ℝ, 0 < n → fourthMomentBound n < 3 * n ^ 2) ∧
    (∀ n eps m4 : ℝ, 0 < n → 0 < eps → m4 ≤ 3 * n ^ 2 →
      m4 / (n * eps) ^ 4 ≤ 3 * eps ^ (-4 : ℤ) * n ^ (-2 : ℤ)) := by
  refine ⟨fun n hn => by unfold fourthMomentBound; linarith, ?_⟩
  intro n eps m4 hn heps hm4
  have hden : 0 < (n * eps) ^ 4 := by positivity
  have h1 : m4 / (n * eps) ^ 4 ≤ 3 * n ^ 2 / (n * eps) ^ 4 := div_le_div_of_nonneg_right hm4 (le_of_lt hden)
  have h2 : 3 * n ^ 2 / (n * eps) ^ 4 = 3 * eps ^ (-4 : ℤ) * n ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn
    have he0 : eps ≠ 0 := ne_of_gt heps
    field_simp [hne, he0]
  linarith

/-! ### Suite 4: Consistent-Family Continuation Transition Probabilities (`Eqs. dp1-dp4`) -/

theorem solution_consistent_continuation_transition_probabilities :
    ∀ p h : ℝ, 0 ≤ p → p < 1 → 0 < h → p + h ≤ 1 →
      0 < flipProb p h ∧ flipProb p h ≤ 1 ∧
      flipProb p h * (1 - p) = h ∧
      (1 - flipProb p h) * (1 - p) = 1 - (p + h) ∧
      p + flipProb p h * (1 - p) = p + h := by
  intro p h hp0 hp1 hh hph
  unfold flipProb
  have h1p : 0 < 1 - p := by linarith
  have h1p0 : 1 - p ≠ 0 := ne_of_gt h1p
  have hcancel : h / (1 - p) * (1 - p) = h := div_mul_cancel₀ h h1p0
  refine ⟨div_pos hh h1p, (div_le_one h1p).mpr (by linarith), hcancel, ?_, by linarith⟩
  calc (1 - h / (1 - p)) * (1 - p) = 1 - p - h / (1 - p) * (1 - p) := by ring
    _ = 1 - (p + h) := by rw [hcancel]; ring

/-! ### Suite 5: Verbatim Errata in `L573` (Repeated `j_2`) & `L1034` (`p_{k+1}` vs `p_k` Marginal) -/

theorem solution_verbatim_errata_fourth_moment_and_marginal_indices :
    -- Erratum 1 (`L573`): summing `eta_{j1} * eta_{j2}^3` over `(j1, j2, j3, j4) in Fin n` equals
    -- `n^2 * (sum eta) * (sum eta^3)`, which disagrees with `(sum eta)^4` (witness on `Fin 2`: `4 != 1`)
    (∀ {n : ℕ} (eta : Fin n → ℝ),
      (∑ j1 : Fin n, ∑ j2 : Fin n, ∑ _j3 : Fin n, ∑ _j4 : Fin n, eta j1 * eta j2 ^ 3) =
        (n : ℝ) ^ 2 * (∑ j : Fin n, eta j) * ∑ j : Fin n, eta j ^ 3) ∧
    (let eta : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0
     (∑ j : Fin 2, eta j) ^ 4 = 1 ∧
     (2 : ℝ) ^ 2 * (∑ j : Fin 2, eta j) * (∑ j : Fin 2, eta j ^ 3) = 4) ∧
    -- Erratum 2 (`L1034`): replacing `P(a(p_k)=0) = 1 - p_k` by `P(a(p_{k+1})=0) = 1 - p_k - h`
    -- yields `q_k (1 - p_k - h) = h - h^2 / (1 - p_k) < h` strictly for `h > 0`
    (∀ p h : ℝ, p < 1 → 0 < h →
      flipProb p h * (1 - (p + h)) = h - h ^ 2 / (1 - p) ∧
      flipProb p h * (1 - (p + h)) < h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n eta
    have hinner : ∀ j1 j2 : Fin n,
        ∑ _j3 : Fin n, ∑ _j4 : Fin n, eta j1 * eta j2 ^ 3 = (n : ℝ) ^ 2 * (eta j1 * eta j2 ^ 3) := by
      intro j1 j2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  · dsimp only
    rw [Fin.sum_univ_two]
    norm_num
  · intro p h hp1 hh
    unfold flipProb
    have h1p : 0 < 1 - p := by linarith
    have h1p0 : 1 - p ≠ 0 := ne_of_gt h1p
    have heq : h / (1 - p) * (1 - (p + h)) = h - h ^ 2 / (1 - p) := by
      have hsp : 1 - (p + h) = (1 - p) - h := by ring
      rw [hsp, mul_sub, div_mul_cancel₀ h h1p0]
      ring
    have hpos : 0 < h ^ 2 / (1 - p) := div_pos (sq_pos_of_pos hh) h1p
    exact ⟨heq, by linarith⟩

end

end BioProblems.SmallWorldKuramotoOscillators
