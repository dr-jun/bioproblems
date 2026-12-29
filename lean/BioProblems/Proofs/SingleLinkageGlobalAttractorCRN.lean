import BioProblems.Statements.SingleLinkageGlobalAttractorCRN

/-!
# Formal Proofs for the Single Linkage Class Global Attractor Conjecture

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 chemical reaction network
Lyapunov and dissipation suites (`Eqs. def:cb, eq:new_rates, eq:bound, eq:Lyapunov, L1081-L1100`)
for David F. Anderson (2011, `arXiv:1101.0761`).
-/

namespace BioProblems.SingleLinkageGlobalAttractorCRN

noncomputable section

open Finset

/-! ### Suite 1: Horn-Jackson Lyapunov Nonnegativity & Unique Zero (`Eq. eq:Lyapunov`, L1008) -/

theorem solution_horn_jackson_lyapunov_nonnegativity_and_unique_zero :
    (∀ x xBar : ℝ, 0 < x → 0 < xBar → 0 ≤ lyapTerm x xBar) ∧
    (∀ x xBar : ℝ, 0 < x → 0 < xBar → (lyapTerm x xBar = 0 ↔ x = xBar)) ∧
    (∀ {N : ℕ} (x xBar : Fin N → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < xBar i) →
      0 ≤ lyapV x xBar ∧ (lyapV x xBar = 0 ↔ ∀ i, x i = xBar i)) := by
  have hterm : ∀ x xBar : ℝ, 0 < x → 0 < xBar → 0 ≤ lyapTerm x xBar := by
    intro x xBar hx hxb
    unfold lyapTerm
    have hlog : Real.log (xBar / x) ≤ xBar / x - 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos hxb hx)
      exact this
    rw [Real.log_div (ne_of_gt hxb) (ne_of_gt hx)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hx)
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hR : x * (xBar / x - 1) = xBar - x := by field_simp [hx0]
    linarith
  have hzero : ∀ x xBar : ℝ, 0 < x → 0 < xBar → (lyapTerm x xBar = 0 ↔ x = xBar) := by
    intro x xBar hx hxb
    constructor
    · intro h0
      unfold lyapTerm at h0
      have hx0 : x ≠ 0 := ne_of_gt hx
      have hlogeq : Real.log (xBar / x) = xBar / x - 1 := by
        rw [Real.log_div (ne_of_gt hxb) hx0]
        have hmul := congrArg (fun u => u / x) h0
        field_simp [hx0] at hmul ⊢
        linarith
      by_contra hne
      have hrat : xBar / x ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hx0).mp h1).symm
      have hstrict : Real.log (xBar / x) < xBar / x - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hxb hx) hrat
      linarith
    · intro heq; subst heq; unfold lyapTerm; ring
  refine ⟨hterm, hzero, ?_⟩
  intro N x xBar hx hxb
  unfold lyapV
  refine ⟨Finset.sum_nonneg fun i _ => hterm (x i) (xBar i) (hx i) (hxb i), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm (x i) (xBar i) (hx i) (hxb i)]
  exact ⟨fun h i => (hzero (x i) (xBar i) (hx i) (hxb i)).mp (h i (Finset.mem_univ i)),
    fun h i _ => (hzero (x i) (xBar i) (hx i) (hxb i)).mpr (h i)⟩

/-! ### Suite 2: Complex-Balanced Dissipation Inequality (`Eqs. def:cb, L1038`) -/

theorem solution_complex_balanced_dissipation_inequality :
    -- Scalar dissipation summand satisfies `a * log(b / a) + a - b <= 0` for all `a, b > 0`
    (∀ a b : ℝ, 0 < a → 0 < b → dissTerm a b ≤ 0) ∧
    -- Sum of complex-balanced mass-action dissipation rates is always nonpositive
    (∀ {R : ℕ} (w a b : Fin R → ℝ),
      (∀ k, 0 ≤ w k) → (∀ k, 0 < a k) → (∀ k, 0 < b k) →
      (∑ k : Fin R, w k * (b k - a k) = 0) →
      ∑ k : Fin R, w k * a k * Real.log (b k / a k) ≤ 0) := by
  have hsc : ∀ a b : ℝ, 0 < a → 0 < b → dissTerm a b ≤ 0 := by
    intro a b ha hb
    unfold dissTerm
    have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ha)
    have hR : a * (b / a - 1) = b - a := by field_simp [ne_of_gt ha]
    linarith
  refine ⟨hsc, ?_⟩
  intro R w a b hw ha hb hbal
  have hsum : ∑ k : Fin R, w k * dissTerm (a k) (b k) ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k) (hsc (a k) (b k) (ha k) (hb k))
  have hrel : ∑ k : Fin R, w k * dissTerm (a k) (b k) =
      (∑ k : Fin R, w k * a k * Real.log (b k / a k)) - ∑ k : Fin R, w k * (b k - a k) := by
    unfold dissTerm
    have h1 : ∀ k : Fin R, w k * (a k * Real.log (b k / a k) + a k - b k) =
        w k * a k * Real.log (b k / a k) - w k * (b k - a k) := fun k => by ring
    simp_rw [h1, Finset.sum_sub_distrib]
  linarith

/-! ### Suite 3: Monomial-Ratio Logarithmic Coordinate Splitting (`Eq. eq:bound`, L960-L971) -/

theorem solution_monomial_ratio_log_decomposition :
    (∀ {N : ℕ} (x y : Fin N → ℝ), (∀ i, 0 < x i) →
      Real.log (crnMonomial x y) = ∑ i : Fin N, y i * Real.log (x i)) ∧
    -- Exact `U / U^c` indicator partition splitting (`Eq. eq:bound`, L970)
    (∀ {N : ℕ} (x y : Fin N → ℝ) (U : Finset (Fin N)), (∀ i, 0 < x i) →
      Real.log (crnMonomial x y) =
        (∑ i ∈ U, y i * Real.log (x i)) + ∑ i ∈ Uᶜ, y i * Real.log (x i)) := by
  have hlog : ∀ {N : ℕ} (x y : Fin N → ℝ), (∀ i, 0 < x i) →
      Real.log (crnMonomial x y) = ∑ i : Fin N, y i * Real.log (x i) := by
    intro N x y hx
    unfold crnMonomial
    rw [Real.log_prod (f := fun i => Real.rpow (x i) (y i))
      (fun i _ => ne_of_gt (Real.rpow_pos_of_pos (hx i) (y i)))]
    refine Finset.sum_congr rfl fun i _ => Real.log_rpow (hx i) (y i)
  refine ⟨hlog, ?_⟩
  intro N x y U hx
  rw [hlog x y hx]
  exact (Finset.sum_add_sum_compl U (fun i => y i * Real.log (x i))).symm

/-! ### Suite 4: Projected Non-Autonomous Rate Positivity & Tier-Ratio Transitivity (`Eqs. eq:new_rates, L808`) -/

theorem solution_projected_reduced_rate_positivity_and_tier_bounds :
    (∀ {K N : ℕ} (kappa : Fin K → ℝ) (x : Fin N → ℝ) (z : Fin K → Fin N → ℝ),
      0 < K → (∀ k, 0 < kappa k) → (∀ i, 0 < x i) →
      0 < ∑ k : Fin K, kappa k * crnMonomial x (z k)) ∧
    -- Tier ratio transitivity (`L808-L812`): if `1 <= m1 / m2 <= C1` and `1 <= m2 / m3 <= C2`, then `1 <= m1 / m3 <= C1 * C2`
    (∀ m1 m2 m3 C1 C2 : ℝ, 0 < m1 → 0 < m2 → 0 < m3 →
      1 ≤ m1 / m2 → m1 / m2 ≤ C1 → 1 ≤ m2 / m3 → m2 / m3 ≤ C2 →
      1 ≤ m1 / m3 ∧ m1 / m3 ≤ C1 * C2) := by
  refine ⟨?_, ?_⟩
  · intro K N kappa x z hK hkap hx
    have hpos : ∀ k : Fin K, 0 < kappa k * crnMonomial x (z k) := fun k =>
      mul_pos (hkap k) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) (z k i))
    have h0 : Fin K := ⟨0, hK⟩
    have hle : kappa h0 * crnMonomial x (z h0) ≤ ∑ k : Fin K, kappa k * crnMonomial x (z k) :=
      Finset.single_le_sum (fun k _ => le_of_lt (hpos k)) (Finset.mem_univ h0)
    linarith [hpos h0]
  · intro m1 m2 m3 C1 C2 hm1 hm2 hm3 h1 hC1 h2 hC2
    have hprod : m1 / m3 = (m1 / m2) * (m2 / m3) := by field_simp [ne_of_gt hm2, ne_of_gt hm3]
    rw [hprod]
    exact ⟨by nlinarith, mul_le_mul hC1 hC2 (by linarith) (by linarith)⟩

/-! ### Suite 5: Single-Linkage Lyapunov Log-Ratio Potential Reformulation (`Eqs. L1081-L1100`) -/

theorem solution_single_linkage_lyapunov_log_sum_reformulation :
    ∀ {N : ℕ} (x xBar y y' : Fin N → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < xBar i) →
      (∑ i : Fin N, (y' i - y i) * (Real.log (x i) - Real.log (xBar i))) =
        Real.log (crnMonomial x y' / crnMonomial x y) +
          Real.log (crnMonomial xBar y / crnMonomial xBar y') := by
  intro N x xBar y y' hx hxb
  have hmx : 0 < crnMonomial x y := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) (y i)
  have hmx' : 0 < crnMonomial x y' := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) (y' i)
  have hmxb : 0 < crnMonomial xBar y := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hxb i) (y i)
  have hmxb' : 0 < crnMonomial xBar y' := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hxb i) (y' i)
  rw [Real.log_div (ne_of_gt hmx') (ne_of_gt hmx), Real.log_div (ne_of_gt hmxb) (ne_of_gt hmxb'),
    solution_monomial_ratio_log_decomposition.1 x y' hx,
    solution_monomial_ratio_log_decomposition.1 x y hx,
    solution_monomial_ratio_log_decomposition.1 xBar y hxb,
    solution_monomial_ratio_log_decomposition.1 xBar y' hxb]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

end

end BioProblems.SingleLinkageGlobalAttractorCRN
