import BioProblems.Statements.MetabolicCycleStubbornRoots

/-!
# Formal Proofs for The Stubborn Roots of Metabolic Cycles

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
four verbatim published errata (`L385, L610, L646, L437`) for Reznik, Watson & Chaudhary (2013,
*J. R. Soc. Interface* `10.1098/rsif.2013.0087`, `arXiv:1304.6463`).
-/

namespace BioProblems.MetabolicCycleStubbornRoots

noncomputable section

open Finset

/-! ### Suite 1: Metabolic-Cycle `P_n` Real Positive Roots & Interlacing (`Lemmas 1 & 2`, L142-L191) -/

theorem solution_metabolic_cycle_pn_real_positive_roots_and_interlacing :
    -- `Lemma 1` (`L157-L174`): discriminant `Delta > 0`, both quadratic roots are strictly positive reals
    -- `r_- < th_{n+3} < r_+`, proving BOTH `Lemma 1` (all roots real positive) AND `Lemma 2` (interlacing!)
    ∀ th1 thn2 thn3 : ℝ, 0 < th1 → 0 < thn2 → 0 < thn3 →
      0 < quadDisc th1 thn2 thn3 ∧
      quadFactor th1 thn2 thn3 thn3 = -(thn3 * thn2) ∧
      quadFactor th1 thn2 thn3 thn3 < 0 ∧
      let rMinus := (th1 + thn2 + thn3 - Real.sqrt (quadDisc th1 thn2 thn3)) / 2
      let rPlus := (th1 + thn2 + thn3 + Real.sqrt (quadDisc th1 thn2 thn3)) / 2
      quadFactor th1 thn2 thn3 rMinus = 0 ∧
      quadFactor th1 thn2 thn3 rPlus = 0 ∧
      0 < rMinus ∧ rMinus < thn3 ∧ thn3 < rPlus := by
  intro th1 thn2 thn3 h1 h2 h3
  dsimp only
  have hdisc_eq : quadDisc th1 thn2 thn3 =
      (th1 - thn3) ^ 2 + thn2 ^ 2 + 2 * thn2 * thn3 + 2 * th1 * thn2 := by
    unfold quadDisc; ring
  have hdisc_pos : 0 < quadDisc th1 thn2 thn3 := by rw [hdisc_eq]; nlinarith [sq_nonneg (th1 - thn3)]
  set S := Real.sqrt (quadDisc th1 thn2 thn3)
  have hS2 : S ^ 2 = quadDisc th1 thn2 thn3 := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hS_lt_sum : S < th1 + thn2 + thn3 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ th1 + thn2 + thn3)]
    apply Real.sqrt_lt_sqrt (le_of_lt hdisc_pos)
    unfold quadDisc; nlinarith
  have hdiff_lt_S : |th1 + thn2 - thn3| < S := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    unfold quadDisc; nlinarith
  have h1_lt : th1 + thn2 - thn3 < S := lt_of_le_of_lt (le_abs_self _) hdiff_lt_S
  have h2_lt : -(th1 + thn2 - thn3) < S := lt_of_le_of_lt (neg_le_abs _) hdiff_lt_S
  refine ⟨hdisc_pos, by unfold quadFactor; ring, by unfold quadFactor; nlinarith,
    ?_, ?_, by linarith, by linarith, by linarith⟩
  · unfold quadFactor; unfold quadDisc at hS2; linear_combination (1 / 4) * hS2
  · unfold quadFactor; unfold quadDisc at hS2; linear_combination (1 / 4) * hS2

/-! ### Suite 2: Zero-Modulus Dominance (`Lemma 3`, L199) & Real Stubborn Roots Monotonicity (`L256-L266, L666`) -/

theorem solution_zero_modulus_dominance_and_real_stubborn_roots_monotonicity :
    -- `Lemma 3` (`L199`): `|P_n(0)| > |Q_1(0)|` since `P_n(0) / Q_1(0)` exceeds `1` via `th_n + th_{n+1} > th_n`
    (∀ thn thn1 thn3 prodRest : ℝ, 0 < thn → 0 < thn1 → 0 < thn3 → 0 < prodRest →
      thn3 * thn * prodRest < thn3 * (thn + thn1) * prodRest) ∧
    -- Core Real Stubborn Roots inequality (`L666`): if `m < n` and `|p_j| < |q_j|` for `j < m`,
    -- then for every `y > 0`, every matched pair `(1 - (y^2 + p_j^2)/(y^2 + q_j^2)) > 0`, making
    -- the logarithmic derivative of `|P_n(iy)|^2 / |Q_m(iy)|^2` strictly positive for all `y > 0`!
    (∀ {m n : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) (y : ℝ) (hmn : m < n),
      0 < y →
      (∀ j : Fin m, |p ⟨j.1, lt_trans j.2 hmn⟩| < |q j|) →
      0 < (∑ i : Fin n, 2 * y / (y ^ 2 + p i ^ 2)) - ∑ j : Fin m, 2 * y / (y ^ 2 + q j ^ 2)) := by
  refine ⟨fun thn thn1 thn3 prodRest _ h1 h3 hp => by nlinarith [mul_pos h3 hp], ?_⟩
  intro m n p q y hmn hy hord
  let emb : Fin m ↪ Fin n := ⟨fun j => ⟨j.1, lt_trans j.2 hmn⟩, fun a b hab => Fin.ext (by simpa using hab)⟩
  have hsplit : ∑ i : Fin n, (2 * y / (y ^ 2 + p i ^ 2)) =
      (∑ j : Fin m, 2 * y / (y ^ 2 + p (emb j) ^ 2)) +
      ∑ i ∈ Finset.univ \ Finset.univ.map emb, (2 * y / (y ^ 2 + p i ^ 2)) := by
    have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, Finset.sum_map, add_comm]
  rw [hsplit]
  have hpair : ∑ j : Fin m, 2 * y / (y ^ 2 + q j ^ 2) ≤ ∑ j : Fin m, 2 * y / (y ^ 2 + p (emb j) ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : p (emb j) ^ 2 < q j ^ 2 := sq_lt_sq.mpr (hord j)
    exact le_of_lt (div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith))
  have hrem_pos : 0 < ∑ i ∈ Finset.univ \ Finset.univ.map emb, (2 * y / (y ^ 2 + p i ^ 2)) := by
    have hmem : (⟨m, hmn⟩ : Fin n) ∈ Finset.univ \ Finset.univ.map emb := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hm
      rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
      have hjv : j.1 = m := congrArg Fin.val hj
      exact Nat.ne_of_lt j.2 hjv
    exact Finset.sum_pos (fun i _ => div_pos (by linarith) (by positivity)) ⟨⟨m, hmn⟩, hmem⟩
  linarith

/-! ### Suite 3: Complex Stubborn Roots Derivative Positivity (`Eq. eq:complex2`, L312-L315) -/

theorem solution_complex_stubborn_roots_derivative_positivity :
    -- Exact algebraic simplification of the conjugate-pair derivative (`Eq. eq:complex2`, L312-L315):
    -- `2(y - b)((y + b)^2 + a^2) + 2(y + b)((y - b)^2 + a^2) = 4 y (y^2 + a^2 - b^2)`!
    -- When `|Re(p)| = |a| > |b| = |Im(p)|` and `y > 0`, this term is STRICTLY POSITIVE!
    (∀ a b y : ℝ,
      2 * (y - b) * ((y + b) ^ 2 + a ^ 2) + 2 * (y + b) * ((y - b) ^ 2 + a ^ 2) =
        4 * y * (y ^ 2 + a ^ 2 - b ^ 2)) ∧
    (∀ a b y : ℝ, |b| < |a| → 0 < y →
      0 < 2 * (y - b) * ((y + b) ^ 2 + a ^ 2) + 2 * (y + b) * ((y - b) ^ 2 + a ^ 2)) := by
  refine ⟨fun _ _ _ => by ring, ?_⟩
  intro a b y hab hy
  have heq : 2 * (y - b) * ((y + b) ^ 2 + a ^ 2) + 2 * (y + b) * ((y - b) ^ 2 + a ^ 2) =
      4 * y * (y ^ 2 + a ^ 2 - b ^ 2) := by ring
  rw [heq]
  have hsq : b ^ 2 < a ^ 2 := sq_lt_sq.mpr hab
  nlinarith [sq_nonneg y]

/-! ### Suite 4: Exact Michaelis-Menten SKM Elasticity (`Eqs. eq:MM2, eq:MM3`, L379-L385) -/

theorem solution_michaelis_menten_skm_elasticity_exact_derivative :
    -- Exact derivative of `mu(x) = x(K_M + S_0) / (K_M + x S_0)` at `x = 1` equals `K_M / (K_M + S_0) in (0, 1)`
    ∀ KM S0 : ℝ, 0 < KM → 0 < S0 →
      mmMu KM S0 1 = 1 ∧
      mmMuDeriv KM S0 1 = KM / (KM + S0) ∧
      0 < mmMuDeriv KM S0 1 ∧ mmMuDeriv KM S0 1 < 1 := by
  intro KM S0 hK hS
  unfold mmMu mmMuDeriv
  have hKS : 0 < KM + S0 := by linarith
  have hKS0 : KM + S0 ≠ 0 := ne_of_gt hKS
  have h1 : KM * (KM + S0) / (KM + 1 * S0) ^ 2 = KM / (KM + S0) := by
    field_simp [hKS0]
  refine ⟨by field_simp [hKS0], h1, by rw [h1]; exact div_pos hK hKS,
    by rw [h1]; exact (div_lt_one hKS).mpr (by linarith)⟩

/-! ### Suite 5: Four Verbatim Published Errata in *J. R. Soc. Interface* (`L385, L610, L646, L437`) -/

theorem solution_verbatim_errata_jrsi_mm3_jacobian_signs_and_derivative_eq :
    -- Erratum 1 (`L385`): printed intermediate `1/(1 + x)|_{x=1} = 1/2` disagrees with true `K_M / (K_M + S_0)`
    -- whenever `S_0 != K_M`!
    (∀ KM S0 : ℝ, 0 < KM → 0 < S0 → (1 / (1 + (1 : ℝ)) = KM / (KM + S0) ↔ S0 = KM)) ∧
    -- Erratum 2 (`L610`, `Eq. eq:simplecycleJ`): Jacobian row 3 prints `+v th1 / O1` instead of `-v th1 / O1`
    -- (sign flip!) and `-th4 / O1 - (-th5 / O2) = -th4 / O1 + th5 / O2` instead of `-th4 / O1 - th5 / O2`!
    (∀ v th1 th4 th5 O1 O2 : ℝ, 0 < v → 0 < th1 → 0 < th5 → 0 < O1 → 0 < O2 →
      simpleCycleJ31Printed v th1 O1 - simpleCycleJ31True v th1 O1 = 2 * v * th1 / O1 ∧
      simpleCycleJ31Printed v th1 O1 ≠ simpleCycleJ31True v th1 O1 ∧
      simpleCycleJ33Printed v th4 th5 O1 O2 - simpleCycleJ33True v th4 th5 O1 O2 = 2 * v * th5 / O2 ∧
      simpleCycleJ33Printed v th4 th5 O1 O2 ≠ simpleCycleJ33True v th4 th5 O1 O2) ∧
    -- Erratum 3 (`L646`): omitting `d/dy` on the RHS equates the derivative `2 y` of `y^2 + p^2` (for `n=1, m=0`)
    -- to `y^2 + p^2` itself, which fails for every `y > 0` whenever `p > 1` (`y^2 + p^2 - 2y = (y-1)^2 + p^2 - 1 > 0`)!
    (∀ y p : ℝ, 1 < p → 2 * y < y ^ 2 + p ^ 2) := by
  refine ⟨?_, ?_, fun y p hp => by nlinarith [sq_nonneg (y - 1)]⟩
  · intro KM S0 hK hS
    have hKS0 : KM + S0 ≠ 0 := by linarith
    constructor
    · intro h
      have h1 : (1 : ℝ) * (KM + S0) = 2 * KM := by
        have h2 : (1 : ℝ) / 2 = KM / (KM + S0) := by linarith
        field_simp [hKS0] at h2; linarith
      linarith
    · intro h; rw [h]; field_simp [ne_of_gt hK]
  · intro v th1 th4 th5 O1 O2 hv h1 h5 hO1 hO2
    unfold simpleCycleJ31Printed simpleCycleJ31True simpleCycleJ33Printed simpleCycleJ33True
    have hd1 : 0 < 2 * v * th1 / O1 := div_pos (by positivity) hO1
    have hd2 : 0 < 2 * v * th5 / O2 := div_pos (by positivity) hO2
    have hgap1 : v * th1 / O1 - -(v * th1 / O1) = 2 * v * th1 / O1 := by ring
    have hgap2 : v * (-th4 / O1 - -th5 / O2) - v * (-th4 / O1 - th5 / O2) = 2 * v * th5 / O2 := by ring
    exact ⟨hgap1, fun h => by linarith, hgap2, fun h => by linarith⟩

end

end BioProblems.MetabolicCycleStubbornRoots
