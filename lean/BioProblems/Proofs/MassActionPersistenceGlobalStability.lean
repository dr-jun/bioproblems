import BioProblems.Statements.MassActionPersistenceGlobalStability

/-!
# Formal Proofs for Persistence and Global Stability of Mass-Action Systems

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
the verbatim published column-duplication errata (`L2780, L2785`) for Casian Pantea (2011,
`arXiv:1103.0603`).
-/

namespace BioProblems.MassActionPersistenceGlobalStability

noncomputable section

open Finset

/-! ### Suite 1: 4-Species Non-Autonomous Mass-Action Conservation Laws (`Eq. eq:exMA`, L506-L513) -/

theorem solution_4species_mass_action_conservation_laws :
    ∀ k1 k2 k3 k4 k5 k6 cA cB cC cD : ℝ,
      exDotA k1 k2 k4 k5 k6 cA cB cC cD + exDotD k1 k2 k4 k5 k6 cA cB cC cD = 0 ∧
      exDotB k1 k2 k3 k4 cA cB cC cD + exDotC k1 k2 k3 k4 cA cB cC cD = 0 := by
  intro k1 k2 k3 k4 k5 k6 cA cB cC cD
  unfold exDotA exDotB exDotC exDotD
  exact ⟨by ring, by ring⟩

/-! ### Suite 2: Weak Reversibility Implies Endotacticity (`Remark rem:wrEndo`, L1096-L1101) -/

theorem solution_weak_reversibility_implies_endotacticity :
    -- If every product complex `P'` of a reaction `P -> P'` belongs to the source-complex set `SC`,
    -- and `P in esupp^v` minimizes `Q . v` over `SC` (`∀ Q ∈ SC, P . v <= Q . v`),
    -- then NO reaction from `P` points strictly below the supporting line (`(P' - P) . v >= 0`)!
    ∀ {N R : ℕ} (src prod : Fin R → Fin N → ℝ) (v : Fin N → ℝ),
      (∀ r : Fin R, ∃ r' : Fin R, prod r = src r') →
      ∀ r0 : Fin R, (∀ r : Fin R, dotProd (src r0) v ≤ dotProd (src r) v) →
        0 ≤ dotProd (fun i => prod r0 i - src r0 i) v := by
  intro N R src prod v hwr r0 hmin
  rcases hwr r0 with ⟨r', hr'⟩
  have hle : dotProd (src r0) v ≤ dotProd (prod r0) v := by
    rw [hr']; exact hmin r'
  unfold dotProd at hle ⊢
  have hsub : ∑ i : Fin N, (prod r0 i - src r0 i) * v i =
      (∑ i : Fin N, prod r0 i * v i) - ∑ i : Fin N, src r0 i * v i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-! ### Suite 3: The Domination Lemma (`Lemma lem:staysInside`, L1598-L1615) -/

theorem solution_domination_lemma_projected_drift_positivity :
    -- Exact formal proof of `Lemma lem:staysInside` (`L1598-L1615`):
    -- Given `d0 = (P'_0 - P_0) . v > 0`, reaction norms `B r >= |(P'_r - P_r) . v|` with `sum B > 0`,
    -- threshold `mu = (sum B) / d0`, if `K0 > 0` and `∀ r, K0 > mu * K r` (with `0 <= K r`),
    -- then total projected drift `K0 * d0 + sum_r K r * dr r > 0` strictly!
    ∀ {R : ℕ} (d0 K0 : ℝ) (dr K B : Fin R → ℝ),
      0 < d0 → 0 < K0 →
      (∀ r, 0 ≤ K r) → (∀ r, |dr r| ≤ B r) → (0 < ∑ r : Fin R, B r) →
      let mu := (∑ r : Fin R, B r) / d0
      (∀ r, mu * K r < K0) →
      0 < K0 * d0 + ∑ r : Fin R, K r * dr r := by
  intro R d0 K0 dr K B hd0 hK0 hKnn hB hBsum
  dsimp only
  intro hdom
  have hmu_pos : 0 < (∑ r : Fin R, B r) / d0 := div_pos hBsum hd0
  -- Wait: if `R = 0` then `sum B = 0`, contradicting `0 < sum B`; hence `Finset.univ` is nonempty!
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hBsum
    exact lt_irrefl 0 hBsum
  have hterm : ∀ r : Fin R, -(K0 / ((∑ s : Fin R, B s) / d0)) * B r ≤ K r * dr r := by
    intro r
    have hKr_lt : K r < K0 / ((∑ s : Fin R, B s) / d0) := (lt_div_iff₀' hmu_pos).mpr (hdom r)
    have hBnn : 0 ≤ B r := le_trans (abs_nonneg _) (hB r)
    have h1 : -(B r) ≤ dr r := (abs_le.mp (hB r)).1
    have h2 : -(K r * B r) ≤ K r * dr r := by nlinarith [hKnn r]
    have h3 : K r * B r ≤ (K0 / ((∑ s : Fin R, B s) / d0)) * B r :=
      mul_le_mul_of_nonneg_right (le_of_lt hKr_lt) hBnn
    linarith
  -- Moreover, since `0 < sum B`, at least one `r*` has `0 < B r*`, giving STRICT inequality on `r*`!
  have hex : ∃ r0 : Fin R, 0 < B r0 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ r : Fin R, B r ≤ 0 := Finset.sum_nonpos fun r _ => hall r
    linarith
  rcases hex with ⟨r0, hBr0⟩
  have hstrict : -(K0 / ((∑ s : Fin R, B s) / d0)) * B r0 < K r0 * dr r0 := by
    have hKr0 : K r0 < K0 / ((∑ s : Fin R, B s) / d0) := (lt_div_iff₀' hmu_pos).mpr (hdom r0)
    have h1 : -(B r0) ≤ dr r0 := (abs_le.mp (hB r0)).1
    nlinarith [hKnn r0]
  have hsum_lt : ∑ r : Fin R, (-(K0 / ((∑ s : Fin R, B s) / d0)) * B r) < ∑ r : Fin R, K r * dr r :=
    Finset.sum_lt_sum (fun r _ => hterm r) ⟨r0, Finset.mem_univ r0, hstrict⟩
  have hcollapse : ∑ r : Fin R, (-(K0 / ((∑ s : Fin R, B s) / d0)) * B r) = -(K0 * d0) := by
    rw [← Finset.mul_sum]
    field_simp [ne_of_gt hBsum, ne_of_gt hd0]
  linarith

/-! ### Suite 4: Rate-Bound Transfer & Affine Coordinate Projection Lifting (`L1620-L1632, L2306-L2355`) -/

theorem solution_rate_bound_transfer_and_affine_projection_lifting :
    -- Rate-bound transfer (`Remark rem:AfromMu`, L1625): if `eta in (0, 1)`, `k0 > eta`, `k < 1/eta`,
    -- and `m0 > (mu / eta^2) * m` with `m >= 0`, then `k0 * m0 > mu * (k * m)`!
    (∀ eta mu k0 k m0 m : ℝ, 0 < eta → 0 ≤ mu → eta < k0 → 0 ≤ k → k < 1 / eta → 0 ≤ m →
      (mu / eta ^ 2) * m < m0 → mu * (k * m) < k0 * m0) ∧
    -- Affine coordinate projection lifting (`Remarks rem:a_s, rem:injective`, L2320-L2355):
    -- Given `v1, v2 : Fin N -> R` with `v1 l = 1, v1 k = 0, v2 l = 0, v2 k = 1`,
    -- `a_s = gamma - gamma_l v1 - gamma_k v2` satisfies `a_s l = 0, a_s k = 0` and
    -- `(a_s + q1 v1 + q2 v2)_l = q1`, `(a_s + q1 v1 + q2 v2)_k = q2`!
    (∀ {N : ℕ} (l k : Fin N) (v1 v2 gamma : Fin N → ℝ) (q1 q2 : ℝ),
      v1 l = 1 → v1 k = 0 → v2 l = 0 → v2 k = 1 →
      let aS := fun i => gamma i - gamma l * v1 i - gamma k * v2 i
      aS l = 0 ∧ aS k = 0 ∧
      aS l + q1 * v1 l + q2 * v2 l = q1 ∧
      aS k + q1 * v1 k + q2 * v2 k = q2) := by
  refine ⟨?_, ?_⟩
  · intro eta mu k0 k m0 m heta hmu hk0 hknn hk hm hmon
    have hk0_pos : 0 < k0 := lt_trans heta hk0
    have h1 : eta * ((mu / eta ^ 2) * m) < k0 * m0 := by
      have hm0_pos : 0 < m0 := lt_of_le_of_lt (mul_nonneg (div_nonneg hmu (sq_nonneg _)) hm) hmon
      have h_a : eta * ((mu / eta ^ 2) * m) ≤ k0 * ((mu / eta ^ 2) * m) :=
        mul_le_mul_of_nonneg_right (le_of_lt hk0) (mul_nonneg (div_nonneg hmu (sq_nonneg _)) hm)
      have h_b : k0 * ((mu / eta ^ 2) * m) < k0 * m0 := mul_lt_mul_of_pos_left hmon hk0_pos
      linarith
    have h2 : mu * (k * m) ≤ eta * ((mu / eta ^ 2) * m) := by
      have heq : eta * ((mu / eta ^ 2) * m) = mu * ((1 / eta) * m) := by
        field_simp [ne_of_gt heta]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_of_lt hk) hm) hmu
    linarith
  · intro N l k v1 v2 gamma q1 q2 h1l h1k h2l h2k
    dsimp only
    rw [h1l, h1k, h2l, h2k]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Suite 5: Verbatim Published Errata in `L2780` & `L2785` (Singular Repeated-Column Matrices) -/

theorem solution_verbatim_errata_repeated_columns_singular_theta_psi :
    -- Both `L2780` (`Theta = (v^1, v^1)`) and `L2785` (`Psi_{k,l} = (pi_W v^2, pi_W v^2)`) repeat
    -- identical columns, so `M * [1, -1]^T = 0` identically (nontrivial kernel, non-injective!)
    -- and every `2 x 2` minor determinant vanishes identically (`det = 0`), breaking `Remark rem:injective`!
    (∀ {N : ℕ} (v : Fin N → ℝ) (i : Fin N),
      repeatedColMat v i 0 * (1 : ℝ) + repeatedColMat v i 1 * (-1 : ℝ) = 0) ∧
    (∀ {N : ℕ} (v : Fin N → ℝ) (i1 i2 : Fin N),
      repeatedColMat v i1 0 * repeatedColMat v i2 1 -
        repeatedColMat v i1 1 * repeatedColMat v i2 0 = 0) := by
  refine ⟨fun v i => by unfold repeatedColMat; ring,
    fun v i1 i2 => by unfold repeatedColMat; ring⟩

end

end BioProblems.MassActionPersistenceGlobalStability
