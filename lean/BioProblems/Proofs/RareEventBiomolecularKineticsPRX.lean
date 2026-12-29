import BioProblems.Statements.RareEventBiomolecularKineticsPRX

/-!
# Formal Proofs for Efficient Estimation of Rare-Event Kinetics (*Phys. Rev. X* 6:011009)

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 rare-event Markov state model
theorem suites and two verbatim published errata (`L33` unnormalized Gaussian prefactor
`1 / (sqrt(2 pi) sigma^2)` and `L121/L132-L133` inverted forward-committor boundary conditions)
for Trendelkamp-Schroer and Noe (2014/2016, `arXiv:1409.6439`).
-/

namespace BioProblems.RareEventBiomolecularKineticsPRX

noncomputable section

open Finset

/-! ### Suite 1: 3-State Metastable Markov Chain Stationary Distribution & Detailed Balance (`L1268-L1281`) -/

theorem solution_3state_markov_chain_stationary_and_detailed_balance :
    (∀ eps : ℝ, ∀ i : Fin 3, ∑ j : Fin 3, toyP eps i j = 1) ∧
    (∀ eps : ℝ, 0 < eps → ∑ i : Fin 3, toyPi eps i = 1) ∧
    (∀ eps : ℝ, ∀ i j : Fin 3, toyPi eps i * toyP eps i j = toyPi eps j * toyP eps j i) ∧
    (∀ eps : ℝ, ∀ j : Fin 3, ∑ i : Fin 3, toyPi eps i * toyP eps i j = toyPi eps j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eps i
    fin_cases i
    · simp [Fin.sum_univ_three, toyP]
    · simp [Fin.sum_univ_three, toyP]; norm_num
    · simp [Fin.sum_univ_three, toyP]
  · intro eps heps
    rw [Fin.sum_univ_three]
    unfold toyPi
    have h1e : 1 + eps ≠ 0 := by linarith
    field_simp [h1e]; ring
  · intro eps i j
    fin_cases i <;> fin_cases j <;> simp [toyPi, toyP] <;> ring
  · intro eps j
    fin_cases j <;> simp [Fin.sum_univ_three, toyPi, toyP] <;> ring

/-! ### Suite 2: Exact 3-State Spectrum `{1, 1 - eps, -eps}` & Implied Timescale Bound (`L1295-L1300`) -/

theorem solution_3state_exact_spectrum_and_timescale_bound :
    (∀ eps lam : ℝ, toyCharPoly eps lam = (lam - 1) * (lam - (1 - eps)) * (lam + eps)) ∧
    -- Implied timescale upper bound `-1 / log(1 - eps) <= 1 / eps` for `eps in (0, 1)` (`L1300`)
    (∀ eps : ℝ, 0 < eps → eps < 1 → -(1 / Real.log (1 - eps)) ≤ 1 / eps) := by
  refine ⟨fun _ _ => by unfold toyCharPoly; ring, ?_⟩
  intro eps he0 he1
  have h1e : 0 < 1 - eps := by linarith
  have hlog_neg : Real.log (1 - eps) < 0 := Real.log_neg h1e (by linarith)
  have hlog_le : Real.log (1 - eps) ≤ -eps := by
    linarith [Real.log_le_sub_one_of_pos h1e]
  have hpos_neglog : 0 < -Real.log (1 - eps) := by linarith
  have hrewrite : -(1 / Real.log (1 - eps)) = 1 / (-Real.log (1 - eps)) := by ring
  rw [hrewrite]
  exact div_le_div_of_nonneg_left (by norm_num) he0 (by linarith)

/-! ### Suite 3: Double-Well Critical Points & Metropolis-Hastings Detailed Balance (`L1392, L1837`) -/

theorem solution_double_well_critical_points_and_metropolis_balance :
    -- Exact derivative zeros: `doubleWellDeriv = 0 <-> x = sigma ∨ x = -sigma ∨ x = -delta sigma / 4`
    (∀ sig delta x : ℝ,
      doubleWellDeriv sig delta x = 0 ↔ x = sig ∨ x = -sig ∨ x = -(delta * sig) / 4) ∧
    -- Exact Metropolis-Hastings detailed balance for `p_ij = min(1, pi_j q_ji / (pi_i q_ij))` (`L1837`)
    (∀ pii pij qij qji : ℝ, 0 < pii → 0 < pij → 0 < qij → 0 < qji →
      pii * qij * min 1 ((pij * qji) / (pii * qij)) =
        pij * qji * min 1 ((pii * qij) / (pij * qji))) := by
  refine ⟨?_, ?_⟩
  · intro sig delta x
    unfold doubleWellDeriv
    constructor
    · intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · have : (x - sig) * (x + sig) = 0 := by linarith
        rcases mul_eq_zero.mp this with ha | hb
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> ring
  · intro pii pij qij qji hpi hpj hqij hqji
    set r := (pij * qji) / (pii * qij)
    have hr : 0 < r := by positivity
    have hinv : (pii * qij) / (pij * qji) = 1 / r := by
      dsimp only [r]; field_simp [ne_of_gt hpi, ne_of_gt hpj, ne_of_gt hqij, ne_of_gt hqji]
    rw [hinv]
    by_cases hle : r ≤ 1
    · rw [min_eq_right hle, min_eq_left ((one_le_div hr).mpr hle), mul_one]
      dsimp only [r]; field_simp [ne_of_gt hpi, ne_of_gt hqij]
    · push Not at hle
      rw [min_eq_left (le_of_lt hle), min_eq_right ((div_le_one hr).mpr (le_of_lt hle)), mul_one]
      dsimp only [r]; field_simp [ne_of_gt hpj, ne_of_gt hqji]

/-! ### Suite 4: Fundamental Relative-Error Invariance Under Fixed Stationary Vector (`Eq. eq:fundamental_error_relation`, L2083) -/

theorem solution_fundamental_relative_error_invariance :
    -- With fixed positive stationary weights `pi_i, pi_j > 0` and `p_ji = (pi_i / pi_j) * p_ij`,
    -- both mean and standard deviation scale by `c = pi_i / pi_j > 0`, leaving relative error INVARIANT!
    ∀ pii pij mu var : ℝ, 0 < pii → 0 < pij → 0 < mu → 0 ≤ var →
      let c := pii / pij
      Real.sqrt (c ^ 2 * var) / (c * mu) = Real.sqrt var / mu := by
  intro pii pij mu var hpi hpj hmu _
  dsimp only
  have hc : 0 < pii / pij := div_pos hpi hpj
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hc),
    mul_div_mul_left _ _ (ne_of_gt hc)]

/-! ### Suite 5: Verbatim Published Errata in *PRX* 6:011009 (`L33` Prefactor & `L121/L132` Committor BCs) -/

theorem solution_verbatim_errata_prx_gaussian_norm_and_committor_bcs :
    -- Erratum 1 (`L33`): printed Gaussian prefactor `1 / (sqrt(2 pi) sigma^2)` equals `(1 / sigma) * trueGaussPrefactor`,
    -- so its integral over `y in R` equals `1 / sigma != 1` whenever `sigma = sqrt(2 dt / beta) != 1`!
    (∀ piVal sig : ℝ, 0 < piVal → 0 < sig →
      printedGaussPrefactor piVal sig = (1 / sig) * trueGaussPrefactor piVal sig ∧
      (sig ≠ 1 → printedGaussPrefactor piVal sig ≠ trueGaussPrefactor piVal sig)) ∧
    -- Erratum 2 (`L121` vs `L132-L133`): `q_A = P(T_A < T_B)` has `q_A = 1` on `A` and `0` on `B`,
    -- exact complement `1 - q_B` of the BVP boundary values `0` on `A`, `1` on `B` (`L132-L133`)!
    (∀ qB : ℝ, 0 ≤ qB → qB ≤ 1 →
      let qA := 1 - qB
      (qB = 0 → qA = 1) ∧ (qB = 1 → qA = 0) ∧ qA + qB = 1) := by
  refine ⟨?_, fun qB _ _ => ⟨fun h => by linarith, fun h => by linarith, by ring⟩⟩
  intro piVal sig hpi hsig
  unfold printedGaussPrefactor trueGaussPrefactor
  have hsq : Real.sqrt (2 * piVal) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hsig0 : sig ≠ 0 := ne_of_gt hsig
  have hrel : 1 / (Real.sqrt (2 * piVal) * sig ^ 2) = (1 / sig) * (1 / (Real.sqrt (2 * piVal) * sig)) := by
    field_simp [hsq, hsig0]
  refine ⟨hrel, fun hne heq => ?_⟩
  have hpos : 0 < 1 / (Real.sqrt (2 * piVal) * sig) :=
    div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by linarith)) hsig)
  rw [hrel] at heq
  have h1 : 1 / sig = 1 := mul_right_cancel₀ (ne_of_gt hpos) (by linarith)
  exact hne ((div_eq_one_iff_eq hsig0).mp h1).symm

end

end BioProblems.RareEventBiomolecularKineticsPRX
