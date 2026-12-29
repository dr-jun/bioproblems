import BioProblems.Statements.ModularConnectomeExtendedCriticality

/-!
# Formal Proofs for Controlling Extended Criticality via Modular Connectivity

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
two verbatim published errata (`L373` negative Gillespie waiting time and `L110` transient-window
normalization bias) for Gutjahr, Hövel & Viol (2021, `arXiv:2104.07939`).
-/

namespace BioProblems.ModularConnectomeExtendedCriticality

noncomputable section

open Finset

/-! ### Suite 1: Susceptibility Nonnegativity & Exact Variance Identity (`L102`) -/

theorem solution_susceptibility_nonnegativity_and_variance_identity :
    ∀ {M : ℕ} (N : ℝ) (rho : Fin M → ℝ),
      0 < M → 0 ≤ N → 0 < ∑ t : Fin M, rho t →
      let m1 := (∑ t : Fin M, rho t) / M
      susceptibility N rho =
        N * ((∑ t : Fin M, (rho t - m1) ^ 2) / M) / m1 ∧
      0 ≤ susceptibility N rho := by
  intro M N rho hM hN hsum
  dsimp only
  unfold susceptibility
  dsimp only
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  set m1 := (∑ t : Fin M, rho t) / M
  have hm1_pos : 0 < m1 := div_pos hsum hMpos
  have hvar : (∑ t : Fin M, rho t ^ 2) / M - m1 ^ 2 = (∑ t : Fin M, (rho t - m1) ^ 2) / M := by
    have hexp : ∑ t : Fin M, (rho t - m1) ^ 2 =
        (∑ t : Fin M, rho t ^ 2) - 2 * m1 * (∑ t : Fin M, rho t) + (M : ℝ) * m1 ^ 2 := by
      have h1 : ∀ t : Fin M, (rho t - m1) ^ 2 = rho t ^ 2 - 2 * m1 * rho t + m1 ^ 2 := fun t => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    have hsm : ∑ t : Fin M, rho t = (M : ℝ) * m1 := by
      dsimp only [m1]; field_simp [hM0]
    rw [hsm]
    field_simp [hM0]
    ring
  refine ⟨by rw [hvar], ?_⟩
  rw [hvar]
  have hsq : 0 ≤ ∑ t : Fin M, (rho t - m1) ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
  exact div_nonneg (mul_nonneg hN (div_nonneg hsq (le_of_lt hMpos))) (le_of_lt hm1_pos)

/-! ### Suite 2: Global Efficiency & Extended Clustering Unit Bounds (`L142, L175`) -/

theorem solution_global_efficiency_and_clustering_unit_bounds :
    -- If all off-diagonal shortest-path distances satisfy `1 <= d(i, j)`, then `0 < E <= 1` (`L142`)
    (∀ {N : ℕ} (d : Fin N → Fin N → ℝ), 2 ≤ N → (∀ i j, i ≠ j → 1 ≤ d i j) →
      0 < globalEfficiency d ∧ globalEfficiency d ≤ 1) ∧
    -- Extended clustering coefficient `c^d_i = |A| / C(|N_i|, 2) in [0, 1]` (`L175`)
    (∀ count denom : ℝ, 0 ≤ count → 0 < denom → count ≤ denom →
      0 ≤ count / denom ∧ count / denom ≤ 1) := by
  refine ⟨?_, fun c d hc hd hcd => ⟨div_nonneg hc (le_of_lt hd), (div_le_one hd).mpr hcd⟩⟩
  intro N d hN hd
  unfold globalEfficiency
  have hNpos : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have hterm_pos : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i, 0 < 1 / d i j := by
    intro i j hj
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact div_pos one_pos (lt_of_lt_of_le one_pos (hd i j hne))
  have hterm_le : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i, 1 / d i j ≤ 1 := by
    intro i j hj
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact (div_le_one (lt_of_lt_of_le one_pos (hd i j hne))).mpr (hd i j hne)
  have hsum_pos : 0 < ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (1 / d i j) := by
    have hi0 : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
    have hj1 : (⟨1, by omega⟩ : Fin N) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    have h1 : 0 < ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (1 / d ⟨0, by omega⟩ j) :=
      Finset.sum_pos (hterm_pos _) ⟨⟨1, by omega⟩, hj1⟩
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j hj => le_of_lt (hterm_pos i j hj)) hi0)
  have hsum_le : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (1 / d i j) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (1 / d i j)
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm_le i j hj
      _ = ∑ _i : Fin N, ((N - 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = (N : ℝ) * ((N : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  exact ⟨div_pos hsum_pos hden, (div_le_one hden).mpr hsum_le⟩

/-! ### Suite 3: Geodesic & Degree Shannon Entropy Nonnegativity and Upper Bound (`L150-L170`) -/

theorem solution_geodesic_and_degree_entropy_bounds :
    ∀ {K : ℕ} (p : Fin K → ℝ),
      0 < K → (∀ r, 0 < p r) → ∑ r : Fin K, p r = 1 →
      0 ≤ shannonEntropy p ∧ shannonEntropy p ≤ Real.log (K : ℝ) := by
  intro K p hK hp hsum
  unfold shannonEntropy
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hp_le1 : ∀ r, p r ≤ 1 := fun r => by
    have hle : p r ≤ ∑ s : Fin K, p s := Finset.single_le_sum (fun s _ => le_of_lt (hp s)) (Finset.mem_univ r)
    linarith
  have hnonneg : 0 ≤ -(∑ r : Fin K, p r * Real.log (p r)) := by
    rw [neg_nonneg]
    exact Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hp r)) (Real.log_nonpos (le_of_lt (hp r)) (hp_le1 r))
  have hupper : -(∑ r : Fin K, p r * Real.log (p r)) ≤ Real.log (K : ℝ) := by
    -- Gibbs inequality: `sum p_r * log(1 / (K * p_r)) <= sum p_r * (1 / (K * p_r) - 1) = 0`
    have hterm : ∀ r : Fin K, p r * Real.log (1 / ((K : ℝ) * p r)) ≤ 1 / (K : ℝ) - p r := by
      intro r
      have harg : 0 < 1 / ((K : ℝ) * p r) := div_pos one_pos (mul_pos hKpos (hp r))
      have hlog : Real.log (1 / ((K : ℝ) * p r)) ≤ 1 / ((K : ℝ) * p r) - 1 :=
        Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp r))
      have hsimp : p r * (1 / ((K : ℝ) * p r) - 1) = 1 / (K : ℝ) - p r := by
        field_simp [ne_of_gt hKpos, ne_of_gt (hp r)]
      linarith
    have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hterm r
    have hRHS : ∑ r : Fin K, (1 / (K : ℝ) - p r) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum]
      field_simp [ne_of_gt hKpos]
      ring
    have hLHS : ∑ r : Fin K, p r * Real.log (1 / ((K : ℝ) * p r)) =
        -(∑ r : Fin K, p r * Real.log (p r)) - Real.log (K : ℝ) := by
      have hlog_eq : ∀ r : Fin K,
          p r * Real.log (1 / ((K : ℝ) * p r)) = -(p r * Real.log (p r)) - p r * Real.log (K : ℝ) := by
        intro r
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hKpos) (ne_of_gt (hp r))]
        ring
      simp_rw [hlog_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul]
    linarith
  exact ⟨hnonneg, hupper⟩

/-! ### Suite 4: SIS Recovery Probability & Griffiths-Phase Width (`L120, L367`) -/

theorem solution_sis_recovery_probability_and_griffiths_width :
    -- `p = mu N_inf / (mu N_inf + lam k_inf) in (0, 1)`, complement `1 - p = lam k_inf / (...)`,
    -- and `p` is strictly decreasing in `lam` for `mu, N_inf, k_inf > 0`
    (∀ mu Ninf lam1 lam2 kinf : ℝ,
      0 < mu → 0 < Ninf → 0 < lam1 → 0 < kinf → lam1 < lam2 →
      0 < sisRecoveryProb mu Ninf lam1 kinf ∧
      sisRecoveryProb mu Ninf lam1 kinf < 1 ∧
      1 - sisRecoveryProb mu Ninf lam1 kinf = (lam1 * kinf) / (mu * Ninf + lam1 * kinf) ∧
      sisRecoveryProb mu Ninf lam2 kinf < sisRecoveryProb mu Ninf lam1 kinf) ∧
    -- Griffiths phase width `Delta GP = lam_c - lam_low > 0 <-> lam_low < lam_c` (`L120`)
    (∀ lamC lamLow : ℝ, 0 < lamC - lamLow ↔ lamLow < lamC) := by
  refine ⟨?_, fun _ _ => sub_pos⟩
  intro mu Ninf lam1 lam2 kinf hmu hN h1 hk hlt
  unfold sisRecoveryProb
  have hmN : 0 < mu * Ninf := mul_pos hmu hN
  have h1k : 0 < lam1 * kinf := mul_pos h1 hk
  have h2k : lam1 * kinf < lam2 * kinf := mul_lt_mul_of_pos_right hlt hk
  have hd1 : 0 < mu * Ninf + lam1 * kinf := by linarith
  have hd2 : 0 < mu * Ninf + lam2 * kinf := by linarith
  refine ⟨div_pos hmN hd1, (div_lt_one hd1).mpr (by linarith), ?_,
    div_lt_div_of_pos_left hmN hd1 (by linarith)⟩
  field_simp [ne_of_gt hd1]
  ring

/-! ### Suite 5: Verbatim Published Errata in `L373` (Negative Gillespie `tau`) & `L110` (Window Bias) -/

theorem solution_verbatim_errata_gillespie_negative_time_and_transient_norm :
    -- Erratum 1 (`L373`): missing minus sign makes printed `tau = ln(u) / (mu N_inf + lam k_inf) < 0`
    -- for EVERY uniform sample `u in (0, 1)` and positive total rate, opposite to true `tau > 0`!
    (∀ u mu Ninf lam kinf : ℝ,
      0 < u → u < 1 → 0 < mu * Ninf + lam * kinf →
      gillespieTauPrinted u mu Ninf lam kinf < 0 ∧
      0 < gillespieTauTrue u mu Ninf lam kinf ∧
      gillespieTauPrinted u mu Ninf lam kinf = -(gillespieTauTrue u mu Ninf lam kinf)) ∧
    -- Erratum 2 (`L110`): dividing `sum_{t = t'}^T rho(t)^n` by `T` instead of `T - t' + 1` yields
    -- `(T - t' + 1) / T < 1` on a constant signal `rho = 1` whenever `1 < t' <= T`!
    (∀ T tPrime : ℝ, 1 < tPrime → tPrime ≤ T →
      avgConstPrinted T tPrime < 1 ∧ 1 - avgConstPrinted T tPrime = (tPrime - 1) / T) := by
  refine ⟨?_, ?_⟩
  · intro u mu Ninf lam kinf hu0 hu1 hrate
    unfold gillespieTauPrinted gillespieTauTrue
    have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
    refine ⟨div_neg_of_neg_of_pos hlog hrate, div_pos (neg_pos.mpr hlog) hrate, by ring⟩
  · intro T tPrime ht1 htT
    unfold avgConstPrinted
    have hT : 0 < T := by linarith
    refine ⟨(div_lt_one hT).mpr (by linarith), ?_⟩
    field_simp [ne_of_gt hT]
    ring

end

end BioProblems.ModularConnectomeExtendedCriticality
