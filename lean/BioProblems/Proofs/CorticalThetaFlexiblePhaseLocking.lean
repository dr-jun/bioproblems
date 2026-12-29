import BioProblems.Statements.CorticalThetaFlexiblePhaseLocking

/-!
# Formal Proofs for Flexible Phase-Locking in Cortical Theta Oscillators

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
Table 1 conductance hierarchy audit for Wang and Pittman-Polletta (2026, `arXiv:2605.08014`,
`Theta_PL_arXiv_Updated.tex`).
-/

namespace BioProblems.CorticalThetaFlexiblePhaseLocking

noncomputable section

open Finset

/-! ### Suite 1: Instantaneous Sodium Activation Gate Bounds & Monotonicity (`Eq. 2`) -/

theorem solution_sodium_steady_state_gate_bounds :
    (∀ alpha beta : ℝ, 0 < alpha → 0 < beta →
      0 < gateFrac alpha beta ∧ gateFrac alpha beta < 1) ∧
    (∀ alpha beta : ℝ, 0 < alpha → 0 < beta →
      (gateFrac alpha beta = 1 / 2 ↔ alpha = beta)) ∧
    (∀ a1 a2 beta : ℝ, 0 < a1 → a1 < a2 → 0 < beta →
      gateFrac a1 beta < gateFrac a2 beta) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    unfold gateFrac
    exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · intro a b ha hb
    unfold gateFrac
    rw [div_eq_iff (ne_of_gt (by linarith : 0 < a + b))]
    constructor <;> intro h <;> linarith
  · intro a1 a2 b ha1 h12 hb
    unfold gateFrac
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### Suite 2: Superslow `I_{K_SS}` Gate Equilibrium & `[0, 1]` Positive Invariance (`Eq. 1`) -/

theorem solution_calcium_slow_gate_invariance_and_equilibrium :
    (∀ alphaQ betaQ q : ℝ, 0 < alphaQ + betaQ →
      qGateDot alphaQ betaQ q = -(alphaQ + betaQ) * (q - gateFrac alphaQ betaQ)) ∧
    (∀ alphaQ betaQ : ℝ, 0 < alphaQ → 0 < betaQ →
      0 < qGateDot alphaQ betaQ 0 ∧ qGateDot alphaQ betaQ 1 < 0) := by
  refine ⟨?_, ?_⟩
  · intro a b q hab
    unfold qGateDot gateFrac
    field_simp [ne_of_gt hab]; ring
  · intro a b ha hb
    unfold qGateDot
    exact ⟨by linarith, by linarith⟩

/-! ### Suite 3: Exact Delay-Frequency Phase-Locking Necessity Bound (`Eqs. 3-4`) -/

theorem solution_phase_locking_delay_frequency_bound :
    -- If `f* >= 1/D` and `D <= 1/f0`, then `f* >= f0` (cannot phase-lock strictly slower than `f0`)
    (∀ fStar f0 D : ℝ, 0 < f0 → 0 < D → 1 / D ≤ fStar → D ≤ 1 / f0 → f0 ≤ fStar) ∧
    -- Contrapositive (Eq. 4): flexible phase-locking to slower input (`f* < f0`) with `f* >= 1/D` NECESSITATES `D > 1/f0`!
    (∀ fStar f0 D : ℝ, 0 < f0 → 0 < D → 1 / D ≤ fStar → fStar < f0 → 1 / f0 < D) ∧
    -- Larger post-input spiking delay strictly lowers the minimum phase-locking frequency bound `1/D`
    (∀ D1 D2 : ℝ, 0 < D1 → D1 < D2 → 1 / D2 < 1 / D1) := by
  have h1 : ∀ fStar f0 D : ℝ, 0 < f0 → 0 < D → 1 / D ≤ fStar → D ≤ 1 / f0 → f0 ≤ fStar := by
    intro fStar f0 D hf0 hD hfl hDle
    have hDinv : f0 ≤ 1 / D := by
      rw [le_div_iff₀ hD]
      have := (le_div_iff₀ hf0).mp hDle; linarith
    linarith
  refine ⟨h1, ?_, fun D1 D2 hD1 h12 => div_lt_div_of_pos_left (by norm_num) hD1 h12⟩
  intro fStar f0 D hf0 hD hfl hlt
  by_contra hle
  push Not at hle
  have := h1 fStar f0 D hf0 hD hfl hle
  linarith

/-! ### Suite 4: 7-Channel Ohmic Effective Reversal-Potential Convex Enclosure (`Eq. 2`) -/

theorem solution_effective_reversal_potential_convex_enclosure :
    (∀ {K : ℕ} (g E : Fin K → ℝ) (V : ℝ), 0 < ∑ k : Fin K, g k →
      ohmicCurrentSum g E V = (∑ k : Fin K, g k) * (V - effReversal g E)) ∧
    (∀ {K : ℕ} (g E : Fin K → ℝ) (eMin eMax : ℝ),
      (∀ k, 0 ≤ g k) → 0 < ∑ k : Fin K, g k →
      (∀ k, eMin ≤ E k ∧ E k ≤ eMax) →
      eMin ≤ effReversal g E ∧ effReversal g E ≤ eMax) := by
  refine ⟨?_, ?_⟩
  · intro K g E V hsum
    unfold ohmicCurrentSum effReversal
    have hsp : ∑ k : Fin K, g k * (V - E k) = (∑ k : Fin K, g k) * V - ∑ k : Fin K, g k * E k := by
      have h1 : ∀ k : Fin K, g k * (V - E k) = g k * V - g k * E k := fun k => by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsp]
    field_simp [ne_of_gt hsum]
  · intro K g E eMin eMax hg hsum hb
    unfold effReversal
    constructor
    · rw [le_div_iff₀ hsum, Finset.mul_sum]
      calc ∑ k : Fin K, eMin * g k = ∑ k : Fin K, g k * eMin := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ k : Fin K, g k * E k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).1 (hg k)
    · rw [div_le_iff₀ hsum, Finset.mul_sum]
      calc ∑ k : Fin K, g k * E k ≤ ∑ k : Fin K, g k * eMax :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).2 (hg k)
        _ = ∑ k : Fin K, eMax * g k := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Suite 5: Table 1 Conductance & Reversal-Potential Hierarchy Audit (`Theta_PL_arXiv_Updated.tex`) -/

theorem solution_table1_conductance_hierarchy_and_timescale_audit :
    -- Exact Table 1 ordering: g_KSS (0.1512) < g_leak (0.27) < g_NaP (0.4307) < g_Ca (0.54) < g_m (1.4472) < g_KDR (54) < g_Na (125)
    ((1512 / 10000 : ℝ) < 27 / 100 ∧ (27 / 100 : ℝ) < 4307 / 10000 ∧
      (4307 / 10000 : ℝ) < 54 / 100 ∧ (54 / 100 : ℝ) < 14472 / 10000 ∧
      (14472 / 10000 : ℝ) < 54 ∧ (54 : ℝ) < 125) ∧
    -- Exact slow-to-superslow adaptation conductance ratio `g_m / g_KSS = 1.4472 / 0.1512 = 67 / 7`
    ((14472 / 10000 : ℝ) / (1512 / 10000) = 67 / 7) ∧
    -- Exact Table 1 reversal potential span `[-80 mV, +120 mV]`
    ((-80 : ℝ) < -65 ∧ (-65 : ℝ) < 40 ∧ (40 : ℝ) < 50 ∧ (50 : ℝ) < 120) := by
  norm_num

end

end BioProblems.CorticalThetaFlexiblePhaseLocking
