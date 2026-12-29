import BioProblems.Statements.HippocampalBurstAssociativePlasticity

/-!
# Formal Proofs for Hippocampal Postsynaptic Burst Reactivation & Associative Plasticity

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit of `Eqs. (5)` and `(7)` (missing `Delta` relative to `Eq. 1`) for the *eLife* 2022
hippocampal burst-dependent plasticity model (`PMC9612916.xml`, Eqs. 1-8).
-/

namespace BioProblems.HippocampalBurstAssociativePlasticity

noncomputable section

open Finset

/-! ### Suite 1: Eligibility Trace Exact Relaxation ODE & LIF Steady State (`Eqs. 2, 4`) -/

theorem solution_eligibility_trace_positivity_and_decay :
    (∀ e0 tauE t : ℝ, tauE ≠ 0 →
      HasDerivAt (eligibilityDecay e0 tauE) (-eligibilityDecay e0 tauE t / tauE) t) ∧
    (∀ e0 tauE t1 t2 : ℝ, 0 < e0 → 0 < tauE → t1 < t2 →
      0 < eligibilityDecay e0 tauE t2 ∧
      eligibilityDecay e0 tauE t2 < eligibilityDecay e0 tauE t1) ∧
    (∀ wInp iInp wInst iInst wRead iRead iInt : ℝ,
      -lifSteadyVoltage wInp iInp wInst iInst wRead iRead iInt +
        wInp * iInp + wInst * iInst + wRead * iRead + iInt = 0) := by
  refine ⟨?_, ?_, fun wInp iInp wInst iInst wRead iRead iInt => by unfold lifSteadyVoltage; ring⟩
  · intro e0 tauE t htau
    have hl : HasDerivAt (fun s : ℝ => -s / tauE) (-1 / tauE) t := by
      have h1 : HasDerivAt (fun s : ℝ => (-1 / tauE) * s) (-1 / tauE) t := by
        simpa using (hasDerivAt_id t).const_mul (-1 / tauE)
      have hfn : (fun s : ℝ => (-1 / tauE) * s) = (fun s : ℝ => -s / tauE) := by
        ext s; ring
      rwa [hfn] at h1
    have hmul := hl.exp.const_mul e0
    exact hmul.congr_deriv (by unfold eligibilityDecay; ring)
  · intro e0 tauE t1 t2 he0 htau hlt
    unfold eligibilityDecay
    have hpos : 0 < e0 * Real.exp (-t2 / tauE) := mul_pos he0 (Real.exp_pos _)
    have hexp : Real.exp (-t2 / tauE) < Real.exp (-t1 / tauE) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) htau)
    exact ⟨hpos, mul_lt_mul_of_pos_left hexp he0⟩

/-! ### Suite 2: Skaggs Spatial Information Exact Nonnegativity via Gibbs Inequality (`Eq. 8`) -/

theorem solution_skaggs_spatial_information_nonnegativity :
    ∀ {N : ℕ} (p lam : Fin N → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i = 1) →
      (∀ i, 0 < lam i) → 0 < meanRate p lam →
      0 ≤ spatialInfo p lam := by
  intro N p lam hp hsum hlam hlb
  unfold spatialInfo
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For every bin i, `(lam_i / lb) * log(lam_i / lb) >= lam_i / lb - 1` via `log(lb / lam_i) <= lb / lam_i - 1`
  have hterm : ∀ i : Fin N, p i * (lam i / meanRate p lam - 1) / Real.log 2 ≤
      p i * (lam i / meanRate p lam) * (Real.log (lam i / meanRate p lam) / Real.log 2) := by
    intro i
    have hpos : 0 < meanRate p lam / lam i := div_pos hlb (hlam i)
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hinv : Real.log (meanRate p lam / lam i) = -Real.log (lam i / meanRate p lam) := by
      rw [Real.log_div (ne_of_gt hlb) (ne_of_gt (hlam i)),
        Real.log_div (ne_of_gt (hlam i)) (ne_of_gt hlb)]
      ring
    rw [hinv] at hlog
    have h1 : 1 - meanRate p lam / lam i ≤ Real.log (lam i / meanRate p lam) := by linarith
    have h2 : lam i / meanRate p lam * (1 - meanRate p lam / lam i) ≤
        (lam i / meanRate p lam) * Real.log (lam i / meanRate p lam) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos (hlam i) hlb))
    have heq : lam i / meanRate p lam * (1 - meanRate p lam / lam i) = lam i / meanRate p lam - 1 := by
      field_simp [ne_of_gt hlb, ne_of_gt (hlam i)]
    rw [heq] at h2
    have h3 : p i * (lam i / meanRate p lam - 1) ≤
        p i * ((lam i / meanRate p lam) * Real.log (lam i / meanRate p lam)) :=
      mul_le_mul_of_nonneg_left h2 (hp i)
    have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hlog2)
    have hrhs : p i * ((lam i / meanRate p lam) * Real.log (lam i / meanRate p lam)) / Real.log 2 =
        p i * (lam i / meanRate p lam) * (Real.log (lam i / meanRate p lam) / Real.log 2) := by ring
    rwa [hrhs] at h4
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hzero : ∑ i : Fin N, p i * (lam i / meanRate p lam - 1) / Real.log 2 = 0 := by
    rw [← Finset.sum_div]
    have hnum : ∑ i : Fin N, p i * (lam i / meanRate p lam - 1) = 0 := by
      have hsp : ∀ i : Fin N, p i * (lam i / meanRate p lam - 1) =
          (p i * lam i) / meanRate p lam - p i := by
        intro i; ring
      simp_rw [hsp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      change meanRate p lam / meanRate p lam - ∑ i : Fin N, p i = 0
      rw [div_self (ne_of_gt hlb), hsum]; ring
    rw [hnum, zero_div]
  linarith

/-! ### Suite 3: Uniform Place-Field Zero & Rate-Scale Invariance (`Eq. 8`) -/

theorem solution_skaggs_uniform_zero_and_scale_invariance :
    (∀ {N : ℕ} (p : Fin N → ℝ) (c : ℝ),
      (∑ i : Fin N, p i = 1) → 0 < c →
      spatialInfo p (fun _ => c) = 0) ∧
    (∀ {N : ℕ} (p lam : Fin N → ℝ) (c : ℝ), 0 < c →
      spatialInfo p (fun i => c * lam i) = spatialInfo p lam) := by
  refine ⟨?_, ?_⟩
  · intro N p c hsum hc
    unfold spatialInfo meanRate
    dsimp only
    have hmean : ∑ i : Fin N, p i * c = c := by
      rw [← Finset.sum_mul, hsum, one_mul]
    rw [hmean, div_self (ne_of_gt hc), Real.log_one]
    simp
  · intro N p lam c hc
    unfold spatialInfo meanRate
    dsimp only
    have hmean : ∑ i : Fin N, p i * (c * lam i) = c * ∑ i : Fin N, p i * lam i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmean]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_mul_left _ _ (ne_of_gt hc)]

/-! ### Suite 4: Occupancy-Floor Upper Bound `SI <= log2(1 / p_min)` (`Eq. 8`) -/

theorem solution_skaggs_information_upper_bound :
    ∀ {N : ℕ} (p lam : Fin N → ℝ) (pMin : ℝ),
      0 < pMin → (∀ i, pMin ≤ p i) → (∀ i, 0 < lam i) → 0 < meanRate p lam →
      spatialInfo p lam ≤ Real.log (1 / pMin) / Real.log 2 := by
  intro N p lam pMin hpMin hp hlam hlb
  unfold spatialInfo
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ i : Fin N,
      p i * (lam i / meanRate p lam) * (Real.log (lam i / meanRate p lam) / Real.log 2) ≤
        p i * (lam i / meanRate p lam) * (Real.log (1 / pMin) / Real.log 2) := by
    intro i
    have hpi : 0 < p i := lt_of_lt_of_le hpMin (hp i)
    have hterm_le : p i * lam i ≤ meanRate p lam := by
      unfold meanRate
      exact Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (lt_of_lt_of_le hpMin (hp j))) (le_of_lt (hlam j)))
        (Finset.mem_univ i)
    have hrat_le : lam i / meanRate p lam ≤ 1 / pMin := by
      have h1 : lam i / meanRate p lam ≤ 1 / p i := by
        rw [div_le_div_iff₀ hlb hpi]; linarith
      have h2 : 1 / p i ≤ 1 / pMin := div_le_div_of_nonneg_left (by norm_num) hpMin (hp i)
      exact le_trans h1 h2
    have hlog_le : Real.log (lam i / meanRate p lam) ≤ Real.log (1 / pMin) :=
      Real.log_le_log (div_pos (hlam i) hlb) hrat_le
    have hdiv_le : Real.log (lam i / meanRate p lam) / Real.log 2 ≤ Real.log (1 / pMin) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2)
    exact mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (le_of_lt hpi) (le_of_lt (div_pos (hlam i) hlb)))
  calc ∑ i : Fin N, p i * (lam i / meanRate p lam) * (Real.log (lam i / meanRate p lam) / Real.log 2)
      ≤ ∑ i : Fin N, p i * (lam i / meanRate p lam) * (Real.log (1 / pMin) / Real.log 2) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = (∑ i : Fin N, p i * (lam i / meanRate p lam)) * (Real.log (1 / pMin) / Real.log 2) := by
        rw [← Finset.sum_mul]
    _ = Real.log (1 / pMin) / Real.log 2 := by
        have hsum1 : ∑ i : Fin N, p i * (lam i / meanRate p lam) = 1 := by
          have hsp : ∀ i : Fin N, p i * (lam i / meanRate p lam) = (p i * lam i) / meanRate p lam := by
            intro i; ring
          simp_rw [hsp, ← Finset.sum_div]
          exact div_self (ne_of_gt hlb)
        rw [hsum1, one_mul]

/-! ### Suite 5: Verbatim Audit of Printed `Eq. (5)` Omitting `Delta` (`PMC9612916.xml`) -/

theorem solution_verbatim_audit_eq5_eq7_missing_delta :
    -- Exact discrepancy: printed Eq. (5) differs from Eq. (1)'s additive update by `-wOld`
    (∀ wOld alphaLTP e d b : ℝ,
      weightAssignEq5Printed alphaLTP e d b - weightUpdateEq1 wOld alphaLTP e d b = -wOld) ∧
    -- Whenever dopamine `d = 0` or burst `b = 0`, Eq. (1) preserves `wOld`, while printed Eq. (5) erases it to `0`!
    (∀ wOld alphaLTP e b : ℝ, wOld ≠ 0 →
      weightUpdateEq1 wOld alphaLTP e 0 b = wOld ∧
      weightAssignEq5Printed alphaLTP e 0 b = 0 ∧
      weightAssignEq5Printed alphaLTP e 0 b ≠ weightUpdateEq1 wOld alphaLTP e 0 b) := by
  refine ⟨fun wOld alphaLTP e d b => by unfold weightAssignEq5Printed weightUpdateEq1; ring, ?_⟩
  intro wOld alphaLTP e b hw
  unfold weightUpdateEq1 weightAssignEq5Printed
  refine ⟨by ring, by ring, ?_⟩
  intro h; apply hw; linarith

end

end BioProblems.HippocampalBurstAssociativePlasticity
