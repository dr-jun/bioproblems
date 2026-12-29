import BioProblems.Statements.SlidingModeAbsenceSeizureControl

/-!
# Formal Proofs for Robust Closed-Loop Control of Spike-and-Wave Discharges

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit (`Eq. 25` negative radicand when `rho > kc*thetaM^2/4 + omegaN` and `Eq. 20` `k_{c1}`
symbol mismatch) for Ge et al. (2019, *Scientific Reports* 9:9071, `PMC6591255.xml`).
-/

namespace BioProblems.SlidingModeAbsenceSeizureControl

noncomputable section

open Finset

/-! ### Suite 1: Sliding-Mode Reaching Lyapunov Inequality (`Eqs. 6-10`) -/

theorem solution_sliding_mode_reaching_lyapunov_bound :
    (∀ s : ℝ, s * signGe s = |s|) ∧
    (∀ lam rho s dist L : ℝ, |dist| ≤ L →
      smcLyapDot lam rho s dist ≤ -|s| * (lam * |s| + rho - L)) ∧
    (∀ lam rho s dist L : ℝ, 0 ≤ lam → L < rho → |dist| ≤ L → s ≠ 0 →
      smcLyapDot lam rho s dist < 0) := by
  have hsign : ∀ s : ℝ, s * signGe s = |s| := by
    intro s
    unfold signGe
    split_ifs with hs
    · rw [mul_one, abs_of_nonneg hs]
    · rw [abs_of_neg (not_le.mp hs)]; ring
  have hbound : ∀ lam rho s dist L : ℝ, |dist| ≤ L →
      smcLyapDot lam rho s dist ≤ -|s| * (lam * |s| + rho - L) := by
    intro lam rho s dist L hL
    unfold smcLyapDot smcControl
    have hsdist : s * dist ≤ |s| * L := by
      calc s * dist ≤ |s * dist| := le_abs_self _
        _ = |s| * |dist| := abs_mul s dist
        _ ≤ |s| * L := mul_le_mul_of_nonneg_left hL (abs_nonneg s)
    have heq : s * (-lam * s - rho * signGe s + dist) =
        -lam * |s| ^ 2 - rho * (s * signGe s) + s * dist := by
      rw [sq_abs]; ring
    rw [heq, hsign s]
    nlinarith
  refine ⟨hsign, hbound, ?_⟩
  intro lam rho s dist L hlam hrho hL hs
  have hb := hbound lam rho s dist L hL
  have habs : 0 < |s| := abs_pos.mpr hs
  have hpos : 0 < |s| * (lam * |s| + rho - L) := mul_pos habs (by nlinarith)
  linarith

/-! ### Suite 2: Adaptive RBFNN Exact Cancellation & Parameter-Norm Bound (`Eqs. 16-19`) -/

theorem solution_adaptive_rbfnn_cancellation_and_norm_bound :
    -- Corrected Eq. (13) (`+gamma*s*phi`) achieves exact cancellation of `-s <thetaTilde, phi>`
    (∀ {p : ℕ} (lam kc s omega : ℝ) (thetaHat thetaStar phi : Fin p → ℝ),
      adaptLyapDotCorrected lam kc s omega thetaHat thetaStar phi =
        -lam * s ^ 2 - s * omega - kc * |s| * dotP (fun i => thetaHat i - thetaStar i) thetaHat) ∧
    -- Verbatim printed Eq. (13) (`-gamma*s*phi`) + Eq. (17) line 2 FAILS to cancel and doubles `-2*s <thetaTilde, phi>`!
    (∀ {p : ℕ} (lam kc s omega : ℝ) (thetaHat thetaStar phi : Fin p → ℝ),
      adaptLyapDotPrinted lam kc s omega thetaHat thetaStar phi =
        -lam * s ^ 2 - 2 * s * dotP (fun i => thetaHat i - thetaStar i) phi - s * omega -
          kc * |s| * dotP (fun i => thetaHat i - thetaStar i) thetaHat) ∧
    (adaptLyapDotPrinted 0 0 1 0 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) = -2) ∧
    (∀ {p : ℕ} (thetaHat thetaStar : Fin p → ℝ),
      let tt : Fin p → ℝ := fun i => thetaHat i - thetaStar i
      dotP tt thetaHat = sqNormP tt + dotP tt thetaStar ∧
      sqNormP tt - Real.sqrt (sqNormP tt) * Real.sqrt (sqNormP thetaStar) ≤ dotP tt thetaHat) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p lam kc s omega thetaHat thetaStar phi
    unfold adaptLyapDotCorrected dotP
    have h1 : ∑ i : Fin p, (thetaHat i - thetaStar i) * (s * phi i - kc * |s| * thetaHat i) =
        s * (∑ i : Fin p, (thetaHat i - thetaStar i) * phi i) -
          kc * |s| * (∑ i : Fin p, (thetaHat i - thetaStar i) * thetaHat i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  · intro p lam kc s omega thetaHat thetaStar phi
    unfold adaptLyapDotPrinted dotP
    have h1 : ∑ i : Fin p, (thetaHat i - thetaStar i) * (-s * phi i - kc * |s| * thetaHat i) =
        -s * (∑ i : Fin p, (thetaHat i - thetaStar i) * phi i) -
          kc * |s| * (∑ i : Fin p, (thetaHat i - thetaStar i) * thetaHat i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  · unfold adaptLyapDotPrinted dotP; norm_num
  · intro p thetaHat thetaStar
    dsimp only
    unfold dotP sqNormP
    have hdec : ∑ i : Fin p, (thetaHat i - thetaStar i) * thetaHat i =
        (∑ i : Fin p, (thetaHat i - thetaStar i) ^ 2) +
          ∑ i : Fin p, (thetaHat i - thetaStar i) * thetaStar i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨hdec, ?_⟩
    rw [hdec]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin p => thetaHat i - thetaStar i) thetaStar
    have hnn1 : 0 ≤ ∑ i : Fin p, (thetaHat i - thetaStar i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin p, (thetaStar i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod_nn : 0 ≤ Real.sqrt (∑ i : Fin p, (thetaHat i - thetaStar i) ^ 2) *
        Real.sqrt (∑ i : Fin p, (thetaStar i) ^ 2) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have habs : |∑ i : Fin p, (thetaHat i - thetaStar i) * thetaStar i| ≤
        Real.sqrt (∑ i : Fin p, (thetaHat i - thetaStar i) ^ 2) * Real.sqrt (∑ i : Fin p, (thetaStar i) ^ 2) := by
      have hsq : |∑ i : Fin p, (thetaHat i - thetaStar i) * thetaStar i| ^ 2 ≤
          (Real.sqrt (∑ i : Fin p, (thetaHat i - thetaStar i) ^ 2) *
            Real.sqrt (∑ i : Fin p, (thetaStar i) ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        exact hcs
      nlinarith [abs_nonneg (∑ i : Fin p, (thetaHat i - thetaStar i) * thetaStar i), hprod_nn]
    linarith [(abs_le.mp habs).1]

/-! ### Suite 3: Square-Completion & Ultimate Boundedness Regions (`Eqs. 20-22`) -/

theorem solution_square_completion_and_uub_regions :
    (∀ lam kc thetaM omegaN absS nrm : ℝ,
      eq20Bracket lam kc thetaM omegaN absS nrm =
        lam * absS + kc * (nrm - thetaM / 2) ^ 2 - (kc * thetaM ^ 2 / 4 + omegaN)) ∧
    (∀ lam kc thetaM omegaN absS nrm : ℝ, 0 < lam → 0 < kc →
      (kc * thetaM ^ 2 / 4 + omegaN) / lam < absS →
      0 < eq20Bracket lam kc thetaM omegaN absS nrm) ∧
    (∀ lam kc thetaM omegaN absS nrm : ℝ, 0 ≤ lam → 0 ≤ absS → 0 < kc →
      0 ≤ kc * thetaM ^ 2 / 4 + omegaN →
      thetaM / 2 + Real.sqrt ((kc * thetaM ^ 2 / 4 + omegaN) / kc) < nrm →
      0 < eq20Bracket lam kc thetaM omegaN absS nrm) := by
  have hcomp : ∀ lam kc thetaM omegaN absS nrm : ℝ,
      eq20Bracket lam kc thetaM omegaN absS nrm =
        lam * absS + kc * (nrm - thetaM / 2) ^ 2 - (kc * thetaM ^ 2 / 4 + omegaN) := by
    intro lam kc thetaM omegaN absS nrm
    unfold eq20Bracket; ring
  refine ⟨hcomp, ?_, ?_⟩
  · intro lam kc thetaM omegaN absS nrm hlam hkc hs
    rw [hcomp]
    have h1 : kc * thetaM ^ 2 / 4 + omegaN < lam * absS := by
      have := (div_lt_iff₀ hlam).mp hs; linarith
    have h2 : 0 ≤ kc * (nrm - thetaM / 2) ^ 2 := mul_nonneg (le_of_lt hkc) (sq_nonneg _)
    linarith
  · intro lam kc thetaM omegaN absS nrm hlam habs hkc hrad hnrm
    rw [hcomp]
    have hsr_nn : 0 ≤ Real.sqrt ((kc * thetaM ^ 2 / 4 + omegaN) / kc) := Real.sqrt_nonneg _
    have hlt : Real.sqrt ((kc * thetaM ^ 2 / 4 + omegaN) / kc) < nrm - thetaM / 2 := by linarith
    have hsq_lt : (kc * thetaM ^ 2 / 4 + omegaN) / kc < (nrm - thetaM / 2) ^ 2 := by
      have hsq := Real.sq_sqrt (div_nonneg hrad (le_of_lt hkc))
      nlinarith
    have hmul : kc * thetaM ^ 2 / 4 + omegaN < kc * (nrm - thetaM / 2) ^ 2 := by
      have := (div_lt_iff₀ hkc).mp hsq_lt; linarith
    have hls : 0 ≤ lam * absS := mul_nonneg hlam habs
    linarith

/-! ### Suite 4: Combined Switching+Adaptive Controller & Chattering Filter Invariance (`Eqs. 23, 26`) -/

theorem solution_combined_controller_and_filter_invariance :
    (∀ lam kc rho thetaM omegaN absS nrm : ℝ,
      eq23Bracket lam kc rho thetaM omegaN absS nrm =
        lam * absS + kc * (nrm - thetaM / 2) ^ 2 + (rho - (kc * thetaM ^ 2 / 4 + omegaN))) ∧
    -- Low-pass chattering filter `tau * z' = -z + sign(s)` (`Eq. 26`) preserves `[-1, 1]` boundary inwardness
    (∀ tau s : ℝ, 0 < tau →
      (-1 + signGe s) / tau ≤ 0 ∧ 0 ≤ (-(-1) + signGe s) / tau) := by
  refine ⟨fun lam kc rho thetaM omegaN absS nrm => by unfold eq23Bracket; ring, ?_⟩
  intro tau s htau
  unfold signGe
  split_ifs
  · constructor <;> [exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt htau);
      exact div_nonneg (by norm_num) (le_of_lt htau)]
  · constructor <;> [exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt htau);
      exact div_nonneg (by norm_num) (le_of_lt htau)]

/-! ### Suite 5: Verbatim Audit of `Eq. (25)` Negative Radicand & Unconditional Global Convergence (`PMC6591255.xml`) -/

theorem solution_verbatim_audit_eq25_negative_radicand :
    -- Whenever robust switching gain `rho > kc * thetaM^2 / 4 + omegaN`, printed Eq. (25) radicand is STRICTLY NEGATIVE
    -- AND the combined bracket Eq. (23) is ALREADY strictly positive globally for ALL `absS >= 0` and ALL `nrm`!
    (∀ lam kc rho thetaM omegaN absS nrm : ℝ,
      0 ≤ lam → 0 < kc → 0 ≤ absS →
      kc * thetaM ^ 2 / 4 + omegaN < rho →
      eq25Radicand kc rho thetaM omegaN < 0 ∧
      0 < eq23Bracket lam kc rho thetaM omegaN absS nrm) ∧
    -- Concrete witness (`kc = 1, thetaM = 2, omegaN = 1, rho = 5`): Eq. (25) prints `sqrt(-3)`, yet bracket >= 3 > 0
    (eq25Radicand 1 5 2 1 = -3 ∧
      ∀ lam absS nrm : ℝ, 0 ≤ lam → 0 ≤ absS → 3 ≤ eq23Bracket lam 1 5 2 1 absS nrm) := by
  refine ⟨?_, ⟨nonvacuous.2.2, ?_⟩⟩
  · intro lam kc rho thetaM omegaN absS nrm hlam hkc habs hrho
    constructor
    · unfold eq25Radicand
      exact div_neg_of_neg_of_pos (by linarith) hkc
    · rw [solution_combined_controller_and_filter_invariance.1]
      have h1 : 0 ≤ lam * absS := mul_nonneg hlam habs
      have h2 : 0 ≤ kc * (nrm - thetaM / 2) ^ 2 := mul_nonneg (le_of_lt hkc) (sq_nonneg _)
      linarith
  · intro lam absS nrm hlam habs
    rw [solution_combined_controller_and_filter_invariance.1]
    have h1 : 0 ≤ lam * absS := mul_nonneg hlam habs
    have h2 : 0 ≤ (nrm - 2 / 2) ^ 2 := sq_nonneg _
    nlinarith

end

end BioProblems.SlidingModeAbsenceSeizureControl
