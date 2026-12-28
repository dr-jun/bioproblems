import BioProblems.Statements.GPCRBivalentLigandAllostery
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Formal Proofs for Bivalent Ligand Modulation of the `A2AR-D2R` GPCR Oligomer

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering Hamelberg dual-boost aMD barrier flattening & unweighted-PMF attenuation bias,
Dynamic Cross-Correlation (`DCC`) Cauchy-Schwarz / symmetry / `O(3)` invariance, PSN allosteric
communication metric, Page-Jencks bivalent cooperativity & MD accounting, and 4 verbatim published
errata audited directly against `PMC8861583.xml` for Mansoor et al. (2022, *CSBJ* 20:925-936).
-/

namespace BioProblems.GPCRBivalentLigandAllostery

noncomputable section

open Finset

/-! ### Suite 1: Dual-Boost aMD Potential, Barrier Flattening & Unweighted-PMF Attenuation (`Eqs. 1-4`) -/

theorem solution_amd_dual_boost_and_barrier_flattening :
    (∀ E α V : ℝ, 0 < α → V < E →
      0 < amdBoost E α V ∧
      amdBoost E α V < E - V ∧
      amdModPot E α V < E ∧
      HasDerivAt (amdModPot E α) ((α / (α + (E - V))) ^ 2) V ∧
      0 < (α / (α + (E - V))) ^ 2 ∧ (α / (α + (E - V))) ^ 2 < 1) ∧
    (∀ E α V1 V2 : ℝ, 0 < α → V1 < V2 → V2 < E →
      amdModPot E α V2 - amdModPot E α V1 =
        (V2 - V1) * (α ^ 2 / ((α + (E - V1)) * (α + (E - V2)))) ∧
      0 < amdModPot E α V2 - amdModPot E α V1 ∧
      amdModPot E α V2 - amdModPot E α V1 < V2 - V1) ∧
    (∀ Vavg lam : ℝ, Vavg ≠ 0 → lam ≠ 0 →
      amdDihedAlpha Vavg lam / (amdDihedThreshold Vavg lam - Vavg) = 1 / 5) ∧
    (∀ Vavg N : ℝ, 0 < N →
      amdTotalThreshold Vavg N - Vavg = amdTotalAlpha N ∧
      amdBoost (amdTotalThreshold Vavg N) (amdTotalAlpha N) Vavg = (1 / 10) * N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E α V hα hVE
    have hu : 0 < E - V := by linarith
    have hden : 0 < α + (E - V) := by linarith
    have hden_ne : α + (E - V) ≠ 0 := ne_of_gt hden
    have hboost_pos : 0 < amdBoost E α V := by unfold amdBoost; positivity
    have hboost_lt : amdBoost E α V < E - V := by
      unfold amdBoost
      rw [div_lt_iff₀ hden]
      nlinarith
    have hderiv : HasDerivAt (amdModPot E α) ((α / (α + (E - V))) ^ 2) V := by
      have hsub : HasDerivAt (fun x : ℝ => E - x) (-1) V := by
        simpa using (HasDerivAt.fun_sub (hasDerivAt_const V E) (hasDerivAt_id' V))
      have hnum : HasDerivAt (fun x : ℝ => (E - x) ^ 2) (2 * (E - V) * (-1)) V := by
        simpa using hsub.fun_pow 2
      have hden_d : HasDerivAt (fun x : ℝ => α + (E - x)) (-1) V :=
        hsub.const_add α
      have hq : HasDerivAt (fun x : ℝ => (E - x) ^ 2 / (α + (E - x)))
          ((2 * (E - V) * (-1) * (α + (E - V)) - (E - V) ^ 2 * (-1)) / (α + (E - V)) ^ 2) V :=
        HasDerivAt.fun_div hnum hden_d hden_ne
      have hsum : HasDerivAt (fun x : ℝ => x + (E - x) ^ 2 / (α + (E - x)))
          (1 + (2 * (E - V) * (-1) * (α + (E - V)) - (E - V) ^ 2 * (-1)) / (α + (E - V)) ^ 2) V :=
        HasDerivAt.fun_add (hasDerivAt_id' V) hq
      refine hsum.congr_deriv ?_
      field_simp [hden_ne]
      ring
    have hrat_lt : α / (α + (E - V)) < 1 := (div_lt_one hden).mpr (by linarith)
    have hrat_pos : 0 < α / (α + (E - V)) := div_pos hα hden
    refine ⟨hboost_pos, hboost_lt, by unfold amdModPot; linarith, hderiv,
      sq_pos_of_pos hrat_pos, by nlinarith⟩
  · intro E α V1 V2 hα h12 h2E
    have hu1 : 0 < E - V1 := by linarith
    have hu2 : 0 < E - V2 := by linarith
    have hd1 : 0 < α + (E - V1) := by linarith
    have hd2 : 0 < α + (E - V2) := by linarith
    have heq : amdModPot E α V2 - amdModPot E α V1 =
        (V2 - V1) * (α ^ 2 / ((α + (E - V1)) * (α + (E - V2)))) := by
      unfold amdModPot amdBoost
      field_simp [ne_of_gt hd1, ne_of_gt hd2]
      ring
    have hfac_pos : 0 < α ^ 2 / ((α + (E - V1)) * (α + (E - V2))) := by positivity
    have hfac_lt : α ^ 2 / ((α + (E - V1)) * (α + (E - V2))) < 1 := by
      rw [div_lt_one (mul_pos hd1 hd2)]
      nlinarith
    refine ⟨heq, by rw [heq]; exact mul_pos (by linarith) hfac_pos, ?_⟩
    rw [heq]
    nlinarith
  · intro Vavg lam hV hlam
    unfold amdDihedAlpha amdDihedThreshold
    have hne : lam * Vavg ≠ 0 := mul_ne_zero hlam hV
    have hsub : Vavg + lam * Vavg - Vavg = lam * Vavg := by ring
    rw [hsub]
    field_simp [hne]
  · intro Vavg N hN
    unfold amdTotalThreshold amdTotalAlpha amdBoost
    refine ⟨by ring, ?_⟩
    have hne : N ≠ 0 := ne_of_gt hN
    have h1 : Vavg + 2 / 10 * N - Vavg = 2 / 10 * N := by ring
    rw [h1]
    field_simp [hne]
    ring

/-! ### Suite 2: Dynamic Cross-Correlation (`DCC`, `Eq. 5`) Cauchy-Schwarz & `O(3)` Invariance -/

private lemma dispCov_quad_expand {T : ℕ} (rI rJ : Fin T → Fin 3 → ℝ) (c : ℝ) :
    dispMSQ (fun t k => rI t k + c * rJ t k) =
      dispMSQ rI + 2 * c * dispCov rI rJ + c ^ 2 * dispMSQ rJ := by
  unfold dispMSQ dispCov
  have hsum :
      ∑ t : Fin T, ∑ k : Fin 3, (rI t k + c * rJ t k) * (rI t k + c * rJ t k) =
      (∑ t : Fin T, ∑ k : Fin 3, rI t k * rI t k) +
        2 * c * (∑ t : Fin T, ∑ k : Fin 3, rI t k * rJ t k) +
        c ^ 2 * (∑ t : Fin T, ∑ k : Fin 3, rJ t k * rJ t k) := by
    have hpt : ∀ t : Fin T, ∀ k : Fin 3,
        (rI t k + c * rJ t k) * (rI t k + c * rJ t k) =
          rI t k * rI t k + 2 * c * (rI t k * rJ t k) + c ^ 2 * (rJ t k * rJ t k) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]; ring

theorem solution_dcc_cauchy_schwarz_and_e3_invariance :
    (∀ {T : ℕ} (rI rJ : Fin T → Fin 3 → ℝ),
      dispCov rI rJ = dispCov rJ rI ∧ dccCoeff rI rJ = dccCoeff rJ rI) ∧
    (∀ {T : ℕ} (rI : Fin T → Fin 3 → ℝ), 0 < dispMSQ rI → dccCoeff rI rI = 1) ∧
    (∀ {T : ℕ} (rI rJ : Fin T → Fin 3 → ℝ), 0 < T → 0 < dispMSQ rI → 0 < dispMSQ rJ →
      |dccCoeff rI rJ| ≤ 1) ∧
    (∀ {T : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (rI rJ : Fin T → Fin 3 → ℝ),
      R.transpose * R = 1 →
      dispCov (fun t => R.mulVec (rI t)) (fun t => R.mulVec (rJ t)) = dispCov rI rJ ∧
      dccCoeff (fun t => R.mulVec (rI t)) (fun t => R.mulVec (rJ t)) = dccCoeff rI rJ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T rI rJ
    have hcov : dispCov rI rJ = dispCov rJ rI := by
      unfold dispCov
      congr 1
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine ⟨hcov, ?_⟩
    unfold dccCoeff
    rw [hcov, mul_comm (Real.sqrt (dispMSQ rI))]
  · intro T rI hpos
    unfold dccCoeff
    rw [← Real.sqrt_mul (le_of_lt hpos), Real.sqrt_mul_self (le_of_lt hpos)]
    exact div_self (ne_of_gt hpos)
  · intro T rI rJ hT hI hJ
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hnn : ∀ c : ℝ, 0 ≤ dispMSQ rI + 2 * c * dispCov rI rJ + c ^ 2 * dispMSQ rJ := fun c => by
      rw [← dispCov_quad_expand]
      unfold dispMSQ dispCov
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
        Finset.sum_nonneg fun k _ => mul_self_nonneg _)
    have hmin := hnn (-(dispCov rI rJ) / dispMSQ rJ)
    have hJne : dispMSQ rJ ≠ 0 := ne_of_gt hJ
    have hident : dispMSQ rI + 2 * (-(dispCov rI rJ) / dispMSQ rJ) * dispCov rI rJ +
        (-(dispCov rI rJ) / dispMSQ rJ) ^ 2 * dispMSQ rJ =
        (dispMSQ rI * dispMSQ rJ - (dispCov rI rJ) ^ 2) / dispMSQ rJ := by
      field_simp [hJne]; ring
    rw [hident, div_nonneg_iff] at hmin
    have hcs : (dispCov rI rJ) ^ 2 ≤ dispMSQ rI * dispMSQ rJ := by
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hden_pos : 0 < Real.sqrt (dispMSQ rI) * Real.sqrt (dispMSQ rJ) :=
      mul_pos (Real.sqrt_pos.mpr hI) (Real.sqrt_pos.mpr hJ)
    unfold dccCoeff
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : (Real.sqrt (dispMSQ rI) * Real.sqrt (dispMSQ rJ)) ^ 2 = dispMSQ rI * dispMSQ rJ := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hI), Real.sq_sqrt (le_of_lt hJ)]
    have habs_sq : |dispCov rI rJ| ^ 2 ≤ (Real.sqrt (dispMSQ rI) * Real.sqrt (dispMSQ rJ)) ^ 2 := by
      rw [sq_abs, hsq]; exact hcs
    nlinarith [abs_nonneg (dispCov rI rJ)]
  · intro T R rI rJ hR
    have hdot : ∀ u v : Fin 3 → ℝ,
        ∑ k : Fin 3, R.mulVec u k * R.mulVec v k = ∑ k : Fin 3, u k * v k := fun u v => by
      change dotProduct (R.mulVec u) (R.mulVec v) = dotProduct u v
      have hvt : Matrix.vecMul (R.mulVec u) R = R.transpose.mulVec (R.mulVec u) := by
        simpa [Matrix.transpose_transpose] using (Matrix.vecMul_transpose R.transpose (R.mulVec u))
      calc dotProduct (R.mulVec u) (R.mulVec v)
          = dotProduct (Matrix.vecMul (R.mulVec u) R) v := Matrix.dotProduct_mulVec _ R v
        _ = dotProduct (R.transpose.mulVec (R.mulVec u)) v := by rw [hvt]
        _ = dotProduct ((R.transpose * R).mulVec u) v := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct u v := by rw [hR, Matrix.one_mulVec]
    have hcov : dispCov (fun t => R.mulVec (rI t)) (fun t => R.mulVec (rJ t)) = dispCov rI rJ := by
      unfold dispCov
      congr 1
      exact Finset.sum_congr rfl fun t _ => hdot (rI t) (rJ t)
    have hmsqI : dispMSQ (fun t => R.mulVec (rI t)) = dispMSQ rI := by
      unfold dispMSQ dispCov
      congr 1
      exact Finset.sum_congr rfl fun t _ => hdot (rI t) (rI t)
    have hmsqJ : dispMSQ (fun t => R.mulVec (rJ t)) = dispMSQ rJ := by
      unfold dispMSQ dispCov
      congr 1
      exact Finset.sum_congr rfl fun t _ => hdot (rJ t) (rJ t)
    refine ⟨hcov, ?_⟩
    unfold dccCoeff
    rw [hcov, hmsqI, hmsqJ]

/-! ### Suite 3: Allosteric PSN Edge Metric & Multiplicative-to-Additive Path Equivalence (`P13`) -/

theorem solution_psn_allosteric_metric_and_path_additivity :
    (∀ c : ℝ, 0 < |c| → |c| ≤ 1 →
      0 ≤ psnEdgeLength c ∧ (psnEdgeLength c = 0 ↔ |c| = 1)) ∧
    (∀ c1 c2 : ℝ, 0 < |c1| → |c1| < |c2| → psnEdgeLength c2 < psnEdgeLength c1) ∧
    (∀ c1 c2 : ℝ, c1 ≠ 0 → c2 ≠ 0 →
      psnEdgeLength (c1 * c2) = psnEdgeLength c1 + psnEdgeLength c2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc0 hc1
    unfold psnEdgeLength
    refine ⟨by linarith [Real.log_nonpos (le_of_lt hc0) hc1], ?_⟩
    constructor
    · intro h0
      have hl : Real.log |c| = 0 := by linarith
      rcases Real.log_eq_zero.mp hl with h | h | h
      · linarith
      · exact h
      · linarith
    · intro h1; rw [h1, Real.log_one, neg_zero]
  · intro c1 c2 hc1 hlt
    unfold psnEdgeLength
    linarith [Real.log_lt_log hc1 hlt]
  · intro c1 c2 h1 h2
    unfold psnEdgeLength
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)]
    ring

/-! ### Suite 4: Page-Jencks Bivalent Chelate Cooperativity & MD Protocol Accounting (`P7-P18`) -/

theorem solution_bivalent_chelate_cooperativity_and_accounting :
    (∀ KD1 KD2 Ceff : ℝ, 0 < KD1 → 0 < KD2 → 0 < Ceff →
      (bivalentKD KD1 KD2 Ceff < KD1 ↔ KD2 < Ceff) ∧
      (bivalentKD KD1 KD2 Ceff < min KD1 KD2 ↔ max KD1 KD2 < Ceff)) ∧
    (witnessMansoor2022.heatNs * 10 ^ 6 / witnessMansoor2022.dtFs = 500000 ∧
      witnessMansoor2022.nvtNs * 10 ^ 6 / witnessMansoor2022.dtFs = 25000000 ∧
      witnessMansoor2022.cmdNs * 10 ^ 6 / witnessMansoor2022.dtFs = 250000000 ∧
      witnessMansoor2022.amdNs * 10 ^ 6 / witnessMansoor2022.dtFs = 500000000 ∧
      witnessMansoor2022.cholPct + witnessMansoor2022.smPct = 100 ∧
      witnessMansoor2022.beelineAng < witnessMansoor2022.minStableAng ∧
      witnessMansoor2022.minStableAng < witnessMansoor2022.optLinkerAng) := by
  refine ⟨?_, by unfold witnessMansoor2022; norm_num⟩
  intro KD1 KD2 Ceff h1 h2 hC
  unfold bivalentKD
  have hiff1 : KD1 * KD2 / Ceff < KD1 ↔ KD2 < Ceff := by
    rw [div_lt_iff₀ hC]
    constructor <;> intro h <;> nlinarith
  have hiff2 : KD1 * KD2 / Ceff < KD2 ↔ KD1 < Ceff := by
    rw [div_lt_iff₀ hC]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff1, ?_⟩
  rw [lt_min_iff, max_lt_iff, hiff1, hiff2, and_comm]

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC8861583.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Eqs. 1-2): Positivity trap V_dihed_avg > 0 required for valid boost & alpha > 0
    ((∀ Vavg : ℝ, (Vavg < amdDihedThreshold Vavg (3 / 10) ↔ 0 < Vavg) ∧
        (0 < amdDihedAlpha Vavg (3 / 10) ↔ 0 < Vavg)) ∧
      amdDihedThreshold (-100) (3 / 10) < -100 ∧
      amdDihedAlpha (-100) (3 / 10) = -6 ∧
      amdDihedAlpha (-100) (3 / 10) + (amdDihedThreshold (-100) (3 / 10) - (-136)) = 0) ∧
    -- Erratum 2 (P10): Unweighted aMD strictly attenuates free-energy barriers (witness: 5/3 < 10)
    (amdBoost (amdTotalThreshold 0 witnessMansoor2022.nAtoms)
        (amdTotalAlpha witnessMansoor2022.nAtoms) 0 = 50000 ∧
      amdModPot 20 10 10 - amdModPot 20 10 0 = 5 / 3 ∧
      (5 / 3 : ℝ) < 10 - 0) ∧
    -- Erratum 3 (P12): Open-interval (0, 1) and (-1, 0) omit exact self/anti-parallel endpoints +-1
    ((∀ {T : ℕ} (r : Fin T → Fin 3 → ℝ), 0 < dispMSQ r →
        dccCoeff r r = 1 ∧ dccCoeff r (fun t k => -r t k) = -1)) ∧
    -- Erratum 4 (P4-P27): Corrupted 5-char PDB IDs (5 != 4), Thr68 BW index mismatch (2.66 != 2.56)
    ((5 : ℕ) ≠ 4 ∧ (266 / 100 : ℝ) ≠ 256 / 100) := by
  refine ⟨⟨fun Vavg => by unfold amdDihedThreshold amdDihedAlpha; constructor <;> constructor <;> intro h <;> linarith,
    by unfold amdDihedThreshold; norm_num, by unfold amdDihedAlpha; norm_num,
    by unfold amdDihedThreshold amdDihedAlpha; norm_num⟩,
    by unfold witnessMansoor2022 amdModPot amdTotalThreshold amdTotalAlpha amdBoost; norm_num,
    ?_, by norm_num⟩
  intro T r hpos
  have h1 : dccCoeff r r = 1 := solution_dcc_cauchy_schwarz_and_e3_invariance.2.1 r hpos
  have hneg_cov : dispCov r (fun t k => -r t k) = -dispMSQ r := by
    unfold dispMSQ dispCov
    have hsum : ∑ t : Fin T, ∑ k : Fin 3, r t k * -r t k =
        -(∑ t : Fin T, ∑ k : Fin 3, r t k * r t k) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hsum]; ring
  have hneg_msq : dispMSQ (fun t k => -r t k) = dispMSQ r := by
    unfold dispMSQ dispCov
    congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  refine ⟨h1, ?_⟩
  unfold dccCoeff
  rw [hneg_cov, hneg_msq, ← Real.sqrt_mul (le_of_lt hpos), Real.sqrt_mul_self (le_of_lt hpos),
    neg_div, div_self (ne_of_gt hpos)]

end

end BioProblems.GPCRBivalentLigandAllostery
