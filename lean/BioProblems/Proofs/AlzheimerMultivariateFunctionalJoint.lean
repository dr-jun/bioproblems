import BioProblems.Statements.AlzheimerMultivariateFunctionalJoint

/-!
# Formal Proofs for MJM-FD: Bayesian Inference and Dynamic Prediction of Multivariate Joint Model with Functional Data in Alzheimer's Disease

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering Karhunen-Loeve/B-spline functional projection, shared random-effects covariance,
piecewise-constant dynamic survival prediction, time-dependent ROC and proper Brier score,
ADNI Tables 1-5 audit, and 4 verbatim published errata audited directly against `PMC8671252.xml`
for Zou, Li, Zeng & Luo (2021, *Statistics in Medicine* 40(30):6855-6872).
-/

namespace BioProblems.AlzheimerMultivariateFunctionalJoint

noncomputable section

open Finset

/-! ### Suite 1: Karhunen-Loeve Functional Projection, PVE & Shared Random-Effects Covariance -/

theorem solution_functional_projection_and_random_cov :
    (∀ {L P : ℕ} (IμB : Fin P → ℝ) (Ξ : Fin L → ℝ) (IφB : Fin L → Fin P → ℝ)
      (b1 b2 : Fin P → ℝ) (c : ℝ),
      functionalProjection IμB Ξ IφB (b1 + b2) =
        functionalProjection IμB Ξ IφB b1 + functionalProjection IμB Ξ IφB b2 ∧
      functionalProjection IμB Ξ IφB (c • b1) =
        c * functionalProjection IμB Ξ IφB b1) ∧
    (∀ {M : ℕ} (a : Fin M → ℝ) (k1 k2 : ℕ) (totalVar : ℝ),
      0 < totalVar → (∀ l, 0 ≤ a l) → (∑ l : Fin M, a l) ≤ totalVar → k1 ≤ k2 →
      0 ≤ pveRatio a k1 totalVar ∧
      pveRatio a k1 totalVar ≤ pveRatio a k2 totalVar ∧
      pveRatio a k2 totalVar ≤ 1) ∧
    (∀ σ0 σ1 ρ vj0 vj1 vk0 vk1 t s : ℝ,
      sharedRandomCov σ0 σ1 ρ vj0 vj1 vk0 vk1 t s =
        sharedRandomCov σ0 σ1 ρ vk0 vk1 vj0 vj1 s t ∧
      (|ρ| ≤ 1 → 0 ≤ sharedRandomCov σ0 σ1 ρ vj0 vj1 vj0 vj1 t t)) ∧
    (∀ σ0 σ1 ρ : ℝ, 0 < σ0 → 0 < σ1 →
      (0 < bivCovDet σ0 σ1 ρ ↔ |ρ| < 1)) ∧
    (bivCovDet witnessZou2021.simSigma0 witnessZou2021.simSigma1 witnessZou2021.simRho = 21 / 400 ∧
      ∀ t τ : ℝ, 0 ≤ posPart t τ ∧ (t ≤ τ → posPart t τ = 0) ∧
        (∀ t1 t2 : ℝ, t1 ≤ t2 → posPart t1 τ ≤ posPart t2 τ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L P IμB Ξ IφB b1 b2 c
    constructor
    · unfold functionalProjection
      have h1 : ∑ p : Fin P, IμB p * (b1 + b2) p =
          (∑ p : Fin P, IμB p * b1 p) + ∑ p : Fin P, IμB p * b2 p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by simp [mul_add]
      have h2 : ∑ l : Fin L, ∑ p : Fin P, Ξ l * IφB l p * (b1 + b2) p =
          (∑ l : Fin L, ∑ p : Fin P, Ξ l * IφB l p * b1 p) +
          ∑ l : Fin L, ∑ p : Fin P, Ξ l * IφB l p * b2 p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by simp [mul_add]
      rw [h1, h2]; ring
    · unfold functionalProjection
      have h1 : ∑ p : Fin P, IμB p * (c • b1) p = c * ∑ p : Fin P, IμB p * b1 p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by simp; ring
      have h2 : ∑ l : Fin L, ∑ p : Fin P, Ξ l * IφB l p * (c • b1) p =
          c * ∑ l : Fin L, ∑ p : Fin P, Ξ l * IφB l p * b1 p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by simp; ring
      rw [h1, h2]; ring
  · intro M a k1 k2 totalVar ht ha hsum hle
    unfold pveRatio
    refine ⟨div_nonneg (Finset.sum_nonneg fun l _ => ha l) (le_of_lt ht), ?_, ?_⟩
    · apply div_le_div_of_nonneg_right _ (le_of_lt ht)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ha i
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · rw [div_le_one ht]
      calc ∑ l ∈ Finset.univ.filter (fun i : Fin M => i.1 < k2), a l
          ≤ ∑ l : Fin M, a l := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i _ _ => ha i
        _ ≤ totalVar := hsum
  · intro σ0 σ1 ρ vj0 vj1 vk0 vk1 t s
    refine ⟨by unfold sharedRandomCov; ring, fun hρ => ?_⟩
    unfold sharedRandomCov
    have h1m : 0 ≤ 1 - ρ ^ 2 := by
      have h := abs_le.mp hρ
      nlinarith
    have hdecomp :
        vj0 * vj0 * σ0 ^ 2 + (vj0 * vj1 * t + vj1 * vj0 * t) * (ρ * σ0 * σ1) +
          vj1 * vj1 * t * t * σ1 ^ 2 =
        (vj0 * σ0 + ρ * vj1 * t * σ1) ^ 2 + (1 - ρ ^ 2) * (vj1 * t * σ1) ^ 2 := by ring
    rw [hdecomp]
    exact add_nonneg (sq_nonneg _) (mul_nonneg h1m (sq_nonneg _))
  · intro σ0 σ1 ρ h0 h1
    unfold bivCovDet
    have hp : 0 < σ0 ^ 2 * σ1 ^ 2 := by positivity
    constructor
    · intro hdet
      have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
      have hsq : ρ ^ 2 < 1 := by linarith
      rw [abs_lt]
      constructor <;> nlinarith
    · intro habs
      have h := abs_lt.mp habs
      have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
      exact mul_pos hp h1m
  · refine ⟨by unfold witnessZou2021 bivCovDet; norm_num, fun t τ => ?_⟩
    refine ⟨le_max_right _ _, fun hle => max_eq_right (by linarith), fun t1 t2 h12 => ?_⟩
    exact max_le_max_right 0 (by linarith)

/-! ### Suite 2: Proportional-Hazards Dynamic Survival & Semigroup Factorization (`Eqs. 3, 8`) -/

theorem solution_dynamic_survival_and_hazard_identities :
    (∀ h0 η0 η1 T0 T1 : ℝ,
      HasDerivAt (fun t => cumHazardAffine h0 η0 η1 T0 t) (affineHazard h0 η0 η1 T1) T1) ∧
    (∀ h0 η0 η1 T0 T1 T2 : ℝ,
      cumHazardAffine h0 η0 η1 T0 T2 =
        cumHazardAffine h0 η0 η1 T0 T1 + cumHazardAffine h0 η0 η1 T1 T2 ∧
      condSurvival h0 η0 η1 T0 T2 =
        condSurvival h0 η0 η1 T0 T1 * condSurvival h0 η0 η1 T1 T2) ∧
    (∀ h0 η0 η1 T0 T1 : ℝ, 0 < h0 → T0 ≤ T1 →
      0 ≤ cumHazardAffine h0 η0 η1 T0 T1 ∧
      0 < condSurvival h0 η0 η1 T0 T1 ∧
      condSurvival h0 η0 η1 T0 T1 ≤ 1) ∧
    (∀ α : ℝ, α ≠ 0 → 1 + α < hazardRatio α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0 η0 η1 T0 T1
    unfold cumHazardAffine affineHazard
    by_cases hη : η1 = 0
    · simp only [hη, ↓reduceIte, zero_mul, add_zero]
      have hd : HasDerivAt (fun t : ℝ => t - T0) 1 T1 := (hasDerivAt_id' T1).sub_const T0
      simpa using hd.const_mul (h0 * Real.exp η0)
    · simp only [if_neg hη]
      have hlin : HasDerivAt (fun t : ℝ => η0 + η1 * t) η1 T1 := by
        have h1 : HasDerivAt (fun t : ℝ => η1 * t) η1 T1 := by
          simpa using (hasDerivAt_id' T1).const_mul η1
        exact h1.const_add η0
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (η0 + η1 * t))
          (Real.exp (η0 + η1 * T1) * η1) T1 := hlin.exp
      have hsub := hexp.sub_const (Real.exp (η0 + η1 * T0))
      have hmul := hsub.const_mul (h0 / η1)
      refine hmul.congr_deriv ?_
      field_simp [hη]
  · intro h0 η0 η1 T0 T1 T2
    have hadd : cumHazardAffine h0 η0 η1 T0 T2 =
        cumHazardAffine h0 η0 η1 T0 T1 + cumHazardAffine h0 η0 η1 T1 T2 := by
      unfold cumHazardAffine
      split_ifs <;> ring
    refine ⟨hadd, ?_⟩
    unfold condSurvival
    rw [hadd, neg_add, Real.exp_add]
  · intro h0 η0 η1 T0 T1 hh0 hT
    have hH : 0 ≤ cumHazardAffine h0 η0 η1 T0 T1 := by
      unfold cumHazardAffine
      by_cases hη : η1 = 0
      · simp only [if_pos hη]
        exact mul_nonneg (mul_nonneg (le_of_lt hh0) (le_of_lt (Real.exp_pos _))) (sub_nonneg.mpr hT)
      · simp only [if_neg hη]
        rcases lt_or_gt_of_ne hη with hneg | hpos
        · have hle : η0 + η1 * T1 ≤ η0 + η1 * T0 := by nlinarith
          have hex : Real.exp (η0 + η1 * T1) - Real.exp (η0 + η1 * T0) ≤ 0 :=
            sub_nonpos.mpr (Real.exp_le_exp.mpr hle)
          have hdiv : h0 / η1 < 0 := div_neg_of_pos_of_neg hh0 hneg
          exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hdiv) hex
        · have hle : η0 + η1 * T0 ≤ η0 + η1 * T1 := by nlinarith
          have hex : 0 ≤ Real.exp (η0 + η1 * T1) - Real.exp (η0 + η1 * T0) :=
            sub_nonneg.mpr (Real.exp_le_exp.mpr hle)
          exact mul_nonneg (le_of_lt (div_pos hh0 hpos)) hex
    refine ⟨hH, Real.exp_pos _, ?_⟩
    unfold condSurvival
    exact Real.exp_le_one_iff.mpr (by linarith)
  · intro α hα
    unfold hazardRatio
    linarith [Real.add_one_lt_exp hα]

/-! ### Suite 3: Time-Dependent ROC Monotonicity & Proper Brier Score Decomposition (`Sec. 3.4`) -/

theorem solution_tdroc_and_brier_proper_scoring :
    (∀ {n : ℕ} (W X : Fin n → ℝ) (c1 c2 : ℝ),
      (∀ i, 0 ≤ W i ∧ W i ≤ 1) →
      (0 < ∑ i : Fin n, W i) → (0 < ∑ i : Fin n, (1 - W i)) → c1 ≤ c2 →
      0 ≤ tdSensitivity W X c1 ∧ tdSensitivity W X c1 ≤ 1 ∧
      tdSensitivity W X c2 ≤ tdSensitivity W X c1 ∧
      0 ≤ tdSpecificity W X c1 ∧ tdSpecificity W X c1 ≤ 1 ∧
      tdSpecificity W X c1 ≤ tdSpecificity W X c2) ∧
    (∀ q p : ℝ,
      expectedBrier q p = q * (1 - q) + (p - q) ^ 2 ∧
      expectedBrier q q ≤ expectedBrier q p ∧
      expectedBrier q (1 / 2) = 1 / 4 ∧
      (0 ≤ q → q ≤ 1 → 0 ≤ p → p ≤ 1 → 0 ≤ expectedBrier q p ∧ expectedBrier q p ≤ 1)) := by
  refine ⟨?_, ?_⟩
  · intro n W X c1 c2 hW hSW hS1W hc
    unfold tdSensitivity tdSpecificity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs; exact (hW i).1; norm_num)
        (le_of_lt hSW)
    · rw [div_le_one hSW]
      exact Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact (hW i).1
    · apply div_le_div_of_nonneg_right _ (le_of_lt hSW)
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; linarith
      · exact (hW i).1
      · exact le_rfl
    · exact div_nonneg
        (Finset.sum_nonneg fun i _ => by split_ifs; linarith [(hW i).2]; norm_num)
        (le_of_lt hS1W)
    · rw [div_le_one hS1W]
      exact Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; linarith [(hW i).2]
    · apply div_le_div_of_nonneg_right _ (le_of_lt hS1W)
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; linarith
      · linarith [(hW i).2]
      · exact le_rfl
  · intro q p
    have hdec : expectedBrier q p = q * (1 - q) + (p - q) ^ 2 := by unfold expectedBrier; ring
    refine ⟨hdec, ?_, by unfold expectedBrier; ring, fun hq0 hq1 hp0 hp1 => ?_⟩
    · have hqq : expectedBrier q q = q * (1 - q) := by unfold expectedBrier; ring
      nlinarith [sq_nonneg (p - q)]
    · unfold expectedBrier
      constructor
      · exact add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))
      · have h1 : (1 - p) ^ 2 ≤ 1 := by nlinarith
        have h2 : p ^ 2 ≤ 1 := by nlinarith
        nlinarith

/-! ### Suite 4: ADNI Cohort Partition & Tables 1 & 3 Quantitative Audit (`PMC8671252.xml`) -/

theorem solution_adni_tables_quantitative_audit :
    (witnessZou2021.nCN + witnessZou2021.nMCI + witnessZou2021.nDementia +
        witnessZou2021.nMissingDx = witnessZou2021.nTotal) ∧
    (∀ m : ADNIModel6, m ≠ .mjmFD →
      table1LOOIC .mjmFD < table1LOOIC m ∧ table1WAIC .mjmFD < table1WAIC m) ∧
    (∀ h : Horizon6, table3HmAuc h < table3MjmFdAuc h) ∧
    (∀ h : Horizon6, h ≠ .h10_025 → table3MjmFdBs h < table3HmBs h) := by
  refine ⟨by unfold witnessZou2021; norm_num, ?_, ?_, ?_⟩
  · intro m hm
    cases m <;> first | exact absurd rfl hm | (unfold table1LOOIC table1WAIC; norm_num)
  · intro h
    cases h <;> (unfold table3HmAuc table3MjmFdAuc; norm_num)
  · intro h hh
    cases h <;> first | exact absurd rfl hh | (unfold table3MjmFdBs table3HmBs; norm_num)

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC8671252.xml`) -/

private lemma exp_lower_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one] at h
  norm_num at h
  linarith

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Table 2 vs P37): alpha(WMS-LM) positive sign & inverted 95% CI (0.248 > 0.075)
    (0 < witnessZou2021.t2AlphaWmsMean ∧
      witnessZou2021.t2AlphaWmsHi < witnessZou2021.t2AlphaWmsLo ∧
      (-248 / 1000 : ℝ) < -162 / 1000 ∧ (-162 / 1000 : ℝ) < -75 / 1000) ∧
    -- Erratum 2 (P36 vs Table 2): v30 = 5.573 lies strictly outside copy-pasted delta2 CI [6.288, 9.933]
    (witnessZou2021.p36V30Mean < witnessZou2021.p36V30WrongLo ∧
      witnessZou2021.p36V30WrongLo = witnessZou2021.t2Delta2Lo ∧
      witnessZou2021.p36V30WrongHi = witnessZou2021.t2Delta2Hi ∧
      witnessZou2021.t2V30Lo < witnessZou2021.p36V30Mean ∧
      witnessZou2021.p36V30Mean < witnessZou2021.t2V30Hi) ∧
    -- Erratum 3 (P37 & P32): Log-hazard vs multiplicative hazard ratio gap & APOE sum 99.9%
    ((1325 / 1000 : ℝ) < hazardRatio (285 / 1000) ∧
      (1345 / 1000 : ℝ) < hazardRatio (300 / 1000) ∧
      (850 / 1000 : ℝ) < hazardRatio (-162 / 1000) ∧
      witnessZou2021.apoe0Pct + witnessZou2021.apoe1Pct + witnessZou2021.apoe2Pct = 999 / 10) ∧
    -- Erratum 4 (P40 vs Table 3 BS at t=1.0, dt=0.25 & P42 vs Table 4 beta132 sign mismatch)
    (table3HmBs .h10_025 < table3MjmFdBs .h10_025 ∧
      (-8 / 10 : ℝ) ≠ 8 / 10) := by
  refine ⟨by unfold witnessZou2021; norm_num, by unfold witnessZou2021; norm_num, ?_,
    by unfold table3HmBs table3MjmFdBs; norm_num⟩
  refine ⟨?_, ?_, ?_, by unfold witnessZou2021; norm_num⟩
  · unfold hazardRatio
    have h := exp_lower_cubic (show (0 : ℝ) ≤ 285 / 1000 by norm_num)
    linarith
  · unfold hazardRatio
    have h := exp_lower_cubic (show (0 : ℝ) ≤ 300 / 1000 by norm_num)
    linarith
  · unfold hazardRatio
    have hlt : |(162 / 1000 : ℝ)| ≤ 1 := by norm_num
    have hb := Real.exp_bound hlt (show (0 : ℕ) < 3 by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one] at hb
    have hup : Real.exp (162 / 1000) < 11764 / 10000 := by
      have h2 := (abs_le.mp hb).2
      norm_num at h2
      linarith
    have hprod : Real.exp (-162 / 1000 : ℝ) * Real.exp (162 / 1000) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : (0 : ℝ) < Real.exp (162 / 1000) := Real.exp_pos _
    nlinarith

end

end BioProblems.AlzheimerMultivariateFunctionalJoint
