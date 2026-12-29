import BioProblems.Statements.DcTMDLigandDissociationKinetics

/-!
# Formal Proofs for Multisecond Ligand Dissociation Dynamics from Atomistic Simulations (dcTMD)

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Wolf, Lickert, Bray, and Stock (2020, *Nature Communications* 11:2918, `PMC7286908.xml`).
-/

namespace BioProblems.DcTMDLigandDissociationKinetics

noncomputable section

/-! ### Suite 1: dcTMD Dissipation Correction & Second-Order Jarzynski Cumulant Bound (`Eq. 2`) -/

theorem solution_dctmd_dissipation_and_jarzynski_bound :
    (∀ meanW vc intGamma : ℝ, 0 ≤ vc → 0 ≤ intGamma →
      freeEnergyDcTMD meanW vc intGamma ≤ meanW) ∧
    (∀ meanW vc intGamma : ℝ,
      meanW - freeEnergyDcTMD meanW vc intGamma = vc * intGamma ∧
      freeEnergyDcTMD meanW 0 intGamma = meanW ∧
      freeEnergyDcTMD meanW vc 0 = meanW) ∧
    (∀ varW kBT : ℝ, 0 ≤ varW → 0 < kBT →
      0 ≤ cumulantDissipation varW kBT) ∧
    (∀ meanW vc intGamma varW kBT : ℝ, 0 < kBT →
      varW = 2 * kBT * (vc * intGamma) →
      freeEnergyDcTMD meanW vc intGamma = meanW - cumulantDissipation varW kBT) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro meanW vc intGamma hvc hg
    unfold freeEnergyDcTMD
    nlinarith
  · intro meanW vc intGamma
    unfold freeEnergyDcTMD
    refine ⟨by ring, by ring, by ring⟩
  · intro varW kBT hv hk
    unfold cumulantDissipation
    exact div_nonneg hv (by linarith)
  · intro meanW vc intGamma varW kBT hk hvar
    unfold freeEnergyDcTMD cumulantDissipation
    rw [hvar]
    have hne : (2 * kBT : ℝ) ≠ 0 := by linarith
    field_simp [hne]

/-! ### Suite 2: Fluctuation-Dissipation Thermal Noise Amplitude (`Eq. 1`) -/

theorem solution_fluctuation_dissipation_noise_variance :
    (∀ kBT gamma : ℝ, 0 ≤ kBT → 0 ≤ gamma →
      (langevinNoiseAmp kBT gamma) ^ 2 = 2 * kBT * gamma) ∧
    (∀ kBT gamma : ℝ, 0 < kBT → 0 < gamma →
      0 < langevinNoiseAmp kBT gamma) ∧
    (∀ kBT gamma : ℝ, 0 < kBT → 0 ≤ gamma →
      (langevinNoiseAmp kBT gamma = 0 ↔ gamma = 0)) ∧
    (∀ c kBT gamma : ℝ, 0 ≤ c → 0 ≤ kBT → 0 ≤ gamma →
      langevinNoiseAmp (c * kBT) gamma = Real.sqrt c * langevinNoiseAmp kBT gamma) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro kBT gamma hk hg
    unfold langevinNoiseAmp
    exact Real.sq_sqrt (by nlinarith)
  · intro kBT gamma hk hg
    unfold langevinNoiseAmp
    exact Real.sqrt_pos.mpr (by nlinarith)
  · intro kBT gamma hk hg
    unfold langevinNoiseAmp
    constructor
    · intro h
      have hsq : 2 * kBT * gamma = 0 := by
        have := congrArg (fun z : ℝ => z ^ 2) h
        rw [Real.sq_sqrt (by nlinarith)] at this
        simpa using this
      nlinarith
    · intro h
      rw [h]; simp
  · intro c kBT gamma hc hk hg
    unfold langevinNoiseAmp
    have hmul : 2 * (c * kBT) * gamma = c * (2 * kBT * gamma) := by ring
    rw [hmul, Real.sqrt_mul hc]

/-! ### Suite 3: Temperature-Scaled Rate Group Law & Exact Barrier Inversion (`Eq. 4`) -/

theorem solution_temperature_scaling_group_law :
    (∀ k1 dGdag beta1 : ℝ, tempScaledRate k1 dGdag beta1 beta1 = k1) ∧
    (∀ k1 dGdag beta1 beta2 beta3 : ℝ,
      tempScaledRate (tempScaledRate k1 dGdag beta1 beta2) dGdag beta2 beta3 =
        tempScaledRate k1 dGdag beta1 beta3) ∧
    (∀ k1 dGdag beta1 beta2 : ℝ,
      tempScaledRate (tempScaledRate k1 dGdag beta1 beta2) dGdag beta2 beta1 = k1) ∧
    (∀ k1 dGdag beta1 beta2 : ℝ, 0 < k1 →
      0 < tempScaledRate k1 dGdag beta1 beta2) ∧
    (∀ k1 dGdag beta1 beta2 : ℝ, 0 < k1 → beta1 ≠ beta2 →
      -Real.log (tempScaledRate k1 dGdag beta1 beta2 / k1) / (beta2 - beta1) = dGdag) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k1 dGdag beta1
    unfold tempScaledRate
    simp
  · intro k1 dGdag beta1 beta2 beta3
    unfold tempScaledRate
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  · intro k1 dGdag beta1 beta2
    unfold tempScaledRate
    rw [mul_assoc, ← Real.exp_add]
    have h0 : -dGdag * (beta2 - beta1) + -dGdag * (beta1 - beta2) = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  · intro k1 dGdag beta1 beta2 hk
    unfold tempScaledRate
    exact mul_pos hk (Real.exp_pos _)
  · intro k1 dGdag beta1 beta2 hk hne
    unfold tempScaledRate
    have hk0 : k1 ≠ 0 := ne_of_gt hk
    have hsub : beta2 - beta1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [mul_div_cancel_left₀ _ hk0, Real.log_exp]
    field_simp [hsub]

/-! ### Suite 4: Arrhenius Heating Monotonicity & van t Hoff Equilibrium Consistency (`Eq. 4`) -/

theorem solution_arrhenius_monotonicity_and_kd_scaling :
    (∀ k1 dGdag beta1 beta2 : ℝ, 0 < k1 → beta2 < beta1 →
      (k1 < tempScaledRate k1 dGdag beta1 beta2 ↔ 0 < dGdag)) ∧
    (∀ koff kon dGoff dGon beta1 beta2 : ℝ, 0 < kon →
      kineticKD (tempScaledRate koff dGoff beta1 beta2) (tempScaledRate kon dGon beta1 beta2) =
        kineticKD koff kon * Real.exp (-(dGoff - dGon) * (beta2 - beta1))) ∧
    (∀ koff kon dG beta1 beta2 : ℝ, 0 < kon →
      kineticKD (tempScaledRate koff dG beta1 beta2) (tempScaledRate kon dG beta1 beta2) =
        kineticKD koff kon) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k1 dGdag beta1 beta2 hk hlt
    unfold tempScaledRate
    have hpos : 0 < beta1 - beta2 := sub_pos.mpr hlt
    constructor
    · intro h
      have hexp : 1 < Real.exp (-dGdag * (beta2 - beta1)) := by nlinarith
      have harg : 0 < -dGdag * (beta2 - beta1) := Real.one_lt_exp_iff.mp hexp
      have heq : -dGdag * (beta2 - beta1) = dGdag * (beta1 - beta2) := by ring
      rw [heq] at harg
      nlinarith
    · intro hdG
      have harg : 0 < -dGdag * (beta2 - beta1) := by nlinarith
      have hexp : 1 < Real.exp (-dGdag * (beta2 - beta1)) := Real.one_lt_exp_iff.mpr harg
      nlinarith
  · intro koff kon dGoff dGon beta1 beta2 hkon
    unfold kineticKD tempScaledRate
    have hkon0 : kon ≠ 0 := ne_of_gt hkon
    have hexp0 : Real.exp (-dGon * (beta2 - beta1)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2; ring
  · intro koff kon dG beta1 beta2 hkon
    unfold kineticKD tempScaledRate
    rw [mul_div_mul_comm, div_self (ne_of_gt (Real.exp_pos _)), mul_one]

/-! ### Suite 5: Complete Table 1 Quantitative Audit & Rounding Verification (`PMC7286908.xml`) -/

theorem solution_table1_kinetics_and_rounding_audit :
    (table1ExactKD .naclLE = 3 / 2 ∧
      table1ExactKD .naclMD = 81 / 55 ∧
      table1ExactKD .trypsinLE = 90 / 29 ∧
      table1ExactKD .trypsinExp = 60 / 29 ∧
      table1ExactKD .hsp90LE = 16 / 9 ∧
      table1ExactKD .hsp90Exp = 85 / 12) ∧
    (∀ s : Table1System,
      |table1ExactKD s - (table1Data s).kdPrinted| < 5 / 100) ∧
    (table1ExactKD .naclLE = (table1Data .naclLE).kdPrinted ∧
      (table1Data .naclLE).kdPrinted = (table1Data .naclMD).kdPrinted ∧
      (table1Data .trypsinLE).koffMantissa / (table1Data .trypsinExp).koffMantissa = 9 / 20 ∧
      (table1Data .hsp90LE).koffMantissa / (table1Data .hsp90Exp).koffMantissa = 4 / 85) := by
  refine ⟨by unfold table1ExactKD kineticKD table1Data; norm_num, ?_,
    by unfold table1ExactKD kineticKD table1Data; norm_num⟩
  intro s
  cases s <;> unfold table1ExactKD kineticKD table1Data <;> norm_num

end

end BioProblems.DcTMDLigandDissociationKinetics
