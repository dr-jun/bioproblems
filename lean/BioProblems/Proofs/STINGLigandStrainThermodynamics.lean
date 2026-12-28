import BioProblems.Statements.STINGLigandStrainThermodynamics

/-!
# Formal Proofs for Ligand Strain and Conformational Complexity in Cyclic Dinucleotide Binding to STING

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering ITC binding thermodynamics & proton linkage, Boltzmann conformational entropy & 3-step
Hess cycle, enthalpy-entropy compensation & omitted complex-entropy bounds, complete Tables 1-3
and DSF audit, and 4 verbatim published errata audited directly against `PMC8251555.xml` for
Smola et al. (2021, *Angew. Chem. Int. Ed.* 60(18):10172-10178).
-/

namespace BioProblems.STINGLigandStrainThermodynamics

noncomputable section

open Finset

/-! ### Suite 1: ITC Binding Thermodynamics, `K_a`-`K_D` Duality & Proton Linkage (`Table 1`) -/

theorem solution_itc_thermodynamics_and_proton_linkage :
    (∀ RT Ka KD : ℝ, 0 < Ka → Ka * KD = 1 →
      deltaGFromKa RT Ka = deltaGFromKD RT KD) ∧
    (∀ RT KDnat KDdif : ℝ, 0 < RT → 0 < KDnat → 0 < KDdif →
      doubleDiff (deltaGFromKD RT KDnat) (deltaGFromKD RT KDdif) = RT * Real.log (KDnat / KDdif) ∧
      (0 < doubleDiff (deltaGFromKD RT KDnat) (deltaGFromKD RT KDdif) ↔ KDdif < KDnat)) ∧
    (∀ dHbind dHion1 dHion2 : ℝ,
      observedEnthalpy dHbind 0 dHion1 = dHbind ∧
      observedEnthalpy dHbind 0 dHion1 = observedEnthalpy dHbind 0 dHion2) ∧
    (∀ l : ITCLigand4, l ≠ .f2cdiGMP → gibbsSum (table1Data l).dH (table1Data l).negTdS = (table1Data l).dG) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro RT Ka KD hKa hmul
    have hKD : KD = Ka⁻¹ := by
      have hne : Ka ≠ 0 := ne_of_gt hKa
      field_simp [hne]; linarith
    unfold deltaGFromKa deltaGFromKD
    rw [hKD, Real.log_inv]
    ring
  · intro RT KDnat KDdif hRT h1 h2
    have heq : doubleDiff (deltaGFromKD RT KDnat) (deltaGFromKD RT KDdif) =
        RT * Real.log (KDnat / KDdif) := by
      unfold doubleDiff deltaGFromKD
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    constructor
    · intro hpos
      have hl : 0 < Real.log (KDnat / KDdif) := by nlinarith
      have hgt1 : 1 < KDnat / KDdif := (Real.log_pos_iff (by positivity)).mp hl
      exact (one_lt_div h2).mp hgt1
    · intro hlt
      have hgt1 : 1 < KDnat / KDdif := (one_lt_div h2).mpr hlt
      exact mul_pos hRT (Real.log_pos hgt1)
  · intro dHbind dHion1 dHion2
    unfold observedEnthalpy; simp
  · intro l hl
    cases l <;> first | exact absurd rfl hl | (unfold gibbsSum table1Data; norm_num)

/-! ### Suite 2: Boltzmann Conformational Entropy & Three-Step Strain Cycle (`Fig. 6`, `Eq. 1`) -/

theorem solution_boltzmann_conf_entropy_and_strain_cycle :
    (∀ {M : ℕ} (RT : ℝ) (dE : Fin M → ℝ) (i0 : Fin M),
      0 < RT → (∀ i, 0 ≤ dE i) → dE i0 = 0 →
      1 ≤ relPartition RT dE ∧ relPartition RT dE ≤ (M : ℝ) ∧
      0 ≤ confRestrictCost RT dE ∧ confRestrictCost RT dE ≤ RT * Real.log (M : ℝ)) ∧
    (∀ {M : ℕ} (R : ℝ) (p : Fin M → ℝ),
      0 < R → (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      0 ≤ gibbsEntropy R p) ∧
    (∀ {M : ℕ} (R : ℝ) (i0 : Fin M),
      gibbsEntropy R (fun i => if i = i0 then 1 else 0) = 0) ∧
    (∀ gc1 gs1 gi1 ts1 gc2 gs2 gi2 ts2 : ℝ,
      doubleDiff (cycleBindDG gc1 gs1 gi1 ts1) (cycleBindDG gc2 gs2 gi2 ts2) =
        doubleDiff gc1 gc2 + doubleDiff gs1 gs2 + doubleDiff gi1 gi2 + doubleDiff ts1 ts2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M RT dE i0 hRT hdE h0
    have hZ_lo : 1 ≤ relPartition RT dE := by
      unfold relPartition
      have hmem := Finset.single_le_sum (f := fun i : Fin M => Real.exp (-(dE i) / RT))
        (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i0)
      rw [h0, neg_zero, zero_div, Real.exp_zero] at hmem
      exact hmem
    have hZ_hi : relPartition RT dE ≤ (M : ℝ) := by
      unfold relPartition
      calc ∑ i : Fin M, Real.exp (-(dE i) / RT)
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hdE i)) (le_of_lt hRT))
        _ = (M : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hZ_pos : 0 < relPartition RT dE := by linarith
    refine ⟨hZ_lo, hZ_hi, ?_, ?_⟩
    · unfold confRestrictCost
      exact mul_nonneg (le_of_lt hRT) (Real.log_nonneg hZ_lo)
    · unfold confRestrictCost
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hZ_pos hZ_hi) (le_of_lt hRT)
  · intro M R p hR hp
    unfold gibbsEntropy
    have hsum_le : ∑ i : Fin M, p i * Real.log (p i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases h0 : p i = 0
      · rw [h0, zero_mul]
      · have hpos : 0 < p i := lt_of_le_of_ne (hp i).1 (Ne.symm h0)
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (Real.log_nonpos (le_of_lt hpos) (hp i).2)
    nlinarith
  · intro M R i0
    unfold gibbsEntropy
    have hsum : ∑ i : Fin M, (if i = i0 then (1 : ℝ) else 0) *
        Real.log (if i = i0 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs <;> simp
    rw [hsum, mul_zero]
  · intro gc1 gs1 gi1 ts1 gc2 gs2 gi2 ts2
    unfold doubleDiff cycleBindDG; ring

/-! ### Suite 3: Enthalpy-Entropy Compensation & Omitted Complex-Entropy Lower Bounds (`Tables 1-3`) -/

theorem solution_enthalpy_entropy_compensation_and_omitted_entropy :
    (∀ dH1 s1 dH2 s2 : ℝ,
      (0 < doubleDiff (gibbsSum dH1 s1) (gibbsSum dH2 s2) ↔
        -(doubleDiff dH1 dH2) < doubleDiff s1 s2)) ∧
    (let ddG_exp_GA := doubleDiff (table1Data .cGAMP).dG (table1Data .f2cGAMP).dG
     let ddG_conf_GA := doubleDiff (table2Data .cGAMP).negTdSConf (table2Data .f2cGAMP).negTdSConf
     let ddG_strain_GA := doubleDiff (table2Data .cGAMP).dGStrain (table2Data .f2cGAMP).dGStrain
     let ddG_int_GA := (table3Data .cGAMP).ddGInt
     let ddG_exp_GG := doubleDiff (table1Data .cdiGMP).dG (table1Data .f2cdiGMP).dG
     let ddG_conf_GG := doubleDiff (table2Data .cdiGMP).negTdSConf (table2Data .f2cdiGMP).negTdSConf
     let ddG_strain_GG := doubleDiff (table2Data .cdiGMP).dGStrain (table2Data .f2cdiGMP).dGStrain
     let ddG_int_GG := (table3Data .cdiGMP).ddGInt
     ddG_exp_GA - (ddG_conf_GA + ddG_strain_GA + ddG_int_GA) = 86 / 10 ∧
     ddG_exp_GG - (ddG_conf_GG + ddG_strain_GG + ddG_int_GG) = 29 / 10) := by
  refine ⟨fun dH1 s1 dH2 s2 => ?_, ?_⟩
  · unfold doubleDiff gibbsSum
    constructor <;> intro h <;> linarith
  · dsimp only
    unfold doubleDiff table1Data table2Data table3Data
    norm_num

/-! ### Suite 4: Complete Tables 1-3 & DSF Stabilization Quantitative Audit (`PMC8251555.xml`) -/

theorem solution_tables1_to_3_and_dsf_quantitative_audit :
    (doubleDiff (table1Data .cGAMP).dH (table1Data .f2cGAMP).dH = -88 / 10 ∧
      doubleDiff (table1Data .cGAMP).negTdS (table1Data .f2cGAMP).negTdS = 114 / 10 ∧
      doubleDiff (table1Data .cGAMP).dG (table1Data .f2cGAMP).dG = 26 / 10 ∧
      doubleDiff (table1Data .cdiGMP).dH (table1Data .f2cdiGMP).dH = -47 / 10 ∧
      doubleDiff (table1Data .cdiGMP).negTdS (table1Data .f2cdiGMP).negTdS = 60 / 10 ∧
      doubleDiff (table1Data .cdiGMP).dG (table1Data .f2cdiGMP).dG = 11 / 10) ∧
    (doubleDiff (dsfDeltaTm .cGAMP) (dsfDeltaTm .f2cGAMP) = (table3Data .cGAMP).ddTm ∧
      doubleDiff (dsfDeltaTm .cdiGMP) (dsfDeltaTm .f2cdiGMP) = (table3Data .cdiGMP).ddTm ∧
      doubleDiff (dsfDeltaTm .cdiAMP) (dsfDeltaTm .f2cdiAMP) = (table3Data .cdiAMP).ddTm ∧
      dsfDeltaTm .cGAMP < dsfDeltaTm .f2cGAMP ∧
      dsfDeltaTm .cdiGMP < dsfDeltaTm .f2cdiGMP ∧
      dsfDeltaTm .cdiAMP < dsfDeltaTm .f2cdiAMP) ∧
    (doubleDiff (table2Data .cGAMP).negTdSConf (table2Data .f2cGAMP).negTdSConf +
        doubleDiff (table2Data .cGAMP).dGStrain (table2Data .f2cGAMP).dGStrain = 11 / 10 ∧
      doubleDiff (table2Data .cdiGMP).negTdSConf (table2Data .f2cdiGMP).negTdSConf +
        doubleDiff (table2Data .cdiGMP).dGStrain (table2Data .f2cdiGMP).dGStrain = 14 / 10 ∧
      doubleDiff (table2Data .cdiAMP).negTdSConf (table2Data .f2cdiAMP).negTdSConf +
        doubleDiff (table2Data .cdiAMP).dGStrain (table2Data .f2cdiAMP).dGStrain = 33 / 10) := by
  unfold doubleDiff table1Data table2Data table3Data dsfDeltaTm
  norm_num

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC8251555.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Table 1 & 3): F2 cdi-GMP Gibbs closure -15.7 + 6.7 = -9.0 != -8.8 (and -4.7 + 6.0 = 1.3 != 1.1)
    (gibbsSum (table1Data .f2cdiGMP).dH (table1Data .f2cdiGMP).negTdS = -90 / 10 ∧
      (table1Data .f2cdiGMP).dG = -88 / 10 ∧
      doubleDiff (table1Data .cdiGMP).dH (table1Data .f2cdiGMP).dH +
        doubleDiff (table1Data .cdiGMP).negTdS (table1Data .f2cdiGMP).negTdS = 13 / 10 ∧
      doubleDiff (table1Data .cdiGMP).dG (table1Data .f2cdiGMP).dG = 11 / 10) ∧
    -- Erratum 2 (Table 3 vs Table 2): cdi-GMP -T ddS_strain 4.2 != 4.1 & cdi-AMP ddG_conf 0.5 != 0.6
    (doubleDiff (table2Data .cdiGMP).negTdSStrain (table2Data .f2cdiGMP).negTdSStrain = 42 / 10 ∧
      (table3Data .cdiGMP).negTddSStrainPrinted = 41 / 10 ∧
      (table3Data .cdiGMP).ddHStrain + (table3Data .cdiGMP).negTddSStrainPrinted ≠
        doubleDiff (table2Data .cdiGMP).dGStrain (table2Data .f2cdiGMP).dGStrain ∧
      doubleDiff (table2Data .cdiAMP).negTdSConf (table2Data .f2cdiAMP).negTdSConf = 5 / 10 ∧
      (table3Data .cdiAMP).ddGConf = 6 / 10) ∧
    -- Erratum 3 (Table 2 Row 5): cdi-AMP dH + (-TdS) = 8.7 != 8.8 = dG_strain (all other 5 exact)
    ((table2Data .cdiAMP).dHStrain + (table2Data .cdiAMP).negTdSStrain = 87 / 10 ∧
      (table2Data .cdiAMP).dGStrain = 88 / 10 ∧
      ∀ l : CDNLigand6, l ≠ .cdiAMP →
        (table2Data l).dHStrain + (table2Data l).negTdSStrain = (table2Data l).dGStrain) ∧
    -- Erratum 4 (Table 1): K_a * K_D != 1 rounding discrepancies & 76 vs 75 affinity ratio
    ((table1Data .cGAMP).ka * ((table1Data .cGAMP).kdNm / 10 ^ 9) = 10108 / 10000 ∧
      (table1Data .cdiGMP).ka * ((table1Data .cdiGMP).kdNm / 10 ^ 9) = 10150 / 10000 ∧
      (table1Data .f2cdiGMP).ka * ((table1Data .f2cdiGMP).kdNm / 10 ^ 9) = 10138 / 10000 ∧
      (table1Data .cGAMP).kdNm / (table1Data .f2cGAMP).kdNm = 76 ∧
      (table1Data .f2cGAMP).ka / (table1Data .cGAMP).ka = 75) ∧
    -- Erratum 5 (P8, P12): "up to 25 kcal/mol" vs exact Table 1 enthalpy (26.4) & entropy (29.1) spreads
    ((table1Data .f2cGAMP).dH - (table1Data .cdiGMP).dH = 264 / 10 ∧
      (table1Data .cdiGMP).negTdS - (table1Data .f2cGAMP).negTdS = 291 / 10 ∧
      (25 : ℝ) < 264 / 10 ∧ (25 : ℝ) < 291 / 10) := by
  refine ⟨by unfold gibbsSum doubleDiff table1Data; norm_num,
    by unfold doubleDiff table2Data table3Data; norm_num, ⟨?_, ?_, ?_⟩,
    by unfold table1Data; norm_num, by unfold table1Data; norm_num⟩
  · unfold table2Data; norm_num
  · unfold table2Data; norm_num
  · intro l hl
    cases l <;> first | exact absurd rfl hl | (unfold table2Data; norm_num)

end

end BioProblems.STINGLigandStrainThermodynamics
