import BioProblems.Statements.AmyloidBetaLigandBindingMD

/-!
# Formal Proofs for APP-Mint2 Molecular Dynamics and MM-PBSA Binding Mode

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering:
1. MM-PBSA binding free-energy decomposition (`Eqs. 1-4`), single-trajectory covalent cancellation,
   gas/solvation conservation, nonpolar SASA upper bound, and experimental `K_d` ratio threshold;
2. MD trajectory statistical mechanics (`RMSD`, `RMSF`, isotropic Debye-Waller `B`-factor,
   Dynamic Cross-Correlation Matrix `Equa` Cauchy-Schwarz & positive scale invariance vs Cartesian
   covariance quadratic scaling, and Boltzmann Free Energy Landscape `Equb` monotonicity/barriers);
3. Hydrogen-bond occupancy linearity, quadruple-mutation (`R387D, R473-475D`) C-terminal contact
   loss vs core stabilization, electrostatic-vs-hydrophobic perturbation decomposition, and
   Minkowski/Cauchy-Schwarz standard-error bounds on `Table 5`;
4. Complete quantitative audit of all 6 published tables (`Tables 1-6`), CASTp active-site
   cavity contraction (`Par24`), and renumbering consistency (`Par26`);
5. All 5 verbatim published errata audited directly against `PMC10995209.xml`.
-/

namespace BioProblems.AmyloidBetaLigandBindingMD

noncomputable section

open Finset

/-! ### Suite 1: MM-PBSA / MM-GBSA Decomposition, Single-Trajectory Cancellation & SASA Bound (`Eqs. 1-4`) -/

theorem solution_mmpbsa_decomposition_and_sasa_bounds :
    -- Single-trajectory bonded-energy cancellation in Eq. (1)
    (∀ ebR ebL enC enR enL gsC gsR gsL : ℝ,
      mmpbsaBindDG (stateEnergy (ebR + ebL) enC gsC)
                   (stateEnergy ebR enR gsR)
                   (stateEnergy ebL enL gsL) =
        (enC - enR - enL) + (gsC - gsR - gsL)) ∧
    -- Exact equivalence of 4-term enthalpy (Eq. 3) and gas+solv grouping (Table 5), plus linear mutation shift
    (∀ vdw1 ele1 pb1 sa1 vdw2 ele2 pb2 sa2 : ℝ,
      mmpbsaEnthalpy ele1 vdw1 pb1 sa1 = mmpbsaGas vdw1 ele1 + mmpbsaSolv pb1 sa1 ∧
      mutShift (mmpbsaEnthalpy ele2 vdw2 pb2 sa2) (mmpbsaEnthalpy ele1 vdw1 pb1 sa1) =
        (mutShift ele2 ele1 + mutShift pb2 pb1) + (mutShift vdw2 vdw1 + mutShift sa2 sa1)) ∧
    -- Exact Eq. (2) Gibbs decomposition shift: omitting -T*Delta S biases Delta Delta G by T*Delta Delta S
    (∀ dH1 dH2 T dS1 dS2 : ℝ,
      mutShift (gibbsBindDG dH2 T dS2) (gibbsBindDG dH1 T dS1) =
        mutShift dH2 dH1 - T * mutShift dS2 dS1) ∧
    -- Exact Eq. (4) nonpolar SASA upper bound: burial (Delta SASA <= 0) enforces Delta G_SA <= beta
    (∀ gamma beta dSASA : ℝ, 0 < gamma → dSASA ≤ 0 →
      nonpolarSASA gamma beta dSASA ≤ beta) ∧
    -- Experimental affinity threshold (Par8): K_d(Mut) < 0.01 uM and K_d(WT) = 0.1 uM => Delta G(WT) - Delta G(Mut) > RT ln 10
    (∀ RT kdMut : ℝ, 0 < RT → 0 < kdMut → kdMut < mutKdUpperMicroM →
      RT * Real.log 10 < deltaGFromKd RT wtKdMicroM - deltaGFromKd RT kdMut) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ebR ebL enC enR enL gsC gsR gsL
    unfold mmpbsaBindDG stateEnergy; ring
  · intro vdw1 ele1 pb1 sa1 vdw2 ele2 pb2 sa2
    unfold mmpbsaEnthalpy mmpbsaGas mmpbsaSolv mutShift
    exact ⟨by ring, by ring⟩
  · intro dH1 dH2 T dS1 dS2
    unfold gibbsBindDG mutShift; ring
  · intro gamma beta dSASA hgamma hSASA
    unfold nonpolarSASA
    have hmul : gamma * dSASA ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hgamma) hSASA
    linarith
  · intro RT kdMut hRT hpos hlt
    unfold deltaGFromKd wtKdMicroM mutKdUpperMicroM at *
    have h1 : (10 : ℝ) < (1 / 10 : ℝ) / kdMut := by
      rw [lt_div_iff₀ hpos]; linarith
    have hlog : Real.log 10 < Real.log ((1 / 10 : ℝ) / kdMut) :=
      Real.log_lt_log (by norm_num) h1
    have hdiv : RT * Real.log (1 / 10 : ℝ) - RT * Real.log kdMut =
        RT * Real.log ((1 / 10 : ℝ) / kdMut) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hpos)]; ring
    rw [hdiv]
    exact mul_lt_mul_of_pos_left hlog hRT

/-! ### Suite 2: MD Statistical Mechanics — RMSD/RMSF/B-Factor, DCCM vs Covariance & FEL (`Equa`, `Equb`) -/

theorem solution_md_statistical_mechanics_inequalities :
    -- RMSD and RMSF nonnegativity; exact strict monotonicity of isotropic B-factor in RMSF (Par17)
    (∀ {N : ℕ} (sqDist : Fin N → ℝ), 0 ≤ rmsdVal sqDist) ∧
    (∀ {T : ℕ} (sqDisp : Fin T → ℝ), 0 ≤ rmsfVal sqDisp) ∧
    (∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 →
      debyeWallerBFactor r1 < debyeWallerBFactor r2) ∧
    -- DCCM (Equa): symmetry, unit diagonal, Cauchy-Schwarz |C_ij| <= 1, and positive scale invariance
    (∀ {T : ℕ} (u v : Fin T → ℝ) (α β : ℝ),
      0 < T → 0 < covEntry u u → 0 < covEntry v v → 0 < α → 0 < β →
      dccmEntry u v = dccmEntry v u ∧
      dccmEntry u u = 1 ∧
      |dccmEntry u v| ≤ 1 ∧
      dccmEntry (fun t => α * u t) (fun t => β * v t) = dccmEntry u v) ∧
    -- Cartesian covariance quadratic amplitude scaling & diagonal RMSF^2 identity
    (∀ {T : ℕ} (u v : Fin T → ℝ) (α : ℝ),
      covEntry (fun t => α * u t) (fun t => α * v t) = α ^ 2 * covEntry u v ∧
      (0 < T → (rmsfVal (fun t => u t * u t)) ^ 2 = covEntry u u)) ∧
    -- Boltzmann FEL (Equb): nonnegativity on (0,1], anti-monotonicity, barrier height & normalization shift
    (∀ kBT p1 p2 pMax : ℝ, 0 < kBT → 0 < p1 → p1 ≤ 1 → 0 < p2 → p2 ≤ 1 → 0 < pMax →
      0 ≤ felEnergy kBT p1 ∧
      (p1 < p2 ↔ felEnergy kBT p2 < felEnergy kBT p1) ∧
      felEnergy kBT p1 - felEnergy kBT p2 = kBT * Real.log (p2 / p1) ∧
      relFelEnergy kBT p1 pMax - relFelEnergy kBT p2 pMax = felEnergy kBT p1 - felEnergy kBT p2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N sqDist; exact Real.sqrt_nonneg _
  · intro T sqDisp; exact Real.sqrt_nonneg _
  · intro r1 r2 hr1 hlt
    unfold debyeWallerBFactor
    have hcoeff : 0 < 8 * Real.pi ^ 2 / 3 := by positivity
    have hsq : r1 ^ 2 < r2 ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left hsq hcoeff
  · intro T u v α β hT huu hvv hα hβ
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hcomm : covEntry u v = covEntry v u := by
      unfold covEntry
      congr 1
      refine Finset.sum_congr rfl fun t _ => mul_comm (u t) (v t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dccmEntry
      rw [hcomm, mul_comm (covEntry u u) (covEntry v v)]
    · unfold dccmEntry
      rw [Real.sqrt_mul_self (le_of_lt huu), div_self (ne_of_gt huu)]
    · unfold dccmEntry
      have hden_pos : 0 < Real.sqrt (covEntry u u * covEntry v v) :=
        Real.sqrt_pos.mpr (mul_pos huu hvv)
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      -- Cauchy-Schwarz via discriminant of sum_t (C * u_t - B * v_t)^2 >= 0
      set A := ∑ t : Fin T, u t * u t
      set B := ∑ t : Fin T, u t * v t
      set C := ∑ t : Fin T, v t * v t
      have hCpos : 0 < C := by
        unfold covEntry at hvv
        have := (div_pos_iff_of_pos_right hTpos).mp hvv
        exact this
      have hquad : 0 ≤ ∑ t : Fin T, (C * u t - B * v t) ^ 2 :=
        Finset.sum_nonneg fun t _ => sq_nonneg _
      have hexpand : ∑ t : Fin T, (C * u t - B * v t) ^ 2 = C * (A * C - B ^ 2) := by
        have h1 : ∀ t : Fin T, (C * u t - B * v t) ^ 2 =
            C ^ 2 * (u t * u t) - 2 * C * B * (u t * v t) + B ^ 2 * (v t * v t) := fun t => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change C ^ 2 * A - 2 * C * B * B + B ^ 2 * C = C * (A * C - B ^ 2)
        ring
      have hCS : B ^ 2 ≤ A * C := by
        rw [hexpand] at hquad
        nlinarith
      have hcovCS : (covEntry u v) ^ 2 ≤ covEntry u u * covEntry v v := by
        unfold covEntry
        change (B / (T : ℝ)) ^ 2 ≤ (A / (T : ℝ)) * (C / (T : ℝ))
        have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := sq_pos_of_pos hTpos
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hCS (le_of_lt hT2)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcovCS
    · unfold dccmEntry
      have hnum : covEntry (fun t => α * u t) (fun t => β * v t) = (α * β) * covEntry u v := by
        unfold covEntry
        have h1 : ∀ t : Fin T, (α * u t) * (β * v t) = (α * β) * (u t * v t) := fun t => by ring
        simp_rw [h1, ← Finset.mul_sum]
        ring
      have hdu : covEntry (fun t => α * u t) (fun t => α * u t) = α ^ 2 * covEntry u u := by
        unfold covEntry
        have h1 : ∀ t : Fin T, (α * u t) * (α * u t) = α ^ 2 * (u t * u t) := fun t => by ring
        simp_rw [h1, ← Finset.mul_sum]
        ring
      have hdv : covEntry (fun t => β * v t) (fun t => β * v t) = β ^ 2 * covEntry v v := by
        unfold covEntry
        have h1 : ∀ t : Fin T, (β * v t) * (β * v t) = β ^ 2 * (v t * v t) := fun t => by ring
        simp_rw [h1, ← Finset.mul_sum]
        ring
      rw [hnum, hdu, hdv]
      have hprod : (α ^ 2 * covEntry u u) * (β ^ 2 * covEntry v v) =
          (α * β) ^ 2 * (covEntry u u * covEntry v v) := by ring
      rw [hprod, Real.sqrt_mul (sq_nonneg (α * β)), Real.sqrt_sq (le_of_lt (mul_pos hα hβ))]
      exact mul_div_mul_left _ _ (ne_of_gt (mul_pos hα hβ))
  · intro T u v α
    constructor
    · unfold covEntry
      have h1 : ∀ t : Fin T, (α * u t) * (α * v t) = α ^ 2 * (u t * v t) := fun t => by ring
      simp_rw [h1, ← Finset.mul_sum]
      ring
    · intro hT
      unfold rmsfVal covEntry
      have hnonneg : 0 ≤ (∑ t : Fin T, u t * u t) / (T : ℝ) := by
        refine div_nonneg (Finset.sum_nonneg fun t _ => mul_self_nonneg (u t)) ?_
        exact Nat.cast_nonneg T
      exact Real.sq_sqrt hnonneg
  · intro kBT p1 p2 pMax hkBT hp1 hp1le hp2 hp2le hpMax
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold felEnergy
      have hlog : Real.log p1 ≤ 0 := Real.log_nonpos (le_of_lt hp1) hp1le
      nlinarith
    · unfold felEnergy
      constructor
      · intro hlt
        have hlog : Real.log p1 < Real.log p2 := Real.log_lt_log hp1 hlt
        nlinarith
      · intro hlt
        have hlog : Real.log p1 < Real.log p2 := by nlinarith
        exact (Real.log_lt_log_iff hp1 hp2).mp hlog
    · unfold felEnergy
      rw [Real.log_div (ne_of_gt hp2) (ne_of_gt hp1)]; ring
    · unfold relFelEnergy felEnergy
      rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hpMax),
          Real.log_div (ne_of_gt hp2) (ne_of_gt hpMax)]
      ring

/-! ### Suite 3: Hydrogen-Bond Perturbation, Electrostatic-vs-Hydrophobic Driver & Error Bounds (`Tables 3-5`) -/

theorem solution_hbond_mutation_perturbation_and_error_bounds :
    -- Exact expected H-bond counts (Tables 3 & 4) and exact C-terminal loss decomposition
    (expectedHBonds (fun i => (table3Data i).occPct) = 35857 / 10000 ∧
      expectedHBonds (fun i => (table4Data i).occPct) = 69411 / 10000 ∧
      -- Direct mutated-Arg (ARG_39, ARG_125) occupancy in WT Table 4 = 174.86%
      (∑ i : Fin 18, if (table4Data i).mutatedArgSite then (table4Data i).occPct else 0) = 17486 / 100 ∧
      -- Total C-terminal APP (GLU_13, GLN_14) occupancy lost in Mutant = 371.53% (0 in Table 3)
      (∑ i : Fin 18, if (table4Data i).cTermAPP then (table4Data i).occPct else 0) = 37153 / 100 ∧
      (∑ i : Fin 9, if (table3Data i).cTermAPP then (table3Data i).occPct else 0) = 0 ∧
      -- Shared 4-bond core increases from 206.05% (WT) to 210.08% (Mutant)
      (∑ i : Fin 18, if (table4Data i).sharedCore then (table4Data i).occPct else 0) = 20605 / 100 ∧
      (∑ i : Fin 9, if (table3Data i).sharedCore then (table3Data i).occPct else 0) = 21008 / 100) ∧
    -- Exact mutation perturbation split on Table 5 (both corrected PB/SA labels and printed labels)
    (let wt := table5Data .wtAPP
     let mu := table5Data .mutAPP
     mutShift mu.vdw wt.vdw = 1073 / 100 ∧
     mutShift mu.ele wt.ele = -8250 / 100 ∧
     mutShift mu.polarPrinted wt.polarPrinted = 945 / 100 ∧
     mutShift mu.nonpolarPrinted wt.nonpolarPrinted = 5539 / 100 ∧
     -- Under physically corrected labels (polar <-> nonpolar): net electrostatic = -27.11, hydrophobic+vdw = +20.18
     (mutShift mu.ele wt.ele + mutShift mu.nonpolarPrinted wt.nonpolarPrinted) = -2711 / 100 ∧
     (mutShift mu.vdw wt.vdw + mutShift mu.polarPrinted wt.polarPrinted) = 2018 / 100 ∧
     -- Under printed labels: ele+polar = -73.05, vdw+nonpolar = +66.12
     (mutShift mu.ele wt.ele + mutShift mu.polarPrinted wt.polarPrinted) = -7305 / 100 ∧
     (mutShift mu.vdw wt.vdw + mutShift mu.nonpolarPrinted wt.nonpolarPrinted) = 6612 / 100) ∧
    -- Minkowski / Cauchy-Schwarz standard-error bounds for any correlated sum rho in [-1, 1]
    (∀ sA sB rho : ℝ, 0 ≤ sA → 0 ≤ sB → -1 ≤ rho → rho ≤ 1 →
      (sA - sB) ^ 2 ≤ compositeVar sA sB rho ∧ compositeVar sA sB rho ≤ (sA + sB) ^ 2) ∧
    -- Table 5 SE audit: solvation SE saturates exact rho = +1 linear upper bound; gas & total show anticorrelation (rho < 0)
    (let wt := table5Data .wtAPP
     let mu := table5Data .mutAPP
     wt.solvSD = wt.polarSD + wt.nonpolarSD ∧
     mu.solvSD = mu.polarSD + mu.nonpolarSD ∧
     wt.gasSD ^ 2 < wt.vdwSD ^ 2 + wt.eleSD ^ 2 ∧
     mu.gasSD ^ 2 < mu.vdwSD ^ 2 + mu.eleSD ^ 2 ∧
     wt.totalSD ^ 2 < wt.gasSD ^ 2 + wt.solvSD ^ 2 ∧
     mu.totalSD ^ 2 < mu.gasSD ^ 2 + mu.solvSD ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold expectedHBonds
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table3Data]
      norm_num
    · unfold expectedHBonds
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table4Data]
      norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table4Data]
      norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table4Data]
      norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table3Data]
      norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table4Data]
      norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table3Data]
      norm_num
  · dsimp only
    unfold mutShift table5Data
    norm_num
  · intro sA sB rho hsA hsB hlo hhi
    unfold compositeVar
    have hprod : 0 ≤ sA * sB := mul_nonneg hsA hsB
    constructor <;> nlinarith
  · dsimp only
    unfold table5Data
    norm_num

/-! ### Suite 4: Complete Quantitative Audit of Tables 1-6, Cavity Volumes & Renumbering (`PMC10995209.xml`) -/

theorem solution_tables1_to_6_and_cavity_quantitative_audit :
    -- Table 1: exact alpha-helix sums (9.00 vs 1.96), exact mean gain +0.64, strict 1-SD separation on all 11 residues
    ((∑ i : Fin 11, (table1Data i).muAlpha) = 9 ∧
      (∑ i : Fin 11, (table1Data i).wtAlpha) = 49 / 25 ∧
      ((∑ i : Fin 11, (table1Data i).muAlpha) - (∑ i : Fin 11, (table1Data i).wtAlpha)) / 11 = 16 / 25 ∧
      ∀ i : Fin 11, (table1Data i).wtAlpha + (table1Data i).wtSD < (table1Data i).muAlpha - (table1Data i).muSD) ∧
    -- Table 2: cumulative PC1+PC2 variance (> 70% for both, +5.98% total gain, +14.55% PC1 concentration)
    ((table2Data .wtAPP).pc1Pct + (table2Data .wtAPP).pc2Pct = 7636 / 100 ∧
      (table2Data .mutAPP).pc1Pct + (table2Data .mutAPP).pc2Pct = 8234 / 100 ∧
      mutShift (table2Data .mutAPP).pc1Pct (table2Data .wtAPP).pc1Pct = 1455 / 100 ∧
      mutShift (table2Data .mutAPP).pc2Pct (table2Data .wtAPP).pc2Pct = -857 / 100) ∧
    -- Tables 3 & 4: all 9 Mutant and 18 WT H-bonds satisfy > 20% threshold, Table 3 strictly descending
    ((∀ i : Fin 9, 20 < (table3Data i).occPct) ∧
      (∀ i : Fin 18, 20 < (table4Data i).occPct) ∧
      (∀ i : Fin 8, (table3Data i.succ).occPct < (table3Data i.castSucc).occPct)) ∧
    -- Par24 CASTp active-site cavity contraction (> 42.66% mean reduction; strict conformer dominance)
    ((wtCavityVol1 + wtCavityVol2) / 2 = 271059 / 200 ∧
      (mutCavityVol1 + mutCavityVol2) / 2 = 7771 / 10 ∧
      (wtCavityVol1 + wtCavityVol2) / 2 - (mutCavityVol1 + mutCavityVol2) / 2 = 115639 / 200 ∧
      mutCavityVol1 < wtCavityVol2 ∧ mutCavityVol2 < wtCavityVol2 ∧
      (mutCavityVol1 + mutCavityVol2) / (wtCavityVol1 + wtCavityVol2) < 5734 / 10000) ∧
    -- Par26 renumbering offset arithmetic (348) and Table 6 water-count shifts
    (pdbStartRes - renumStartRes = renumOffset ∧
      pdbEndRes - renumEndRes = renumOffset ∧
      387 - 39 = renumOffset ∧
      473 - 125 = renumOffset ∧
      475 - 127 = renumOffset ∧
      (table6Data .freeMut).waterCount - (table6Data .freeWT).waterCount = 1232 ∧
      (table6Data .mutAPP).waterCount - (table6Data .wtAPP).waterCount = 1230 ∧
      mutAvgRMSD = 681 / 100 ∧ mutAvgRg = 1843 / 100 ∧ mutAvgSASA = 11556 / 100) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table1Data]; norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table1Data]; norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, table1Data]; norm_num
  · intro i
    fin_cases i <;> (unfold table1Data; norm_num)
  · unfold table2Data mutShift; norm_num
  · intro i
    fin_cases i <;> (unfold table3Data; norm_num)
  · intro i
    fin_cases i <;> (unfold table4Data; norm_num)
  · intro i
    fin_cases i <;> (unfold table3Data; norm_num)
  · unfold wtCavityVol1 wtCavityVol2 mutCavityVol1 mutCavityVol2; norm_num
  · unfold pdbStartRes renumStartRes pdbEndRes renumEndRes renumOffset table6Data
      mutAvgRMSD mutAvgRg mutAvgSASA
    norm_num

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC10995209.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Table 5 & Par23): exact 0.01 kcal/mol closure errors and 6.94 vs 6.93 difference
    (let wt := table5Data .wtAPP
     let mu := table5Data .mutAPP
     mmpbsaSolv wt.polarPrinted wt.nonpolarPrinted = 53959 / 100 ∧
     wt.solvPrinted = 53958 / 100 ∧
     wt.gasPrinted + wt.solvPrinted = -208 / 100 ∧
     wt.totalPrinted = -207 / 100 ∧
     mmpbsaEnthalpy wt.ele wt.vdw wt.polarPrinted wt.nonpolarPrinted = -207 / 100 ∧
     mu.gasPrinted + mu.solvPrinted = -9 ∧
     mmpbsaEnthalpy mu.ele mu.vdw mu.polarPrinted mu.nonpolarPrinted = -9 ∧
     mu.totalPrinted = -901 / 100 ∧
     wt.totalPrinted - mu.totalPrinted = 694 / 100 ∧
     wt.totalPrinted - mu.totalPrinted ≠ par23DeltaGDiffPrinted) ∧
    -- Erratum 2 (Table 5, Eq. 4, Par22, Par37): Eq. 4 SASA-burial violation (626.09, 681.48 > 0.92) & hydrophobic-claim refutation
    (let wt := table5Data .wtAPP
     let mu := table5Data .mutAPP
     (∀ dSASA : ℝ, dSASA ≤ 0 → nonpolarSASA gammaPBSA betaPBSA dSASA < wt.nonpolarPrinted) ∧
     (∀ dSASA : ℝ, dSASA ≤ 0 → nonpolarSASA gammaPBSA betaPBSA dSASA < mu.nonpolarPrinted) ∧
     -- Implied dSASA for printed nonpolar exceeds +1153 nm^2 (~10x entire protein SASA 115.56 nm^2)
     (115300 : ℝ) < (wt.nonpolarPrinted - betaPBSA) / gammaPBSA ∧
     (125500 : ℝ) < (mu.nonpolarPrinted - betaPBSA) / gammaPBSA ∧
     -- Under BOTH corrected and printed labels, hydrophobic+vdW shift is strictly unfavorable (> 0), whereas ele+PB is favorable (< 0)
     0 < mutShift mu.vdw wt.vdw + mutShift mu.polarPrinted wt.polarPrinted ∧
     0 < mutShift mu.vdw wt.vdw + mutShift mu.nonpolarPrinted wt.nonpolarPrinted ∧
     mutShift mu.ele wt.ele + mutShift mu.nonpolarPrinted wt.nonpolarPrinted < 0 ∧
     mutShift mu.ele wt.ele + mutShift mu.polarPrinted wt.polarPrinted < 0) ∧
    -- Erratum 3 (Par28): trajectory frame count arithmetic off by exact factor of 20 (200,000 vs 10,000)
    (simDurationPs / saveIntervalPs = 200000 ∧
      simDurationPs / saveIntervalPs = 20 * printedFrameCount ∧
      printedFrameCount * saveIntervalPs = 20000 ∧
      printedFrameCount * saveIntervalPs ≠ simDurationPs) ∧
    -- Erratum 4 (Par26 & Table 6): 203 vs 190 residues (-13 missing), quadruple R->D charge shift -8 vs +1 Na+, identical box volume
    ((pdbEndRes - pdbStartRes + 1 = 203 ∧
      renumEndRes - renumStartRes + 1 = 203 ∧
      (pdbEndRes - pdbStartRes + 1) - (table6Data .freeWT).residues = 13) ∧
     (mutSiteCount * 2 = 8 ∧
      (table6Data .freeMut).naIons - (table6Data .freeWT).naIons = 1 ∧
      (table6Data .mutAPP).naIons - (table6Data .wtAPP).naIons = 1 ∧
      (table6Data .freeWT).naIons + mutSiteCount * 2 = 10 ∧
      (table6Data .wtAPP).naIons + mutSiteCount * 2 = 11) ∧
     ((table6Data .freeWT).boxVolNm3 = (table6Data .freeMut).boxVolNm3 ∧
      (table6Data .wtAPP).boxVolNm3 = (table6Data .mutAPP).boxVolNm3 ∧
      (table6Data .freeWT).waterCount < (table6Data .freeMut).waterCount)) ∧
    -- Erratum 5 (Equa Par30-31 & Table 4): DCCM scale-invariance destroys amplitude vs covariance alpha^2 scaling; Table 4 row 10-11 inversion
    ((∀ {T : ℕ} (u : Fin T → ℝ) (α : ℝ), 0 < T → 0 < covEntry u u → 0 < α →
        dccmEntry (fun t => α * u t) (fun t => α * u t) = dccmEntry u u ∧
        covEntry (fun t => α * u t) (fun t => α * u t) = α ^ 2 * covEntry u u) ∧
      (table4Data ⟨9, by decide⟩).occPct = 3345 / 100 ∧
      (table4Data ⟨10, by decide⟩).occPct = 3432 / 100 ∧
      (table4Data ⟨9, by decide⟩).occPct < (table4Data ⟨10, by decide⟩).occPct) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    unfold mmpbsaSolv mmpbsaEnthalpy table5Data par23DeltaGDiffPrinted
    norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro dSASA hSASA
      have hle : nonpolarSASA gammaPBSA betaPBSA dSASA ≤ betaPBSA := by
        unfold nonpolarSASA gammaPBSA betaPBSA
        nlinarith
      unfold betaPBSA table5Data at *
      linarith
    · intro dSASA hSASA
      have hle : nonpolarSASA gammaPBSA betaPBSA dSASA ≤ betaPBSA := by
        unfold nonpolarSASA gammaPBSA betaPBSA
        nlinarith
      unfold betaPBSA table5Data at *
      linarith
    · unfold table5Data betaPBSA gammaPBSA; norm_num
    · unfold table5Data betaPBSA gammaPBSA; norm_num
    · unfold mutShift table5Data; norm_num
    · unfold mutShift table5Data; norm_num
    · unfold mutShift table5Data; norm_num
    · unfold mutShift table5Data; norm_num
  · unfold simDurationPs saveIntervalPs printedFrameCount; norm_num
  · unfold pdbEndRes pdbStartRes renumEndRes renumStartRes table6Data mutSiteCount; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro T u α hT huu hα
      have hscale : covEntry (fun t => α * u t) (fun t => α * u t) = α ^ 2 * covEntry u u := by
        unfold covEntry
        have h1 : ∀ t : Fin T, (α * u t) * (α * u t) = α ^ 2 * (u t * u t) := fun t => by ring
        simp_rw [h1, ← Finset.mul_sum]
        ring
      refine ⟨?_, hscale⟩
      unfold dccmEntry
      rw [hscale, Real.sqrt_mul_self (mul_nonneg (sq_nonneg α) (le_of_lt huu)),
          Real.sqrt_mul_self (le_of_lt huu),
          div_self (ne_of_gt (mul_pos (sq_pos_of_pos hα) huu)),
          div_self (ne_of_gt huu)]
    · unfold table4Data; norm_num
    · unfold table4Data; norm_num
    · unfold table4Data; norm_num

end

end BioProblems.AmyloidBetaLigandBindingMD
