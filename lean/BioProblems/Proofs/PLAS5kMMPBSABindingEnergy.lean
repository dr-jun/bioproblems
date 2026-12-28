import BioProblems.Statements.PLAS5kMMPBSABindingEnergy

/-!
# Formal Proofs for PLAS-5k: Molecular Dynamics MM-PBSA Protein-Ligand Binding Energy

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 6 analytical theorem suites
covering all 4 published display equations (`Eqs. 1-4`), Table 1 (7 enzyme classes, `N = 2000`),
HIV-1 protease, tuberculosis, and OnionNet 10-fold CV benchmarks, and all verbatim published
errata audited directly against `PMC9451116.xml` for:

Divya B. Korlepara, C. S. Vasavi, Shruti Jeurkar, Pradeep Kumar Pal, Subhajit Roy,
Sarvesh Mehta, Shubham Sharma, Vishal Kumar, Charuvaka Muvva, Bhuvanesh Sridharan,
Akshit Garg, Rohit Modee, Agastya P. Bhati, Divya Nayar, and U. Deva Priyakumar (2022),
*PLAS-5k: Dataset of Protein-Ligand Affinities from Molecular Dynamics for Machine Learning
Applications*, *Scientific Data* 9, 548,
DOI:10.1038/s41597-022-01631-9, PMID:36071074, PMCID:PMC9451116.

All 6 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.PLAS5kMMPBSABindingEnergy

noncomputable section

open Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma log_ten_pos : (0 : ℝ) < Real.log 10 :=
  Real.log_pos (by norm_num)

private lemma log_ten_gt_23_div_10 : (23 : ℝ) / 10 < Real.log 10 := by
  have he_lt : Real.exp 1 < (2719 : ℝ) / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ (23 : ℕ) < (10 : ℝ) ^ (10 : ℕ) := by
    have h1 : (Real.exp 1) ^ (23 : ℕ) < ((2719 : ℝ) / 1000) ^ (23 : ℕ) :=
      pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by decide)
    have h2 : ((2719 : ℝ) / 1000) ^ (23 : ℕ) < (10 : ℝ) ^ (10 : ℕ) := by norm_num
    exact lt_trans h1 h2
  have hexp : Real.exp 23 < (10 : ℝ) ^ (10 : ℕ) := by
    have h : Real.exp (23 : ℝ) = (Real.exp 1) ^ (23 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rwa [h]
  have hlog := Real.log_lt_log (Real.exp_pos 23) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_ten_lt_53_div_23 : Real.log 10 < (53 : ℝ) / 23 := by
  have he_gt : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (10 : ℝ) ^ (23 : ℕ) < (Real.exp 1) ^ (53 : ℕ) := by
    have h1 : (10 : ℝ) ^ (23 : ℕ) < ((2718 : ℝ) / 1000) ^ (53 : ℕ) := by norm_num
    have h2 : ((2718 : ℝ) / 1000) ^ (53 : ℕ) < (Real.exp 1) ^ (53 : ℕ) :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
    exact lt_trans h1 h2
  have hexp : (10 : ℝ) ^ (23 : ℕ) < Real.exp 53 := by
    have h : Real.exp (53 : ℝ) = (Real.exp 1) ^ (53 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rwa [h]
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ (23 : ℕ)) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma sum_sub_sampleMean {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i - sampleMean v) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  ring

private lemma sampleMean_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (v : Fin N → ℝ) :
    sampleMean (fun i => a * v i + b) = a * sampleMean v + b := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

private lemma pearson_abs_le_one {N : ℕ} (f Y : Fin N → ℝ) :
    |pearsonRp f Y| ≤ 1 := by
  unfold pearsonRp
  set num := ∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y)
  set sf := ∑ i : Fin N, (f i - sampleMean f) ^ 2
  set sY := ∑ i : Fin N, (Y i - sampleMean Y) ^ 2
  have hsf_nn : 0 ≤ sf := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsY_nn : 0 ≤ sY := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcs : num ^ 2 ≤ sf * sY :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => f i - sampleMean f)
      (fun i => Y i - sampleMean Y)
  have hden_nn : 0 ≤ Real.sqrt sf * Real.sqrt sY :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hden : Real.sqrt sf * Real.sqrt sY = 0
  · rw [hden, div_zero, abs_zero]; norm_num
  · have hden_pos : 0 < Real.sqrt sf * Real.sqrt sY := lt_of_le_of_ne hden_nn (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : |num| ^ 2 ≤ (Real.sqrt sf * Real.sqrt sY) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hsf_nn, Real.sq_sqrt hsY_nn]
      exact hcs
    nlinarith [abs_nonneg num]

private lemma pearson_affine_pos {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (f Y : Fin N → ℝ) :
    pearsonRp (fun i => a * f i + b) Y = pearsonRp f Y := by
  unfold pearsonRp
  have hmean := sampleMean_affine hN a b f
  have hdev : ∀ i : Fin N,
      (a * f i + b) - sampleMean (fun j => a * f j + b) = a * (f i - sampleMean f) := by
    intro i; rw [hmean]; ring
  simp_rw [hdev]
  have hnum : ∑ i : Fin N, a * (f i - sampleMean f) * (Y i - sampleMean Y) =
      a * ∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsq : ∑ i : Fin N, (a * (f i - sampleMean f)) ^ 2 =
      a ^ 2 * ∑ i : Fin N, (f i - sampleMean f) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hnum, hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha)]
  by_cases hden : Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) *
      Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2) = 0
  · have hden2 : a * Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) *
        Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2) = 0 := by
      rw [mul_assoc, hden, mul_zero]
    rw [hden, hden2, div_zero, div_zero]
  · have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp [ha_ne, hden]

private lemma pearson_neg_left {N : ℕ} (hN : 0 < N) (f Y : Fin N → ℝ) :
    pearsonRp (fun i => -f i) Y = -pearsonRp f Y := by
  unfold pearsonRp
  have hmean : sampleMean (fun i => -f i) = -sampleMean f := by
    have h := sampleMean_affine hN (-1) 0 f
    simpa using h
  have hdev : ∀ i : Fin N, -f i - sampleMean (fun j => -f j) = -(f i - sampleMean f) := by
    intro i; rw [hmean]; ring
  simp_rw [hdev]
  have hnum : ∑ i : Fin N, -(f i - sampleMean f) * (Y i - sampleMean Y) =
      -(∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsq : ∑ i : Fin N, (-(f i - sampleMean f)) ^ 2 =
      ∑ i : Fin N, (f i - sampleMean f) ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hnum, hsq, neg_div]

private lemma pearson_self_eq_one {N : ℕ} (hN : 0 < N) (Y : Fin N → ℝ)
    (hvY : 0 < sampleVar Y) :
    pearsonRp Y Y = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsY_pos : 0 < ∑ i : Fin N, (Y i - sampleMean Y) ^ 2 := by
    unfold sampleVar at hvY
    exact (div_pos_iff_of_pos_right hN_pos).mp hvY
  unfold pearsonRp
  have hnum : ∑ i : Fin N, (Y i - sampleMean Y) * (Y i - sampleMean Y) =
      ∑ i : Fin N, (Y i - sampleMean Y) ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hnum, Real.mul_self_sqrt (le_of_lt hsY_pos)]
  exact div_self (ne_of_gt hsY_pos)

private lemma mse_calibration_decomp {N : ℕ} (hN : 0 < N) (f Y : Fin N → ℝ)
    (hvf : 0 < sampleVar f) (hvY : 0 < sampleVar Y) :
    datasetMSE f Y =
      (sampleStd f - pearsonRp f Y * sampleStd Y) ^ 2 +
        (sampleMean Y - sampleMean f) ^ 2 +
        sampleVar Y * (1 - pearsonRp f Y ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hcov_rp : pearsonRp f Y * sampleStd Y * sampleStd f = sampleCov f Y := by
    unfold pearsonRp sampleStd sampleVar sampleCov
    have hsf_pos : 0 < ∑ i : Fin N, (f i - sampleMean f) ^ 2 :=
      (div_pos_iff_of_pos_right hN_pos).mp hvf
    have hsY_pos : 0 < ∑ i : Fin N, (Y i - sampleMean Y) ^ 2 :=
      (div_pos_iff_of_pos_right hN_pos).mp hvY
    rw [Real.sqrt_div (le_of_lt hsY_pos), Real.sqrt_div (le_of_lt hsf_pos)]
    have hrf : Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hsf_pos)
    have hrY : Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hsY_pos)
    have hrN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
    field_simp [hrf, hrY, hrN, hN_ne]
    rw [hsqN]
  have hzf := sum_sub_sampleMean hN f
  have hzY := sum_sub_sampleMean hN Y
  have hmse_cov : datasetMSE f Y =
      sampleVar Y + sampleVar f - 2 * sampleCov f Y + (sampleMean Y - sampleMean f) ^ 2 := by
    unfold datasetMSE sampleVar sampleCov
    have hexp : ∑ i : Fin N, (Y i - f i) ^ 2 =
        ∑ i : Fin N, (Y i - sampleMean Y) ^ 2 +
        ∑ i : Fin N, (f i - sampleMean f) ^ 2 -
        2 * ∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y) +
        (N : ℝ) * (sampleMean Y - sampleMean f) ^ 2 := by
      have hterm : ∀ i : Fin N,
          (Y i - f i) ^ 2 =
            ((Y i - sampleMean Y) ^ 2 + (f i - sampleMean f) ^ 2 -
              2 * ((f i - sampleMean f) * (Y i - sampleMean Y))) +
            (2 * (sampleMean Y - sampleMean f) * (Y i - sampleMean Y) -
              2 * (sampleMean Y - sampleMean f) * (f i - sampleMean f)) +
            (sampleMean Y - sampleMean f) ^ 2 := fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hzY, hzf,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hexp]
    field_simp [hN_ne]
  have hsY2 : sampleStd Y ^ 2 = sampleVar Y := Real.sq_sqrt (le_of_lt hvY)
  have hsf2 : sampleStd f ^ 2 = sampleVar f := Real.sq_sqrt (le_of_lt hvf)
  rw [hmse_cov, ← hcov_rp]
  nlinarith

private lemma fin_sum_succ_eq (n : ℕ) :
    2 * ∑ k : Fin n, ((k.val : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    linarith

private lemma fin_sum_succ_sq_eq (n : ℕ) :
    6 * ∑ k : Fin n, ((k.val : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    nlinarith

/-! ### Suite 1: MM-PBSA Decomposition, Single-Trajectory Cancellation, Dielectric & LCPO SASA -/

/-- **Suite 1 (`Eqs. 1-3`, `Par17-20`)**:
    Formalizes the PLAS-5k MM-PBSA energy model, proving:
    1. Exact four-component decomposition `Delta G_MM-PBSA = Delta E_ele + Delta E_vdw + Delta G_pol + Delta G_np`
       and complex-receptor-ligand difference linearity.
    2. Exact single-trajectory bonded-energy cancellation: whenever `E_int(PL) = E_int(P) + E_int(L)`
       (because complex, receptor, and ligand share identical trajectory frames), `Delta E_int = 0`
       and `fullDeltaEMM = deltaEMM`, rigorously deriving `Eq. 2`.
    3. Exact internal dielectric screening attenuation (`eps_in = 4` vs. vacuum `eps_in = 1`, and
       general `0 < eps_1 < eps_2`): scaling by `1 / eps_in` preserves sign while attenuating
       raw electrostatic magnitudes by `4x` at `eps_in = 4`.
    4. Exact LCPO nonpolar SASA monotonicity: burial of hydrophobic surface (`BSA >= 0`) gives
       `Delta G_np <= beta`, and strictly larger buried surface area strictly stabilizes binding.
    5. Exact explicit-water bridging shift decomposition (`Par20`, 2 interfacial waters). -/
theorem solution_mmpbsa_single_trajectory_and_dielectric :
    (∀ cplx prot lig : MMPBSAState,
      deltaGMMPBSA (deltaEEle cplx prot lig) (deltaEVdw cplx prot lig)
        (deltaGPol cplx prot lig) (deltaGNp cplx prot lig) =
      (cplx.eEle + cplx.eVdw + cplx.gPol + cplx.gNp) -
      (prot.eEle + prot.eVdw + prot.gPol + prot.gNp) -
      (lig.eEle + lig.eVdw + lig.gPol + lig.gNp)) ∧
    (∀ cplx prot lig : MMPBSAState,
      cplx.eInt = prot.eInt + lig.eInt →
      deltaEInt cplx prot lig = 0 ∧
      fullDeltaEMM cplx prot lig = deltaEMM (deltaEEle cplx prot lig) (deltaEVdw cplx prot lig)) ∧
    (∀ eps1 eps2 raw : ℝ, 0 < eps1 → eps1 < eps2 → raw ≠ 0 →
      |screenedElec eps2 raw| < |screenedElec eps1 raw| ∧
      screenedElec witnessKorlepara2022.internalDielectric raw = raw / 4) ∧
    (∀ γ β sasaPL1 sasaPL2 sasaP sasaL : ℝ, 0 < γ →
      0 ≤ buriedSurfaceArea sasaPL1 sasaP sasaL →
      buriedSurfaceArea sasaPL1 sasaP sasaL < buriedSurfaceArea sasaPL2 sasaP sasaL →
      lcpoDeltaGNp γ β sasaPL2 sasaP sasaL < lcpoDeltaGNp γ β sasaPL1 sasaP sasaL ∧
      lcpoDeltaGNp γ β sasaPL1 sasaP sasaL ≤ β) ∧
    (∀ dEle dVdw dPol dNp wEle wVdw wPol wNp : ℝ,
      deltaGMMPBSA (dEle + wEle) (dVdw + wVdw) (dPol + wPol) (dNp + wNp) =
      deltaGMMPBSA dEle dVdw dPol dNp + deltaGMMPBSA wEle wVdw wPol wNp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cplx prot lig
    unfold deltaGMMPBSA deltaEMM deltaGSol deltaEEle deltaEVdw deltaGPol deltaGNp
    ring
  · intro cplx prot lig hInt
    unfold fullDeltaEMM deltaEInt deltaEMM
    constructor <;> linarith
  · intro eps1 eps2 raw h1 h12 hraw
    unfold screenedElec witnessKorlepara2022
    have h2 : 0 < eps2 := lt_trans h1 h12
    refine ⟨?_, rfl⟩
    rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos h2]
    exact div_lt_div_of_pos_left (abs_pos.mpr hraw) h1 h12
  · intro γ β s1 s2 sP sL hγ hbsa1 hlt
    unfold lcpoDeltaGNp buriedSurfaceArea at *
    constructor <;> nlinarith
  · intro dEle dVdw dPol dNp wEle wVdw wPol wNp
    unfold deltaGMMPBSA deltaEMM deltaGSol
    ring

/-! ### Suite 2: MD Simulation Protocol Accounting & Five-Replicate Ensemble Averaging -/

/-- **Suite 2 (`Par13-16, Par20, Par23`)**:
    Formalizes the PLAS-5k MD protocol and five-replicate MM-PBSA averaging, proving:
    1. Geometric backbone restraint decay `k_m = k_0 / 2^m`: strict positivity, strict
       halving decay, exact 10th-stage value `k_10 = 10 / 2^10 = 5/512`, and exact 10-stage
       geometric sum `sum_{m=0}^9 k_m = 5115/256`.
    2. Exact heating (`25,000` steps = `50,000 fs = 50 ps`), initial-structure saving
       (`5` structures over `40,000` steps every `10,000` steps), production frame count
       (`40` frames/run, `200` cumulative frames over 5 runs), and dataset-wide `100,000 ns`
       (`100 us`) production MD budget across `5,000` complexes.
    3. Exact linearity of `M`-replicate averaging over the 4 MM-PBSA energy components.
    4. Exact `1/M` variance reduction (`1/5` for `M = 5`, with standard error `< sigma / 2`).
    5. Exact Krogh-Vedelsby replicate quadratic-loss decomposition proving the 5-run mean
       strictly lowers squared error whenever replicates differ. -/
theorem solution_md_protocol_and_ensemble_averaging :
    (∀ k0 : ℝ, 0 < k0 →
      (∀ m : ℕ, 0 < restraintForceConst k0 m ∧
        restraintForceConst k0 (m + 1) < restraintForceConst k0 m) ∧
      restraintForceConst 10 10 = (5 : ℝ) / 512 ∧
      ∑ m ∈ Finset.range 10, restraintForceConst 10 m = (5115 : ℝ) / 256) ∧
    (heatingSteps 50 300 100 = 25000 ∧
      heatingTimeFs 50 300 100 2 = 50000 ∧
      savedInitCount 40000 10000 = 5 ∧
      framesPerRun 4000 100 = 40 ∧
      witnessKorlepara2022.numReplicates * framesPerRun 4000 100 = 200 ∧
      witnessKorlepara2022.totalComplexes *
        (witnessKorlepara2022.numReplicates * witnessKorlepara2022.prodNsPerRun) = 100000) ∧
    (∀ {M : ℕ}, 0 < M → ∀ (eEle eVdw gPol gNp : Fin M → ℝ),
      replicateMean (fun r => deltaGMMPBSA (eEle r) (eVdw r) (gPol r) (gNp r)) =
        deltaGMMPBSA (replicateMean eEle) (replicateMean eVdw)
          (replicateMean gPol) (replicateMean gNp)) ∧
    (∀ σ : ℝ, 0 < σ →
      iidMeanVariance (σ ^ 2) 5 = σ ^ 2 / 5 ∧
      Real.sqrt (iidMeanVariance (σ ^ 2) 5) < σ / 2) ∧
    (∀ {M : ℕ}, 0 < M → ∀ (g : Fin M → ℝ) (gTrue : ℝ),
      (replicateMean g - gTrue) ^ 2 =
        (∑ r : Fin M, (g r - gTrue) ^ 2) / (M : ℝ) - replicateVar g ∧
      0 ≤ replicateVar g ∧
      ((replicateMean g - gTrue) ^ 2 < (∑ r : Fin M, (g r - gTrue) ^ 2) / (M : ℝ) ↔
        ∃ r1 r2 : Fin M, g r1 ≠ g r2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k0 hk0
    refine ⟨?_, ?_, ?_⟩
    · intro m
      unfold restraintForceConst
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      refine ⟨div_pos hk0 h2, ?_⟩
      rw [pow_succ]
      have hlt : (2 : ℝ) ^ m < (2 : ℝ) ^ m * 2 := by linarith
      exact div_lt_div_of_pos_left hk0 h2 hlt
    · unfold restraintForceConst; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, restraintForceConst]
      norm_num
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro M hM eEle eVdw gPol gNp
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    unfold replicateMean deltaGMMPBSA deltaEMM deltaGSol
    simp only [Finset.sum_add_distrib]
    field_simp [hM_ne]
  · intro σ hσ
    unfold iidMeanVariance
    refine ⟨by norm_num, ?_⟩
    have hsq : σ ^ 2 / 5 < (σ / 2) ^ 2 := by nlinarith
    have hpos : 0 ≤ σ / 2 := by linarith
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  · intro M hM g gTrue
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hzero : ∑ r : Fin M, (g r - replicateMean g) = 0 := by
      unfold replicateMean
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_ne]
      ring
    have hkv : (replicateMean g - gTrue) ^ 2 =
        (∑ r : Fin M, (g r - gTrue) ^ 2) / (M : ℝ) - replicateVar g := by
      unfold replicateVar
      have hexp : ∑ r : Fin M, (g r - gTrue) ^ 2 =
          ∑ r : Fin M, (g r - replicateMean g) ^ 2 +
          2 * (replicateMean g - gTrue) * ∑ r : Fin M, (g r - replicateMean g) +
          (M : ℝ) * (replicateMean g - gTrue) ^ 2 := by
        have hpt : ∀ r : Fin M, (g r - gTrue) ^ 2 =
            (g r - replicateMean g) ^ 2 +
            2 * (replicateMean g - gTrue) * (g r - replicateMean g) +
            (replicateMean g - gTrue) ^ 2 := fun r => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hzero]
      field_simp [hM_ne]
      ring
    have hvar_nn : 0 ≤ replicateVar g :=
      div_nonneg (Finset.sum_nonneg (fun r _ => sq_nonneg _)) (le_of_lt hM_pos)
    refine ⟨hkv, hvar_nn, ?_⟩
    constructor
    · intro hlt
      by_contra hno
      push Not at hno
      have hvar0 : replicateVar g = 0 := by
        unfold replicateVar
        have hconst : ∀ r : Fin M, g r = replicateMean g := by
          intro r
          unfold replicateMean
          have heq : ∑ s : Fin M, g s = ∑ _s : Fin M, g r :=
            Finset.sum_congr rfl (fun s _ => hno s r)
          rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_ne]
        have hsub : ∀ r : Fin M, g r - replicateMean g = 0 :=
          fun r => sub_eq_zero.mpr (hconst r)
        simp only [hsub, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_div]
      linarith
    · rintro ⟨r1, r2, hne⟩
      have hex : ∃ r0 : Fin M, g r0 ≠ replicateMean g := by
        by_cases h1 : g r1 = replicateMean g
        · exact ⟨r2, fun h2 => hne (h1.trans h2.symm)⟩
        · exact ⟨r1, h1⟩
      obtain ⟨r0, hr0⟩ := hex
      have hsum_pos : 0 < ∑ r : Fin M, (g r - replicateMean g) ^ 2 :=
        Finset.sum_pos' (fun r _ => sq_nonneg _)
          ⟨r0, Finset.mem_univ r0, sq_pos_of_ne_zero (sub_ne_zero.mpr hr0)⟩
      have hvar_pos : 0 < replicateVar g := div_pos hsum_pos hM_pos
      linarith

/-! ### Suite 3: Corrected Standard Binding Thermodynamics & Enthalpy-Entropy Compensation -/

/-- **Suite 3 (`Eqs. 1, 4`, `Par17, Par24`)**:
    Formalizes the corrected standard molar binding free energy and enthalpy-entropy geometry:
    1. Exact equivalence `R T ln(K / C^0) = -R T ln(C^0 / K)` for all `K > 0, C^0 > 0`.
    2. Exact strict monotonicity (`K_1 < K_2 <-> Delta G^0(K_1) < Delta G^0(K_2)`), exact sign
       characterization (`Delta G^0 < 0 <-> K < C^0`), and exact 10-fold affinity shift
       `Delta G^0(K / 10) = Delta G^0(K) - R T ln 10`.
    3. Exact unit-rescaling invariance `Delta G^0(R, T, c K, c C^0) = Delta G^0(R, T, K, C^0)`,
       contrasted with additive offset `R T ln c` when `C^0` is omitted.
    4. Certified quantitative molar bounds at `300 K`:
       `Delta G^0(1 nM) in (-12.37, -12.34) kcal/mol` and
       `Delta G^0(1 uM) in (-8.25, -8.22) kcal/mol`.
    5. Exact enthalpy-only MM-PBSA bias `Delta G_MM-PBSA - Delta G_bind = T Delta S` and
       linear enthalpy-entropy compensation theorem (`T Delta S = alpha Delta H + beta`,
       `alpha < 1`): exact Pearson `R_p = 1` invariance paired with exact RMSE inflation
       `MSE = alpha^2 Var(Delta H) + (alpha mu_H + beta)^2`. -/
theorem solution_binding_thermodynamics_and_enthalpy_entropy :
    (∀ R T K C0 : ℝ, 0 < K → 0 < C0 →
      standardBindingDeltaG R T K C0 = -(R * T * Real.log (C0 / K))) ∧
    (∀ R T K1 K2 C0 : ℝ, 0 < R → 0 < T → 0 < K1 → 0 < K2 → 0 < C0 →
      (K1 < K2 ↔ standardBindingDeltaG R T K1 C0 < standardBindingDeltaG R T K2 C0) ∧
      (standardBindingDeltaG R T K1 C0 < 0 ↔ K1 < C0) ∧
      standardBindingDeltaG R T (K1 / 10) C0 =
        standardBindingDeltaG R T K1 C0 - R * T * Real.log 10) ∧
    (∀ R T K C0 c : ℝ, 0 < K → 0 < C0 → 0 < c →
      standardBindingDeltaG R T (c * K) (c * C0) = standardBindingDeltaG R T K C0 ∧
      R * T * Real.log (c * K) - R * T * Real.log K = R * T * Real.log c) ∧
    ((-(1237 : ℝ) / 100 < standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-9 : ℤ)) 1 ∧
        standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-9 : ℤ)) 1 < -(1234 : ℝ) / 100) ∧
      (-(825 : ℝ) / 100 < standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-6 : ℤ)) 1 ∧
        standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-6 : ℤ)) 1 < -(822 : ℝ) / 100)) ∧
    ((∀ dEle dVdw dPol dNp T dS : ℝ,
        deltaGMMPBSA dEle dVdw dPol dNp - fullGibbsBind dEle dVdw dPol dNp T dS = T * dS) ∧
      ∀ {N : ℕ}, 0 < N → ∀ (H : Fin N → ℝ) (α β : ℝ),
        α < 1 → 0 < sampleVar H →
        let G : Fin N → ℝ := fun i => (1 - α) * H i - β
        pearsonRp H G = 1 ∧
        datasetMSE H G = α ^ 2 * sampleVar H + (α * sampleMean H + β) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R T K C0 hK hC0
    unfold standardBindingDeltaG
    rw [Real.log_div (ne_of_gt hK) (ne_of_gt hC0), Real.log_div (ne_of_gt hC0) (ne_of_gt hK)]
    ring
  · intro R T K1 K2 C0 hR hT hK1 hK2 hC0
    have hRT : 0 < R * T := mul_pos hR hT
    unfold standardBindingDeltaG
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hlt
        exact mul_lt_mul_of_pos_left
          (Real.log_lt_log (div_pos hK1 hC0) (div_lt_div_of_pos_right hlt hC0)) hRT
      · intro hlt
        have hlog : Real.log (K1 / C0) < Real.log (K2 / C0) :=
          lt_of_mul_lt_mul_left hlt (le_of_lt hRT)
        have hdiv : K1 / C0 < K2 / C0 :=
          (Real.log_lt_log_iff (div_pos hK1 hC0) (div_pos hK2 hC0)).mp hlog
        exact (div_lt_div_iff_of_pos_right hC0).mp hdiv
    · constructor
      · intro hlt
        have hlog : Real.log (K1 / C0) < 0 := by nlinarith
        have hdiv : K1 / C0 < 1 := by
          rw [← Real.log_one] at hlog
          exact (Real.log_lt_log_iff (div_pos hK1 hC0) zero_lt_one).mp hlog
        exact (div_lt_one hC0).mp hdiv
      · intro hlt
        have hdiv : K1 / C0 < 1 := (div_lt_one hC0).mpr hlt
        have hlog : Real.log (K1 / C0) < 0 := by
          rw [← Real.log_one]
          exact Real.log_lt_log (div_pos hK1 hC0) hdiv
        nlinarith
    · have hrew : (K1 / 10) / C0 = (K1 / C0) / 10 := by ring
      rw [hrew, Real.log_div (ne_of_gt (div_pos hK1 hC0)) (by norm_num)]
      ring
  · intro R T K C0 c hK hC0 hc
    unfold standardBindingDeltaG
    refine ⟨?_, ?_⟩
    · rw [mul_div_mul_left K C0 (ne_of_gt hc)]
    · rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hK)]
      ring
  · have hlo := log_ten_gt_23_div_10
    have hhi := log_ten_lt_53_div_23
    have h9 : standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-9 : ℤ)) 1 =
        -(9 * (gasConstKcal * 300) * Real.log 10) := by
      unfold standardBindingDeltaG
      rw [div_one, Real.log_zpow]
      push_cast
      ring
    have h6 : standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-6 : ℤ)) 1 =
        -(6 * (gasConstKcal * 300) * Real.log 10) := by
      unfold standardBindingDeltaG
      rw [div_one, Real.log_zpow]
      push_cast
      ring
    have hRlo : (19872 : ℝ) / 10000000 < gasConstKcal := by
      unfold gasConstKcal avogadroSI boltzmannKcal; norm_num
    have hRhi : gasConstKcal < (19873 : ℝ) / 10000000 := by
      unfold gasConstKcal avogadroSI boltzmannKcal; norm_num
    rw [h9, h6]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  · refine ⟨fun dEle dVdw dPol dNp T dS => by unfold fullGibbsBind; ring, ?_⟩
    intro N hN H α β hα hvH
    dsimp only
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have h1α : 0 < 1 - α := by linarith
    refine ⟨?_, ?_⟩
    · have hsym : pearsonRp H (fun i => (1 - α) * H i - β) =
          pearsonRp (fun i => (1 - α) * H i + (-β)) H := by
        unfold pearsonRp
        have hnum : ∑ i : Fin N, (H i - sampleMean H) *
            ((1 - α) * H i - β - sampleMean (fun j => (1 - α) * H j - β)) =
            ∑ i : Fin N, ((1 - α) * H i + -β - sampleMean (fun j => (1 - α) * H j + -β)) *
            (H i - sampleMean H) :=
          Finset.sum_congr rfl (fun i _ => by simp only [sub_eq_add_neg]; ring)
        have hden : Real.sqrt (∑ i : Fin N, (H i - sampleMean H) ^ 2) *
            Real.sqrt (∑ i : Fin N, ((1 - α) * H i - β - sampleMean (fun j => (1 - α) * H j - β)) ^ 2) =
            Real.sqrt (∑ i : Fin N, ((1 - α) * H i + -β - sampleMean (fun j => (1 - α) * H j + -β)) ^ 2) *
            Real.sqrt (∑ i : Fin N, (H i - sampleMean H) ^ 2) := by
          simp only [sub_eq_add_neg]; ring
        rw [hnum, hden]
      rw [hsym, pearson_affine_pos hN h1α (-β) H H, pearson_self_eq_one hN H hvH]
    · unfold datasetMSE sampleVar
      have hzH := sum_sub_sampleMean hN H
      have hexp : ∑ i : Fin N, ((1 - α) * H i - β - H i) ^ 2 =
          α ^ 2 * ∑ i : Fin N, (H i - sampleMean H) ^ 2 +
          2 * α * (α * sampleMean H + β) * ∑ i : Fin N, (H i - sampleMean H) +
          (N : ℝ) * (α * sampleMean H + β) ^ 2 := by
        have hpt : ∀ i : Fin N, ((1 - α) * H i - β - H i) ^ 2 =
            α ^ 2 * (H i - sampleMean H) ^ 2 +
            2 * α * (α * sampleMean H + β) * (H i - sampleMean H) +
            (α * sampleMean H + β) ^ 2 := fun i => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hzH]
      field_simp [hN_ne]
      ring

/-! ### Suite 4: Evaluation Metrics Geometry, Law of Total Covariance & OnionNet Bound -/

/-- **Suite 4 (`Par26-32`, `Table 1`)**:
    Formalizes the statistical geometry underlying PLAS-5k evaluation:
    1. Pearson `R_p` Cauchy-Schwarz bound `|R_p| <= 1`, positive affine invariance, and exact
       negation reversal `R_p(-f, Y) = -R_p(f, Y)`.
    2. Exact no-tie Spearman rank correlation identity `pearsonRp rX rY = 1 - 6 sum d_i^2 / (n (n^2 - 1))`
       for arbitrary bijective rank permutations `Fin n -> {1, ..., n}` (`n >= 2`), implying
       `spearmanNoTie in [-1, 1]` and `sum d_i^2 <= n (n^2 - 1) / 3`.
    3. Exact unequal-class-size **Law of Total Covariance & Law of Total Variance** over any
       non-empty partition `cls : Fin N -> Fin G`, plus concrete 2-class witnesses proving
       both pooled correlation **inflation** (`0.9 > 0.5`, mirroring MM-PBSA `Table 1` vs `Par26`)
       and pooled **deflation / Simpson reversal** (`-0.25 < 0.5`, mirroring Docking deflation).
    4. Exact MSE-correlation lower bound `sampleStd Y * sqrt(1 - R_p^2) <= sampleRMSE f Y`,
       yielding for OnionNet (`Par32`: `R_p = 0.96 = 24/25`, `RMSE = 5.7 kcal/mol`) the exact
       Pythagorean target-spread upper bound `sampleStd Y <= 285/14 kcal/mol` (`< 20.36 kcal/mol`)
       and explained variance `R_p^2 = 576/625 = 92.16%`. -/
theorem solution_correlation_metrics_and_onionnet_bounds :
    (∀ {N : ℕ}, 0 < N → ∀ (a b : ℝ) (f Y : Fin N → ℝ),
      |pearsonRp f Y| ≤ 1 ∧
      (0 < a → pearsonRp (fun i => a * f i + b) Y = pearsonRp f Y) ∧
      pearsonRp (fun i => -f i) Y = -pearsonRp f Y) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (σ τ : Equiv.Perm (Fin n)),
      let rX : Fin n → ℝ := fun i => ((σ i).val : ℝ) + 1
      let rY : Fin n → ℝ := fun i => ((τ i).val : ℝ) + 1
      pearsonRp rX rY = spearmanNoTie n (rankSumSqDiff rX rY) ∧
      -1 ≤ spearmanNoTie n (rankSumSqDiff rX rY) ∧
      spearmanNoTie n (rankSumSqDiff rX rY) ≤ 1 ∧
      rankSumSqDiff rX rY ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3) ∧
    ((∀ {N G : ℕ}, 0 < N → ∀ (cls : Fin N → Fin G) (X Y : Fin N → ℝ),
        let S : Fin G → Finset (Fin N) := fun g => Finset.univ.filter (fun i => cls i = g)
        (∀ g : Fin G, 0 < (S g).card) →
        let w : Fin G → ℝ := fun g => ((S g).card : ℝ) / (N : ℝ)
        let μX : Fin G → ℝ := fun g => (∑ i ∈ S g, X i) / ((S g).card : ℝ)
        let μY : Fin G → ℝ := fun g => (∑ i ∈ S g, Y i) / ((S g).card : ℝ)
        let covG : Fin G → ℝ := fun g => (∑ i ∈ S g, (X i - μX g) * (Y i - μY g)) / ((S g).card : ℝ)
        let varX : Fin G → ℝ := fun g => (∑ i ∈ S g, (X i - μX g) ^ 2) / ((S g).card : ℝ)
        sampleMean X = stratifiedMean w μX ∧
        sampleCov X Y = stratifiedTotalCov w μX μY covG ∧
        sampleVar X = stratifiedTotalVar w μX varX) ∧
      (let w : Fin 2 → ℝ := fun _ => (1 : ℝ) / 2
        let v1 : Fin 2 → ℝ := fun _ => (1 : ℝ)
        let cHalf : Fin 2 → ℝ := fun _ => (1 : ℝ) / 2
        let mPos : Fin 2 → ℝ := fun g => if g.val = 0 then (-2 : ℝ) else 2
        let mNeg : Fin 2 → ℝ := fun g => if g.val = 0 then (-1 : ℝ) else 1
        let mNegFlip : Fin 2 → ℝ := fun g => if g.val = 0 then (1 : ℝ) else -1
        stratifiedPearson w mPos mPos v1 v1 cHalf = (9 : ℝ) / 10 ∧
        stratifiedPearson w mNeg mNegFlip v1 v1 cHalf = -(1 : ℝ) / 4)) ∧
    ((∀ {N : ℕ}, 0 < N → ∀ (f Y : Fin N → ℝ),
        0 < sampleVar f → 0 < sampleVar Y →
        sampleStd Y * Real.sqrt (1 - pearsonRp f Y ^ 2) ≤ sampleRMSE f Y) ∧
      (∀ {N : ℕ}, 0 < N → ∀ (f Y : Fin N → ℝ),
        0 < sampleVar f → 0 < sampleVar Y →
        pearsonRp f Y = witnessKorlepara2022.onionNetRp →
        sampleRMSE f Y = witnessKorlepara2022.onionNetRMSE →
        witnessKorlepara2022.onionNetRp ^ 2 = (576 : ℝ) / 625 ∧
        sampleStd Y ≤ (285 : ℝ) / 14)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN a b f Y
    exact ⟨pearson_abs_le_one f Y, fun ha => pearson_affine_pos hN ha b f Y,
      pearson_neg_left hN f Y⟩
  · intro n hn σ τ
    dsimp only
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hn2_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      nlinarith
    have hmean_perm : ∀ π : Equiv.Perm (Fin n),
        sampleMean (fun i => ((π i).val : ℝ) + 1) = ((n : ℝ) + 1) / 2 := by
      intro π
      unfold sampleMean
      have hre : ∑ i : Fin n, (((π i).val : ℝ) + 1) = ∑ k : Fin n, ((k.val : ℝ) + 1) :=
        Equiv.sum_comp π (fun k : Fin n => ((k.val : ℝ) + 1))
      rw [hre]
      have hs := fin_sum_succ_eq n
      field_simp [hn_ne]
      linarith
    have hss_perm : ∀ π : Equiv.Perm (Fin n),
        ∑ i : Fin n, (((π i).val : ℝ) + 1 - sampleMean (fun j => ((π j).val : ℝ) + 1)) ^ 2 =
          (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
      intro π
      rw [hmean_perm π]
      have hre : ∑ i : Fin n, (((π i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 =
          ∑ k : Fin n, ((k.val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 :=
        Equiv.sum_comp π (fun k : Fin n => ((k.val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2)
      rw [hre]
      have hpt : ∀ k : Fin n, ((k.val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 =
          ((k.val : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) * ((k.val : ℝ) + 1) +
            (((n : ℝ) + 1) / 2) ^ 2 := fun k => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs1 := fin_sum_succ_eq n
      have hs2 := fin_sum_succ_sq_eq n
      nlinarith
    have hmeanX := hmean_perm σ
    have hmeanY := hmean_perm τ
    have hssX := hss_perm σ
    have hssY := hss_perm τ
    have hcov_diff : 2 * ∑ i : Fin n,
        (((σ i).val : ℝ) + 1 - sampleMean (fun j => ((σ j).val : ℝ) + 1)) *
        (((τ i).val : ℝ) + 1 - sampleMean (fun j => ((τ j).val : ℝ) + 1)) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 -
        rankSumSqDiff (fun i => ((σ i).val : ℝ) + 1) (fun i => ((τ i).val : ℝ) + 1) := by
      unfold rankSumSqDiff
      have hpt : ∀ i : Fin n,
          ((((σ i).val : ℝ) + 1) - (((τ i).val : ℝ) + 1)) ^ 2 =
          (((σ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 +
          (((τ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 -
          2 * ((((σ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
               (((τ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2)) := fun i => by ring
      have hsum : ∑ i : Fin n, ((((σ i).val : ℝ) + 1) - (((τ i).val : ℝ) + 1)) ^ 2 =
          ∑ i : Fin n, (((σ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 +
          ∑ i : Fin n, (((τ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 -
          2 * ∑ i : Fin n, (((σ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
            (((τ i).val : ℝ) + 1 - ((n : ℝ) + 1) / 2) := by
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hmeanX] at hssX ⊢
      rw [hmeanY] at hssY ⊢
      linarith
    have hrp_eq : pearsonRp (fun i => ((σ i).val : ℝ) + 1) (fun i => ((τ i).val : ℝ) + 1) =
        spearmanNoTie n (rankSumSqDiff (fun i => ((σ i).val : ℝ) + 1) (fun i => ((τ i).val : ℝ) + 1)) := by
      unfold pearsonRp spearmanNoTie
      rw [hssX, hssY, Real.mul_self_sqrt (by positivity)]
      have hn2_sub_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
        nlinarith
      field_simp [hn_ne, hn2_sub_ne]
      linarith
    have habs := pearson_abs_le_one (fun i => ((σ i).val : ℝ) + 1) (fun i => ((τ i).val : ℝ) + 1)
    rw [hrp_eq, abs_le] at habs
    refine ⟨hrp_eq, habs.1, habs.2, ?_⟩
    have hlow := habs.1
    unfold spearmanNoTie at hlow
    have hmul := (div_le_iff₀ hn2_pos).mp (by linarith :
      6 * rankSumSqDiff (fun i => ((σ i).val : ℝ) + 1) (fun i => ((τ i).val : ℝ) + 1) /
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) ≤ 2)
    linarith
  · refine ⟨?_, ?_⟩
    · intro N G hN cls X Y S hcard w μX μY covG varX
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hpart : ∀ F : Fin N → ℝ, ∑ i : Fin N, F i = ∑ g : Fin G, ∑ i ∈ S g, F i := by
        intro F
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (cls i)) F
      have hmean_eq : sampleMean X = stratifiedMean w μX := by
        unfold sampleMean stratifiedMean
        rw [hpart X]
        have hterm : ∀ g : Fin G, w g * μX g = (∑ i ∈ S g, X i) / (N : ℝ) := by
          intro g
          have hc_ne : ((S g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hcard g))
          dsimp only [w, μX]
          field_simp [hc_ne, hN_ne]
        simp_rw [hterm, ← Finset.sum_div]
      have hmeanY_eq : sampleMean Y = stratifiedMean w μY := by
        unfold sampleMean stratifiedMean
        rw [hpart Y]
        have hterm : ∀ g : Fin G, w g * μY g = (∑ i ∈ S g, Y i) / (N : ℝ) := by
          intro g
          have hc_ne : ((S g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hcard g))
          dsimp only [w, μY]
          field_simp [hc_ne, hN_ne]
        simp_rw [hterm, ← Finset.sum_div]
      have hcov_eq : sampleCov X Y = stratifiedTotalCov w μX μY covG := by
        unfold sampleCov stratifiedTotalCov
        rw [hpart (fun i => (X i - sampleMean X) * (Y i - sampleMean Y)), hmean_eq, hmeanY_eq]
        have hfib : ∀ g : Fin G,
            ∑ i ∈ S g, (X i - stratifiedMean w μX) * (Y i - stratifiedMean w μY) =
            (∑ i ∈ S g, (X i - μX g) * (Y i - μY g)) +
            ((S g).card : ℝ) * (μX g - stratifiedMean w μX) * (μY g - stratifiedMean w μY) := by
          intro g
          have hc_ne : ((S g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hcard g))
          have hzXg : ∑ i ∈ S g, (X i - μX g) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            dsimp only [μX]
            field_simp [hc_ne]; ring
          have hzYg : ∑ i ∈ S g, (Y i - μY g) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            dsimp only [μY]
            field_simp [hc_ne]; ring
          have hpt : ∀ i ∈ S g,
              (X i - stratifiedMean w μX) * (Y i - stratifiedMean w μY) =
              (X i - μX g) * (Y i - μY g) +
              (μY g - stratifiedMean w μY) * (X i - μX g) +
              (μX g - stratifiedMean w μX) * (Y i - μY g) +
              (μX g - stratifiedMean w μX) * (μY g - stratifiedMean w μY) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hzXg, hzYg,
            Finset.sum_const, nsmul_eq_mul]
          ring
        simp_rw [hfib]
        rw [Finset.sum_add_distrib, add_div, Finset.sum_div, Finset.sum_div]
        congr 1
        · refine Finset.sum_congr rfl (fun g _ => ?_)
          have hc_ne : ((S g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hcard g))
          dsimp only [w, covG]
          field_simp [hc_ne, hN_ne]
        · refine Finset.sum_congr rfl (fun g _ => ?_)
          dsimp only [w]
          field_simp [hN_ne]
      have hvar_eq : sampleVar X = stratifiedTotalVar w μX varX := by
        have hself : sampleVar X = sampleCov X X := by
          unfold sampleVar sampleCov
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hself]
        have hcovX : sampleCov X X =
            stratifiedTotalCov w μX μX (fun g => (∑ i ∈ S g, (X i - μX g) * (X i - μX g)) / ((S g).card : ℝ)) := by
          unfold sampleCov stratifiedTotalCov
          rw [hpart (fun i => (X i - sampleMean X) * (X i - sampleMean X)), hmean_eq]
          have hfib : ∀ g : Fin G,
              ∑ i ∈ S g, (X i - stratifiedMean w μX) * (X i - stratifiedMean w μX) =
              (∑ i ∈ S g, (X i - μX g) * (X i - μX g)) +
              ((S g).card : ℝ) * (μX g - stratifiedMean w μX) * (μX g - stratifiedMean w μX) := by
            intro g
            have hc_ne : ((S g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hcard g))
            have hzXg : ∑ i ∈ S g, (X i - μX g) = 0 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              dsimp only [μX]
              field_simp [hc_ne]; ring
            have hpt : ∀ i ∈ S g,
                (X i - stratifiedMean w μX) * (X i - stratifiedMean w μX) =
                (X i - μX g) * (X i - μX g) +
                2 * (μX g - stratifiedMean w μX) * (X i - μX g) +
                (μX g - stratifiedMean w μX) * (μX g - stratifiedMean w μX) := fun _ _ => by ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, hzXg, Finset.sum_const, nsmul_eq_mul]
            ring
          simp_rw [hfib]
          rw [Finset.sum_add_distrib, add_div, Finset.sum_div, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl (fun g _ => ?_)
            have hc_ne : ((S g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hcard g))
            dsimp only [w]
            field_simp [hc_ne, hN_ne]
          · refine Finset.sum_congr rfl (fun g _ => ?_)
            dsimp only [w]
            field_simp [hN_ne]
        rw [hcovX]
        unfold stratifiedTotalCov stratifiedTotalVar
        congr 1
        · refine Finset.sum_congr rfl (fun g _ => ?_)
          dsimp only [varX]
          congr 2
          exact Finset.sum_congr rfl (fun i _ => by ring)
        · exact Finset.sum_congr rfl (fun g _ => by ring)
      exact ⟨hmean_eq, hcov_eq, hvar_eq⟩
    · dsimp only
      unfold stratifiedPearson stratifiedTotalCov stratifiedTotalVar stratifiedMean
      simp only [Fin.sum_univ_two]
      norm_num
  · refine ⟨?_, ?_⟩
    · intro N hN f Y hvf hvY
      have hdecomp := mse_calibration_decomp hN f Y hvf hvY
      have hbound : sampleVar Y * (1 - pearsonRp f Y ^ 2) ≤ datasetMSE f Y := by
        nlinarith [sq_nonneg (sampleStd f - pearsonRp f Y * sampleStd Y),
          sq_nonneg (sampleMean Y - sampleMean f)]
      have h1r : 0 ≤ 1 - pearsonRp f Y ^ 2 := by
        have habs := pearson_abs_le_one f Y
        rw [abs_le] at habs
        nlinarith
      unfold sampleRMSE sampleStd
      rw [← Real.sqrt_mul (le_of_lt hvY)]
      exact Real.sqrt_le_sqrt hbound
    · intro N hN f Y hvf hvY hrp hrmse
      have hdecomp := mse_calibration_decomp hN f Y hvf hvY
      have hbound : sampleVar Y * (1 - pearsonRp f Y ^ 2) ≤ datasetMSE f Y := by
        nlinarith [sq_nonneg (sampleStd f - pearsonRp f Y * sampleStd Y),
          sq_nonneg (sampleMean Y - sampleMean f)]
      have h1r : 0 ≤ 1 - pearsonRp f Y ^ 2 := by
        rw [hrp]; unfold witnessKorlepara2022; norm_num
      have hle : sampleStd Y * Real.sqrt (1 - pearsonRp f Y ^ 2) ≤ sampleRMSE f Y := by
        unfold sampleRMSE sampleStd
        rw [← Real.sqrt_mul (le_of_lt hvY)]
        exact Real.sqrt_le_sqrt hbound
      rw [hrp, hrmse] at hle
      have hpyth : Real.sqrt (1 - witnessKorlepara2022.onionNetRp ^ 2) = (7 : ℝ) / 25 := by
        unfold witnessKorlepara2022
        rw [show (1 : ℝ) - ((96 : ℝ) / 100) ^ 2 = ((7 : ℝ) / 25) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hpyth] at hle
      unfold witnessKorlepara2022 at hle ⊢
      refine ⟨by norm_num, ?_⟩
      linarith

/-! ### Suite 5: Table 1 (7 Enzyme Classes) & Multi-Benchmark Quantitative Audit -/

/-- **Suite 5 (`Table 1`, `Par26-32`)**:
    Complete exact quantitative audit of all published benchmarks in `PMC9451116.xml`:
    1. Exact `Table 1` 7-class count sum `= 2000` (`40%` of `5000` PLAS-5k complexes).
    2. Exact 6/7-class (`1727/2000 = 86.35%`) MM-PBSA strict superiority over AutoDock Vina
       for both `R_p` and `R_s`, contrasted with the Oxido-reductases reversal (`273/2000 = 13.65%`:
       `-0.150` in `R_p`, `-0.085` in `R_s`), and peak gains on Hydrolase (`+0.275` `R_p`, `+0.313` `R_s`).
    3. Exact sample-size-weighted within-class means vs. pooled `Par26` correlations, proving
       that between-class aggregation inflates MM-PBSA (`+0.050594` `R_p`) while deflating
       Docking (`-0.0362705` `R_p`), accounting for `173729/400000 = 43.43225%` (`> 43%`) of
       the pooled `+0.200` `R_p` gain and `34579/104000 > 33.2%` of the pooled `+0.208` `R_s` gain.
    4. Exact target-specific gains on HIV-1 protease (`Delta R_p = +0.27`, `Delta R_s = +0.59`,
       `R_s` ratio `68/9 > 7.5`) and Tuberculosis (`Delta R_p = +0.32`, `Delta R_s = +0.21`),
       plus OnionNet 10-fold CV split accounting (`4500` train / `500` test per fold). -/
theorem solution_table1_and_benchmarks_quantitative_audit :
    (∑ c : Fin 7, table1Count c = 2000 ∧
      (2000 : ℝ) / (witnessKorlepara2022.totalComplexes : ℝ) = (2 : ℝ) / 5) ∧
    ((∀ c : Fin 7, c.val ≠ 2 →
        table1RpDock c < table1RpMMPBSA c ∧ table1RsDock c < table1RsMMPBSA c) ∧
      table1RpMMPBSA ⟨2, by decide⟩ - table1RpDock ⟨2, by decide⟩ = -(15 : ℝ) / 100 ∧
      table1RsMMPBSA ⟨2, by decide⟩ - table1RsDock ⟨2, by decide⟩ = -(85 : ℝ) / 1000 ∧
      table1RpMMPBSA ⟨1, by decide⟩ - table1RpDock ⟨1, by decide⟩ = (275 : ℝ) / 1000 ∧
      table1RsMMPBSA ⟨1, by decide⟩ - table1RsDock ⟨1, by decide⟩ = (313 : ℝ) / 1000 ∧
      (∑ c : Fin 7, if c.val ≠ 2 then table1Count c else 0) = 1727) ∧
    (let w : Fin 7 → ℝ := fun c => (table1Count c : ℝ) / 2000
      let wRpDock := stratifiedMean w table1RpDock
      let wRsDock := stratifiedMean w table1RsDock
      let wRpMM := stratifiedMean w table1RpMMPBSA
      let wRsMM := stratifiedMean w table1RsMMPBSA
      wRpDock = (842541 : ℝ) / 2000000 ∧
      wRsDock = (165129 : ℝ) / 400000 ∧
      wRpMM = (267203 : ℝ) / 500000 ∧
      wRsMM = (1103329 : ℝ) / 2000000 ∧
      witnessKorlepara2022.pooledRpDock < wRpDock ∧
      wRpMM < witnessKorlepara2022.pooledRpMMPBSA ∧
      ((witnessKorlepara2022.pooledRpMMPBSA - witnessKorlepara2022.pooledRpDock) - (wRpMM - wRpDock)) /
        (witnessKorlepara2022.pooledRpMMPBSA - witnessKorlepara2022.pooledRpDock) =
          (173729 : ℝ) / 400000 ∧
      ((witnessKorlepara2022.pooledRsMMPBSA - witnessKorlepara2022.pooledRsDock) - (wRsMM - wRsDock)) /
        (witnessKorlepara2022.pooledRsMMPBSA - witnessKorlepara2022.pooledRsDock) =
          (34579 : ℝ) / 104000) ∧
    (witnessKorlepara2022.hivRpMMPBSA - witnessKorlepara2022.hivRpDock = (27 : ℝ) / 100 ∧
      witnessKorlepara2022.hivRsMMPBSA - witnessKorlepara2022.hivRsDock = (59 : ℝ) / 100 ∧
      witnessKorlepara2022.hivRsMMPBSA / witnessKorlepara2022.hivRsDock = (68 : ℝ) / 9 ∧
      witnessKorlepara2022.tbRpMMPBSA - witnessKorlepara2022.tbRpDock = (32 : ℝ) / 100 ∧
      witnessKorlepara2022.tbRsMMPBSA - witnessKorlepara2022.tbRsDock = (21 : ℝ) / 100 ∧
      witnessKorlepara2022.totalComplexes / witnessKorlepara2022.onionNetFolds = 500 ∧
      9 * (witnessKorlepara2022.totalComplexes / witnessKorlepara2022.onionNetFolds) = 4500) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    unfold witnessKorlepara2022; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
    · intro c hc
      fin_cases c <;> try contradiction
      all_goals (unfold table1RpDock table1RpMMPBSA table1RsDock table1RsMMPBSA; norm_num)
    · unfold table1RpMMPBSA table1RpDock; norm_num
    · unfold table1RsMMPBSA table1RsDock; norm_num
    · unfold table1RpMMPBSA table1RpDock; norm_num
    · unfold table1RsMMPBSA table1RsDock; norm_num
  · dsimp only
    unfold stratifiedMean table1Count table1RpDock table1RsDock table1RpMMPBSA table1RsMMPBSA
      witnessKorlepara2022
    simp only [Fin.sum_univ_seven]
    norm_num
  · unfold witnessKorlepara2022
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩

/-! ### Suite 6: Verbatim Published Errata Audit (`PMC9451116.xml`) -/

/-- **Suite 6 (Verbatim Published Errata Audited Directly in `PMC9451116.xml`)**:
    Formally proves counterexamples and exact analytical corrections for all genuine verbatim
    mathematical, thermodynamic, and protocol errata in Korlepara et al. (2022):
    1. **Erratum 1a (`Par24`, `Equ4` — Sign & Reciprocal Contradiction)**:
       Verbatim `Delta G_expt = -k_B T ln K_i = -k_B T ln(1 / K_d)` holds iff `K_i * K_d = 1`
       (conflating dissociation `K_i` with association `1/K_d`). Under `K_i = K_d = K > 0`, the
       two sides are exact negatives agreeing iff `K = 1`; for all sub-molar binders `0 < K < 1`,
       the middle expression gives the wrong positive sign, reverses potency order, creates a
       `> 24.70 kcal/mol` molar gap at `1 nM, 300 K`, flips pure-`K_i` `R_p` to `-1`, and
       collapses a balanced symmetric `K_i/K_d` mixture to `R_p = 0`.
    2. **Erratum 1b (`Par24`, `Equ4` — Boltzmann `k_B` vs. Molar `R = N_A k_B` & Omitted `C^0`)**:
       Using `k_B` instead of `R = N_A k_B` introduces an exact Avogadro-constant factor
       `N_A = 6.02214076 * 10^23 > 6 * 10^23` against PLAS-5k molar `kcal/mol` energies
       (`|true| > 12.34 kcal/mol` vs. `|k_B term| < 2.1 * 10^-23 kcal/molecule` at `1 nM, 300 K`),
       and omitting `C^0 = 1 M` shifts `R T ln K` by `6 R T ln 10 in (8.22, 8.25) kcal/mol`
       under `M -> uM` concentration rescaling.
    3. **Erratum 2 (`Par17`, `Equ1` — Omitted Conformational Entropy `-T Delta S`)**:
       Defining `Delta G_MM-PBSA = Delta E_MM + Delta G_Sol` omits `-T Delta S`, causing
       strict binding over-stabilization whenever `Delta S < 0` and strictly positive RMSE
       even under zero-noise linear enthalpy-entropy compensation (`alpha = 1/2, beta = 0`).
    4. **Erratum 3 (`Par13` vs. `Par15` — Minimization Step-Schedule Discrepancy)**:
       `Par13`'s 3-phase / 12-stage schedule (mislabeled two steps) gives `12,000 != 40,000`
       steps at `1,000`/stage and requires an unstated `3,800` steps per halving stage to
       reconcile with `Par15`'s `40,000`-step minimization. -/
theorem solution_verbatim_published_errata_audit :
    -- Erratum 1a: Sign & reciprocal contradiction in Eq. 4
    ((∀ kB T Ki Kd : ℝ, 0 < kB → 0 < T → 0 < Ki → 0 < Kd →
        (eq4VerbatimMiddle kB T Ki = eq4VerbatimRight kB T Kd ↔ Ki * Kd = 1)) ∧
      (∀ kB T K : ℝ, 0 < kB → 0 < T → 0 < K →
        eq4VerbatimMiddle kB T K = -eq4VerbatimRight kB T K ∧
        (eq4VerbatimMiddle kB T K = eq4VerbatimRight kB T K ↔ K = 1)) ∧
      (∀ kB T K1 K2 : ℝ, 0 < kB → 0 < T → 0 < K1 → K1 < K2 → K2 < 1 →
        eq4VerbatimRight kB T K1 < 0 ∧
        0 < eq4VerbatimMiddle kB T K1 ∧
        eq4VerbatimMiddle kB T K2 < eq4VerbatimMiddle kB T K1 ∧
        eq4VerbatimMiddle kB T K1 - eq4VerbatimRight kB T K1 = 2 * kB * T * (-Real.log K1)) ∧
      ((2468 : ℝ) / 100 <
          eq4VerbatimMiddle gasConstKcal 300 ((10 : ℝ) ^ (-9 : ℤ)) -
          eq4VerbatimRight gasConstKcal 300 ((10 : ℝ) ^ (-9 : ℤ))) ∧
      (∀ {N : ℕ}, 0 < N → ∀ (R T : ℝ) (Ki : Fin N → ℝ),
        0 < R → 0 < T → (∀ i, 0 < Ki i) →
        0 < sampleVar (fun i => standardBindingDeltaG R T (Ki i) 1) →
        pearsonRp (fun i => eq4VerbatimMiddle R T (Ki i))
          (fun i => standardBindingDeltaG R T (Ki i) 1) = -1) ∧
      (let trueDG : Fin 4 → ℝ := fun i =>
          if i.val = 0 then (-12 : ℝ) else if i.val = 1 then (-6 : ℝ)
          else if i.val = 2 then (-12 : ℝ) else (-6 : ℝ)
        let mixedEq4 : Fin 4 → ℝ := fun i =>
          if i.val = 0 then (12 : ℝ) else if i.val = 1 then (6 : ℝ)
          else if i.val = 2 then (-12 : ℝ) else (-6 : ℝ)
        pearsonRp mixedEq4 trueDG = 0)) ∧
    -- Erratum 1b: Boltzmann k_B vs molar R = N_A k_B and omitted standard state C^0 = 1 M
    ((∀ kB T K : ℝ, 0 < kB → 0 < T → 0 < K → K ≠ 1 →
        standardBindingDeltaG (avogadroSI * kB) T K 1 / eq4VerbatimRight kB T K = avogadroSI) ∧
      (6 : ℝ) * (10 : ℝ) ^ (23 : ℕ) < avogadroSI ∧
      (1234 : ℝ) / 100 < |standardBindingDeltaG gasConstKcal 300 ((10 : ℝ) ^ (-9 : ℤ)) 1| ∧
      |eq4VerbatimRight boltzmannKcal 300 ((10 : ℝ) ^ (-9 : ℤ))| <
        (21 : ℝ) / (10 : ℝ) ^ (24 : ℕ) ∧
      ((822 : ℝ) / 100 <
          gasConstKcal * 300 * Real.log ((10 : ℝ) ^ (6 : ℕ)) ∧
        gasConstKcal * 300 * Real.log ((10 : ℝ) ^ (6 : ℕ)) < (825 : ℝ) / 100)) ∧
    -- Erratum 2: Omitted conformational entropy -T Delta S in Eq. 1
    ((∀ dEle dVdw dPol dNp T dS : ℝ, 0 < T → dS < 0 →
        deltaGMMPBSA dEle dVdw dPol dNp < fullGibbsBind dEle dVdw dPol dNp T dS) ∧
      ∀ {N : ℕ}, 0 < N → ∀ (H : Fin N → ℝ),
        0 < sampleVar H →
        let G : Fin N → ℝ := fun i => (1 / 2 : ℝ) * H i
        pearsonRp H G = 1 ∧ 0 < sampleRMSE H G) ∧
    -- Erratum 3: Par13 vs Par15 minimization step-schedule discrepancy
    (1000 + 10 * 1000 + 1000 = 12000 ∧
      (12000 : ℕ) ≠ 40000 ∧
      ∀ s : ℕ, 1000 + 10 * s + 1000 = 40000 ↔ s = 3800) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Erratum 1a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro kB T Ki Kd hkB hT hKi hKd
      have hkT_ne : kB * T ≠ 0 := ne_of_gt (mul_pos hkB hT)
      unfold eq4VerbatimMiddle eq4VerbatimRight
      rw [Real.log_div one_ne_zero (ne_of_gt hKd), Real.log_one, zero_sub]
      constructor
      · intro heq
        have hlog : Real.log Ki = -Real.log Kd := by
          have h1 : kB * T * Real.log Ki = kB * T * (-Real.log Kd) := by linarith
          exact mul_left_cancel₀ hkT_ne h1
        have hsum : Real.log (Ki * Kd) = 0 := by
          rw [Real.log_mul (ne_of_gt hKi) (ne_of_gt hKd)]; linarith
        have hmul_pos : 0 < Ki * Kd := mul_pos hKi hKd
        have := congrArg Real.exp hsum
        rwa [Real.exp_log hmul_pos, Real.exp_zero] at this
      · intro hprod
        have hsum : Real.log Ki + Real.log Kd = 0 := by
          rw [← Real.log_mul (ne_of_gt hKi) (ne_of_gt hKd), hprod, Real.log_one]
        have hlog : Real.log Ki = -Real.log Kd := by linarith
        rw [hlog]
    · intro kB T K hkB hT hK
      have hkT_ne : kB * T ≠ 0 := ne_of_gt (mul_pos hkB hT)
      unfold eq4VerbatimMiddle eq4VerbatimRight
      rw [Real.log_div one_ne_zero (ne_of_gt hK), Real.log_one, zero_sub]
      refine ⟨by ring, ?_⟩
      constructor
      · intro heq
        have hlog0 : Real.log K = 0 := by
          have h1 : kB * T * Real.log K = 0 := by linarith
          exact (mul_eq_zero.mp h1).resolve_left hkT_ne
        have := congrArg Real.exp hlog0
        rwa [Real.exp_log hK, Real.exp_zero] at this
      · intro hK1; rw [hK1, Real.log_one]; ring
    · intro kB T K1 K2 hkB hT hK1 h12 h2lt1
      have hkT : 0 < kB * T := mul_pos hkB hT
      have hK2 : 0 < K2 := lt_trans hK1 h12
      have hK1lt1 : K1 < 1 := lt_trans h12 h2lt1
      have hlog1 : Real.log K1 < 0 := Real.log_neg hK1 hK1lt1
      have hlog12 : Real.log K1 < Real.log K2 := Real.log_lt_log hK1 h12
      unfold eq4VerbatimMiddle eq4VerbatimRight
      rw [Real.log_div one_ne_zero (ne_of_gt hK1), Real.log_one, zero_sub]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by ring⟩
    · have hlo := log_ten_gt_23_div_10
      have hRlo : (19872 : ℝ) / 10000000 < gasConstKcal := by
        unfold gasConstKcal avogadroSI boltzmannKcal; norm_num
      unfold eq4VerbatimMiddle eq4VerbatimRight
      have hpos : (0 : ℝ) < (10 : ℝ) ^ (-9 : ℤ) := zpow_pos (by norm_num) (-9)
      rw [Real.log_div one_ne_zero (ne_of_gt hpos), Real.log_one, zero_sub, Real.log_zpow]
      push_cast
      nlinarith
    · intro N hN R T Ki _ _ _ hv
      have hneg : (fun i : Fin N => eq4VerbatimMiddle R T (Ki i)) =
          (fun i : Fin N => -standardBindingDeltaG R T (Ki i) 1) := by
        funext i
        unfold eq4VerbatimMiddle standardBindingDeltaG
        rw [div_one]
      rw [hneg, pearson_neg_left hN, pearson_self_eq_one hN _ hv]
    · dsimp only
      unfold pearsonRp sampleMean
      simp only [Fin.sum_univ_four]
      norm_num
  · -- Erratum 1b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro kB T K hkB hT hK hK1
      unfold standardBindingDeltaG eq4VerbatimRight
      rw [div_one, Real.log_div one_ne_zero (ne_of_gt hK), Real.log_one, zero_sub]
      have hlog_ne : Real.log K ≠ 0 := fun h => hK1 (by
        have := congrArg Real.exp h; rwa [Real.exp_log hK, Real.exp_zero] at this)
      have hkB_ne : kB ≠ 0 := ne_of_gt hkB
      have hT_ne : T ≠ 0 := ne_of_gt hT
      field_simp [hkB_ne, hT_ne, hlog_ne]
    · unfold avogadroSI; norm_num
    · have hlo := log_ten_gt_23_div_10
      have hRlo : (19872 : ℝ) / 10000000 < gasConstKcal := by
        unfold gasConstKcal avogadroSI boltzmannKcal; norm_num
      unfold standardBindingDeltaG
      rw [div_one, Real.log_zpow]
      push_cast
      have hneg : gasConstKcal * 300 * ((-9 : ℝ) * Real.log 10) < -(1234 : ℝ) / 100 := by
        nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · have hhi := log_ten_lt_53_div_23
      have hlo := log_ten_gt_23_div_10
      have hkB_pos : 0 < boltzmannKcal := by unfold boltzmannKcal; positivity
      have hkB_hi : boltzmannKcal < (3300 : ℝ) / (10 : ℝ) ^ (30 : ℕ) := by
        unfold boltzmannKcal; norm_num
      unfold eq4VerbatimRight
      have hpos : (0 : ℝ) < (10 : ℝ) ^ (-9 : ℤ) := zpow_pos (by norm_num) (-9)
      rw [Real.log_div one_ne_zero (ne_of_gt hpos), Real.log_one, zero_sub, Real.log_zpow]
      push_cast
      have hneg : -(boltzmannKcal * 300 * -((-9 : ℝ) * Real.log 10)) < 0 := by nlinarith
      rw [abs_of_neg hneg]
      nlinarith
    · have hlo := log_ten_gt_23_div_10
      have hhi := log_ten_lt_53_div_23
      have hRlo : (19872 : ℝ) / 10000000 < gasConstKcal := by
        unfold gasConstKcal avogadroSI boltzmannKcal; norm_num
      have hRhi : gasConstKcal < (19873 : ℝ) / 10000000 := by
        unfold gasConstKcal avogadroSI boltzmannKcal; norm_num
      rw [Real.log_pow]
      push_cast
      constructor <;> nlinarith
  · -- Erratum 2
    refine ⟨fun dEle dVdw dPol dNp T dS hT hdS => by unfold fullGibbsBind; nlinarith, ?_⟩
    intro N hN H hvH
    dsimp only
    have hcomp := solution_binding_thermodynamics_and_enthalpy_entropy.2.2.2.2.2 hN H (1 / 2) 0
      (by norm_num) hvH
    have hGeq : (fun i : Fin N => (1 / 2 : ℝ) * H i) =
        (fun i : Fin N => (1 - (1 / 2 : ℝ)) * H i - 0) := by
      funext i; ring
    rw [hGeq]
    refine ⟨hcomp.1, ?_⟩
    unfold sampleRMSE
    rw [hcomp.2]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ((1 / 2 : ℝ) * sampleMean H + 0)])
  · -- Erratum 3
    refine ⟨by decide, by decide, fun s => by omega⟩

end

end BioProblems.PLAS5kMMPBSABindingEnergy
