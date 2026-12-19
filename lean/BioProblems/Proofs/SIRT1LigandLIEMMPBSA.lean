import BioProblems.Statements.SIRT1LigandLIEMMPBSA

/-!
# Formal Proofs for Comparative LIE and MM/PBSA Study on SIRT1-Ligand Binding Free Energy

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata (audited directly against `PMC6759767.xml`,
`eq01.jpg`-`eq13.jpg`, Table 1 `ci9b00609_0007.jpg`-`0009.jpg`, Tables 2-3, and Figures 1, 4, 6)
for:

Eko Aditya Rifai, Marc van Dijk, Nico P. E. Vermeulen, Arry Yanuar & Daan P. Geerke (2019),
*A Comparative Linear Interaction Energy and MM/PBSA Study on SIRT1-Ligand Binding Free Energy
Calculation*, *Journal of Chemical Information and Modeling* 59(9), 4018-4033,
DOI:10.1021/acs.jcim.9b00609, PMID:31461271, PMCID:PMC6759767.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO `native_decide`, ZERO warnings
under `-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.SIRT1LigandLIEMMPBSA

noncomputable section

open Finset

/-! ### Auxiliary Lemmas: Exact Table 1 Moments, Calculus, Entropy, Electrostatics & Statistics -/

private lemma table1_sum :
    ∑ i : Fin 27, table1DgExp i = -(11193 : ℝ) / 10 := by
  unfold table1DgExp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

private lemma table1_mean :
    sampleMean table1DgExp = -(3731 : ℝ) / 90 := by
  unfold sampleMean
  rw [table1_sum]
  norm_num

private lemma table1_var :
    sampleVar table1DgExp = (135283 : ℝ) / 4050 := by
  unfold sampleVar
  rw [table1_mean]
  unfold table1DgExp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

private lemma table1_bounds (i : Fin 27) :
    -(503 : ℝ) / 10 ≤ table1DgExp i ∧ table1DgExp i ≤ -(293 : ℝ) / 10 := by
  fin_cases i <;> unfold table1DgExp <;> norm_num

private lemma exp_eight_point_four_gt_4000 :
    (4000 : ℝ) < Real.exp ((84 : ℝ) / 10) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hpow8 : (Real.exp 1) ^ 8 = Real.exp 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow8] at h1
  have h2 : (14 : ℝ) / 10 ≤ Real.exp ((4 : ℝ) / 10) := by
    have h := Real.add_one_le_exp ((4 : ℝ) / 10)
    linarith
  have hmul1 : (2.7182818283 : ℝ) ^ 8 * ((14 : ℝ) / 10) <
      Real.exp 8 * ((14 : ℝ) / 10) :=
    mul_lt_mul_of_pos_right h1 (by norm_num)
  have hmul2 : Real.exp 8 * ((14 : ℝ) / 10) ≤ Real.exp 8 * Real.exp ((4 : ℝ) / 10) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos 8))
  have hmul : (2.7182818283 : ℝ) ^ 8 * ((14 : ℝ) / 10) < Real.exp ((84 : ℝ) / 10) := by
    have hsum : Real.exp 8 * Real.exp ((4 : ℝ) / 10) = Real.exp ((84 : ℝ) / 10) := by
      rw [← Real.exp_add]; norm_num
    linarith
  have hnum : (4000 : ℝ) < (2.7182818283 : ℝ) ^ 8 * ((14 : ℝ) / 10) := by
    norm_num
  linarith

private lemma sum_centered_eq_zero {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ∑ i : Fin N, (x i - sampleMean x) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold sampleMean
  field_simp [hN0]
  ring

private lemma sampleMean_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (x : Fin N → ℝ) :
    sampleMean (fun i => a * x i + b) = a * sampleMean x + b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

private lemma sampleVar_nonneg {N : ℕ} (x : Fin N → ℝ) :
    0 ≤ sampleVar x := by
  unfold sampleVar
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

private lemma sampleVar_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (x : Fin N → ℝ) :
    sampleVar (fun i => a * x i + b) = a ^ 2 * sampleVar x := by
  unfold sampleVar
  have hm := sampleMean_affine hN a b x
  have hterm : ∑ i : Fin N, ((a * x i + b) - sampleMean (fun j => a * x j + b)) ^ 2 =
      a ^ 2 * ∑ i : Fin N, (x i - sampleMean x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm]; ring
  rw [hterm]; ring

private lemma sampleCov_affine_left {N : ℕ} (hN : 0 < N) (a b : ℝ) (x y : Fin N → ℝ) :
    sampleCov (fun i => a * x i + b) y = a * sampleCov x y := by
  unfold sampleCov
  have hm := sampleMean_affine hN a b x
  have hterm : ∑ i : Fin N, ((a * x i + b) - sampleMean (fun j => a * x j + b)) *
      (y i - sampleMean y) = a * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm]; ring
  rw [hterm]; ring

private lemma sampleCov_sq_le_mul_var {N : ℕ} (x y : Fin N → ℝ) :
    (sampleCov x y) ^ 2 ≤ sampleVar x * sampleVar y := by
  unfold sampleCov sampleVar
  have hcs : (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 ≤
      (∑ i : Fin N, (x i - sampleMean x) ^ 2) * (∑ i : Fin N, (y i - sampleMean y) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => x i - sampleMean x) (fun i => y i - sampleMean y)
  have hNinv : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcs hNinv
  linarith [show ((N : ℝ)⁻¹ * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 by ring,
    show ((N : ℝ)⁻¹ * ∑ i : Fin N, (x i - sampleMean x) ^ 2) *
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (y i - sampleMean y) ^ 2) =
      ((N : ℝ)⁻¹) ^ 2 * ((∑ i : Fin N, (x i - sampleMean x) ^ 2) *
      (∑ i : Fin N, (y i - sampleMean y) ^ 2)) by ring]

private lemma hasDerivAt_sinh_local (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2)
      ((Real.exp t - Real.exp (-t) * (-1)) / 2) t :=
    ((Real.hasDerivAt_exp t).sub (((hasDerivAt_id t).neg).exp)).div_const (2 : ℝ)
  have hfun : (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2) = Real.sinh := by
    funext s; exact (Real.sinh_eq s).symm
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_local (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2)
      ((Real.exp t + Real.exp (-t) * (-1)) / 2) t :=
    ((Real.hasDerivAt_exp t).add (((hasDerivAt_id t).neg).exp)).div_const (2 : ℝ)
  have hfun : (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2) = Real.cosh := by
    funext s; exact (Real.cosh_eq s).symm
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  rw [Real.sinh_eq]; ring

private lemma one_le_cosh_local (t : ℝ) : (1 : ℝ) ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  linarith

private lemma sinh_strictMono_local {a b : ℝ} (h : a < b) : Real.sinh a < Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr h
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_ge_cubic (x : ℝ) (hx : 0 ≤ x) :
    x + x ^ 3 / 6 ≤ Real.sinh x := by
  let f : ℝ → ℝ := fun t => Real.sinh t - t - t ^ 3 / 6
  let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2
  let h : ℝ → ℝ := fun t => Real.sinh t - t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.cosh t - 1) t := fun t =>
    (hasDerivAt_sinh_local t).sub (hasDerivAt_id t)
  have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hh_deriv t).deriv]
    have hc : (1 : ℝ) ≤ Real.cosh t := one_le_cosh_local t
    linarith
  have hh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := by
    intro t ht
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hh_mono (Set.mem_Ici.mpr le_rfl) ht ht
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.cosh s - 1) (Real.sinh t) t :=
      (hasDerivAt_cosh_local t).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      ring
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hg_deriv t).deriv]
    exact hh_nonneg t (le_of_lt (by simpa [interior_Ici] using ht))
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have g0 : g 0 = 0 := by simp [g]
    rw [← g0]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
      (hasDerivAt_sinh_local t).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have hp := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      refine hp.congr_deriv ?_
      ring
    exact h1.sub h2
  have hf_mono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hf_deriv t).deriv]
    exact hg_nonneg t (le_of_lt (by simpa [interior_Ici] using ht))
  have hf0 : f 0 = 0 := by simp [f]
  have hf_ge : 0 ≤ f x := by
    rw [← hf0]
    exact hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at hf_ge
  linarith

private lemma mul_sinh_nonneg (x : ℝ) : 0 ≤ x * Real.sinh x := by
  rcases le_total 0 x with hx | hx
  · have hs : 0 ≤ Real.sinh x := by
      have h := sinh_ge_cubic x hx
      have hc : 0 ≤ x ^ 3 / 6 := by positivity
      linarith
    exact mul_nonneg hx hs
  · have hnx : 0 ≤ -x := by linarith
    have hs : 0 ≤ Real.sinh (-x) := by
      have h := sinh_ge_cubic (-x) hnx
      have hc : 0 ≤ (-x) ^ 3 / 6 := by positivity
      linarith
    rw [Real.sinh_neg] at hs
    have : 0 ≤ (-x) * (-Real.sinh x) := mul_nonneg hnx hs
    linarith

private lemma boltzmannPartition_pos {M : ℕ} (hM : 0 < M) (scale : ℝ) (dG : Fin M → ℝ) :
    0 < boltzmannPartition scale dG := by
  unfold boltzmannPartition
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) hne

private lemma boltzmannWeight_pos {M : ℕ} (hM : 0 < M) (scale : ℝ) (dG : Fin M → ℝ) (i : Fin M) :
    0 < boltzmannWeight scale dG i := by
  unfold boltzmannWeight
  exact div_pos (Real.exp_pos _) (boltzmannPartition_pos hM scale dG)

private lemma boltzmannWeight_sum_one {M : ℕ} (hM : 0 < M) (scale : ℝ) (dG : Fin M → ℝ) :
    ∑ i : Fin M, boltzmannWeight scale dG i = 1 := by
  unfold boltzmannWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (boltzmannPartition_pos hM scale dG))

private lemma boltzmannWeight_le_one {M : ℕ} (hM : 0 < M) (scale : ℝ) (dG : Fin M → ℝ) (i : Fin M) :
    boltzmannWeight scale dG i ≤ 1 := by
  unfold boltzmannWeight
  have hZ : 0 < boltzmannPartition scale dG := boltzmannPartition_pos hM scale dG
  rw [div_le_one hZ]
  unfold boltzmannPartition
  exact Finset.single_le_sum (f := fun j => Real.exp (-dG j / scale))
    (fun j _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i)

private lemma log_le_sub_one (u : ℝ) (hu : 0 < u) :
    Real.log u ≤ u - 1 := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h
  linarith

private lemma log_lt_sub_one (u : ℝ) (hu : 0 < u) (hne : u ≠ 1) :
    Real.log u < u - 1 := by
  have hlog_ne : Real.log u ≠ 0 := by
    intro h0
    apply hne
    have := congrArg Real.exp h0
    rw [Real.exp_log hu, Real.exp_zero] at this
    exact this
  have h := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hu] at h
  linarith

/-! ### Suite 1: IC50/Ki-to-DeltaG_exp Conversion, Cheng-Prusoff Kinetics & Erratum 5b (`Eq. 6`, `Table 1`) -/

/-- **Suite 1 (`Eq. 6`, `Table 1`, Verbatim Erratum 5b)**:
    Proves the exact Cheng-Prusoff specialization (`K_i = IC_50 / 2 <-> [S] = K_m`) and strict
    monotonicity, bijective inversion of Eq. (6), `HasDerivAt` sensitivity `R T / IC_50`, exact
    10-fold potency shift `R T ln 10`, exact substrate-ratio shift `-R T ln((1 + S/Km)/2)`
    (**Erratum 5b**) vs. exact invariance of relative `DeltaDeltaG`, and exact moments and
    >4000-fold IC50 potency span of the 27-ligand Table 1 SIRT1 dataset. -/
theorem solution_cheng_prusoff_dg_exp :
    (∀ IC50 S Km : ℝ, 0 < IC50 → 0 ≤ S → 0 < Km →
      (chengPrusoffKi IC50 S Km = IC50 / 2 ↔ S = Km)) ∧
    (∀ IC50_1 IC50_2 S Km : ℝ, 0 < IC50_1 → IC50_1 < IC50_2 → 0 ≤ S → 0 < Km →
      chengPrusoffKi IC50_1 S Km < chengPrusoffKi IC50_2 S Km) ∧
    (∀ IC50 S1 S2 Km : ℝ, 0 < IC50 → 0 ≤ S1 → S1 < S2 → 0 < Km →
      chengPrusoffKi IC50 S2 Km < chengPrusoffKi IC50 S1 Km) ∧
    (∀ R T dG c0 : ℝ, 0 < R → 0 < T → 0 < c0 →
      dgExpEq6 R T (ic50FromDgExp R T dG c0) c0 = dG) ∧
    (∀ R T IC50 c0 : ℝ, 0 < R → 0 < T → 0 < IC50 → 0 < c0 →
      ic50FromDgExp R T (dgExpEq6 R T IC50 c0) c0 = IC50) ∧
    (∀ R T IC50 c0 : ℝ, 0 < R → 0 < T → 0 < IC50 → 0 < c0 →
      HasDerivAt (fun x => dgExpEq6 R T x c0) (R * T / IC50) IC50) ∧
    (∀ R T IC50 c0 : ℝ, 0 < R → 0 < T → 0 < IC50 → 0 < c0 →
      dgExpEq6 R T (10 * IC50) c0 - dgExpEq6 R T IC50 c0 = R * T * Real.log 10) ∧
    (∀ R T IC50 S Km c0 : ℝ, 0 < R → 0 < T → 0 < IC50 → 0 ≤ S → 0 < Km → 0 < c0 →
      dgExpFromKi R T (chengPrusoffKi IC50 S Km) c0 - dgExpEq6 R T IC50 c0 =
        -(R * T) * Real.log ((1 + S / Km) / 2)) ∧
    (∀ R T IC50_A IC50_B S Km c0 : ℝ,
      0 < R → 0 < T → 0 < IC50_A → 0 < IC50_B → 0 ≤ S → 0 < Km → 0 < c0 →
      dgExpFromKi R T (chengPrusoffKi IC50_A S Km) c0 -
        dgExpFromKi R T (chengPrusoffKi IC50_B S Km) c0 =
        R * T * Real.log (IC50_A / IC50_B)) ∧
    ((∀ i : Fin 27, -(503 : ℝ) / 10 ≤ table1DgExp i ∧ table1DgExp i ≤ -(293 : ℝ) / 10) ∧
      (∑ i : Fin 27, table1DgExp i) = -(11193 : ℝ) / 10 ∧
      sampleMean table1DgExp = -(3731 : ℝ) / 90 ∧
      sampleVar table1DgExp = (135283 : ℝ) / 4050 ∧
      (4000 : ℝ) <
        ic50FromDgExp witnessRifai2019Params.gasConstKJ witnessRifai2019Params.tempK
          (table1DgExp ⟨10, by decide⟩) 1 /
        ic50FromDgExp witnessRifai2019Params.gasConstKJ witnessRifai2019Params.tempK
          (table1DgExp ⟨2, by decide⟩) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro IC50 S Km hIC hS hKm
    unfold chengPrusoffKi
    have hd_pos : 0 < 1 + S / Km := by positivity
    have hd_ne : 1 + S / Km ≠ 0 := ne_of_gt hd_pos
    have hIC_ne : IC50 ≠ 0 := ne_of_gt hIC
    have hKm_ne : Km ≠ 0 := ne_of_gt hKm
    constructor
    · intro h
      have h1 : IC50 * 2 = IC50 * (1 + S / Km) := by
        have := (div_eq_div_iff hd_ne (by norm_num : (2 : ℝ) ≠ 0)).mp h
        linarith
      have h2 : 1 + S / Km = 2 := by
        have := mul_left_cancel₀ hIC_ne h1
        linarith
      have h3 : S / Km = 1 := by linarith
      exact (div_eq_one_iff_eq hKm_ne).mp h3
    · intro h
      rw [h, div_self hKm_ne]
      norm_num
  · intro IC1 IC2 S Km _ hlt hS hKm
    unfold chengPrusoffKi
    exact div_lt_div_of_pos_right hlt (by positivity)
  · intro IC50 S1 S2 Km hIC hS1 hlt hKm
    unfold chengPrusoffKi
    have hd1 : 0 < 1 + S1 / Km := by positivity
    have hd_lt : 1 + S1 / Km < 1 + S2 / Km := by
      have : S1 / Km < S2 / Km := div_lt_div_of_pos_right hlt hKm
      linarith
    exact div_lt_div_of_pos_left hIC hd1 hd_lt
  · intro R T dG c0 hR hT hc0
    unfold dgExpEq6 ic50FromDgExp
    have hRT : R * T ≠ 0 := ne_of_gt (mul_pos hR hT)
    have hc2 : 2 * c0 ≠ 0 := ne_of_gt (by positivity)
    have hsimp : 2 * c0 * Real.exp (dG / (R * T)) / (2 * c0) = Real.exp (dG / (R * T)) := by
      field_simp [hc2]
    rw [hsimp, Real.log_exp]
    field_simp [hRT]
  · intro R T IC50 c0 hR hT hIC hc0
    unfold ic50FromDgExp dgExpEq6
    have hRT : R * T ≠ 0 := ne_of_gt (mul_pos hR hT)
    have harg : R * T * Real.log (IC50 / (2 * c0)) / (R * T) = Real.log (IC50 / (2 * c0)) := by
      field_simp [hRT]
    rw [harg, Real.exp_log (by positivity)]
    have hc2 : 2 * c0 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hc2]
  · intro R T IC50 c0 hR hT hIC hc0
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * c0)) (1 / (2 * c0)) IC50 :=
      (hasDerivAt_id IC50).div_const (2 * c0)
    have hpos : IC50 / (2 * c0) ≠ 0 := ne_of_gt (by positivity)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * c0)))
        ((1 / (2 * c0)) / (IC50 / (2 * c0))) IC50 := h1.log hpos
    have h3 := h2.const_mul (R * T)
    refine h3.congr_deriv ?_
    have hc2 : 2 * c0 ≠ 0 := ne_of_gt (by positivity)
    have hIC_ne : IC50 ≠ 0 := ne_of_gt hIC
    field_simp [hc2, hIC_ne]
  · intro R T IC50 c0 hR hT hIC hc0
    unfold dgExpEq6
    have h1 : (10 * IC50) / (2 * c0) = 10 * (IC50 / (2 * c0)) := by ring
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    ring
  · intro R T IC50 S Km c0 hR hT hIC hS hKm hc0
    unfold dgExpFromKi dgExpEq6 chengPrusoffKi
    have hd_pos : 0 < 1 + S / Km := by positivity
    have hquot : IC50 / (1 + S / Km) / c0 = (IC50 / (2 * c0)) / ((1 + S / Km) / 2) := by
      have hd_ne : 1 + S / Km ≠ 0 := ne_of_gt hd_pos
      have hc0_ne : c0 ≠ 0 := ne_of_gt hc0
      field_simp [hd_ne, hc0_ne]
    rw [hquot, Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
    ring
  · intro R T ICA ICB S Km c0 hR hT hICA hICB hS hKm hc0
    unfold dgExpFromKi chengPrusoffKi
    have hd_pos : 0 < 1 + S / Km := by positivity
    have hqA : 0 < ICA / (1 + S / Km) / c0 := by positivity
    have hqB : 0 < ICB / (1 + S / Km) / c0 := by positivity
    have hsub : R * T * Real.log (ICA / (1 + S / Km) / c0) -
        R * T * Real.log (ICB / (1 + S / Km) / c0) =
        R * T * Real.log ((ICA / (1 + S / Km) / c0) / (ICB / (1 + S / Km) / c0)) := by
      rw [Real.log_div (ne_of_gt hqA) (ne_of_gt hqB)]; ring
    rw [hsub]
    congr 2
    have hd_ne : 1 + S / Km ≠ 0 := ne_of_gt hd_pos
    have hc0_ne : c0 ≠ 0 := ne_of_gt hc0
    have hICB_ne : ICB ≠ 0 := ne_of_gt hICB
    field_simp [hd_ne, hc0_ne, hICB_ne]
  · refine ⟨table1_bounds, table1_sum, table1_mean, table1_var, ?_⟩
    have h10 : table1DgExp ⟨10, by decide⟩ = -(293 : ℝ) / 10 := rfl
    have h2 : table1DgExp ⟨2, by decide⟩ = -(503 : ℝ) / 10 := rfl
    rw [h10, h2]
    unfold ic50FromDgExp witnessRifai2019Params
    have hRT_pos : 0 < ((8314462618 : ℝ) / 1000000000000) * (300 : ℝ) := by norm_num
    have hratio : (2 * (1 : ℝ) * Real.exp (-(293 : ℝ) / 10 / (((8314462618 : ℝ) / 1000000000000) * 300))) /
        (2 * (1 : ℝ) * Real.exp (-(503 : ℝ) / 10 / (((8314462618 : ℝ) / 1000000000000) * 300))) =
        Real.exp (((21 : ℝ)) / (((8314462618 : ℝ) / 1000000000000) * 300)) := by
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) * 1 ≠ 0), ← Real.exp_sub]
      congr 1; ring
    rw [hratio]
    have hexp_arg : (84 : ℝ) / 10 < (21 : ℝ) / (((8314462618 : ℝ) / 1000000000000) * 300) := by
      norm_num
    exact lt_trans exp_eight_point_four_gt_4000 (Real.exp_lt_exp.mpr hexp_arg)

/-! ### Suite 2: Single-Pose LIE Model, OLS Normal Equations & Electrostatic Compensation (`Eqs. 1-3`, `Table 2`) -/

/-- **Suite 2 (`Eqs. 1-3`, `Table 2`)**:
    Proves exact bound/unbound linearity of Eq. (1), exact invariance to `beta` under
    electrostatic compensation (`V^ele_bound = V^ele_unbound`), exact Pythagorean global
    optimality of 1D no-intercept OLS (`LIE_{beta=0}`, `vdw_bound`, `vdw_unbound`), exact
    3-parameter `(alpha, beta, gamma)` OLS global optimality and SSE monotonicity when freeing
    `gamma`, exact nonnegativity of `R^2_det` under zero-mean residuals, and the exact
    zero-intercept orthogonal-predictor failure mode (`R^2_det = -mean(y)^2 / var(y) < 0`)
    explaining `LIE_{alpha=0}`'s catastrophic `RMSE = 31.3 kJ/mol`. -/
theorem solution_lie_single_pose_ols :
    (∀ α β γ vbV vuV vbE vuE : ℝ,
      liePredict α β γ (lieDeltaV vbV vuV) (lieDeltaV vbE vuE) =
        (α * vbV + β * vbE) - (α * vuV + β * vuE) + γ) ∧
    (∀ α β₁ β₂ γ dVvdw vE : ℝ,
      lieDeltaV vE vE = 0 ∧
      liePredict α β₁ γ dVvdw (lieDeltaV vE vE) =
        liePredict α β₂ γ dVvdw (lieDeltaV vE vE)) ∧
    (∀ {N : ℕ} (y x : Fin N → ℝ) (α : ℝ),
      0 < (∑ i : Fin N, x i ^ 2) →
      (∑ i : Fin N, (y i - α * x i) ^ 2) =
        (∑ i : Fin N, (y i - ols1DAlpha y x * x i) ^ 2) +
          (α - ols1DAlpha y x) ^ 2 * (∑ i : Fin N, x i ^ 2)) ∧
    (∀ {N : ℕ} (y x1 x2 : Fin N → ℝ) (αs βs γs α β γ : ℝ),
      (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i))) = 0 →
      (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i)) * x1 i) = 0 →
      (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i)) * x2 i) = 0 →
      lieOlsSSE y x1 x2 α β γ =
        lieOlsSSE y x1 x2 αs βs γs +
          ∑ i : Fin N, ((α - αs) * x1 i + (β - βs) * x2 i + (γ - γs)) ^ 2) ∧
    (∀ {N : ℕ} (y yhat : Fin N → ℝ),
      0 < sampleVar y →
      (∑ i : Fin N, (y i - yhat i)) = 0 →
      (∑ i : Fin N, (y i - yhat i) * yhat i) = 0 →
      0 ≤ r2Det y yhat ∧ r2Det y yhat ≤ 1) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (y x : Fin N → ℝ),
      0 < (∑ i : Fin N, x i ^ 2) →
      (∑ i : Fin N, x i * y i) = 0 →
      0 < sampleVar y →
      sampleMean y ≠ 0 →
      ols1DAlpha y x = 0 ∧
      r2Det y (fun i => ols1DAlpha y x * x i) = -(sampleMean y) ^ 2 / sampleVar y ∧
      r2Det y (fun i => ols1DAlpha y x * x i) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β γ vbV vuV vbE vuE
    unfold liePredict lieDeltaV; ring
  · intro α β₁ β₂ γ dVvdw vE
    unfold liePredict lieDeltaV
    constructor <;> ring
  · intro N y x α hxx
    set αs := ols1DAlpha y x
    have hxx_ne : ∑ i : Fin N, x i ^ 2 ≠ 0 := ne_of_gt hxx
    have horth : ∑ i : Fin N, (y i - αs * x i) * x i = 0 := by
      have h1 : ∑ i : Fin N, (y i - αs * x i) * x i =
          (∑ i : Fin N, x i * y i) - αs * (∑ i : Fin N, x i ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [h1]
      dsimp only [αs]; unfold ols1DAlpha
      field_simp [hxx_ne]; ring
    have hexp : ∑ i : Fin N, (y i - α * x i) ^ 2 =
        (∑ i : Fin N, (y i - αs * x i) ^ 2) -
        2 * (α - αs) * (∑ i : Fin N, (y i - αs * x i) * x i) +
        (α - αs) ^ 2 * (∑ i : Fin N, x i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hexp, horth]; ring
  · intro N y x1 x2 αs βs γs α β γ h0 h1 h2
    unfold lieOlsSSE
    have hcross : ∑ i : Fin N,
        (y i - liePredict αs βs γs (x1 i) (x2 i)) *
          ((α - αs) * x1 i + (β - βs) * x2 i + (γ - γs)) = 0 := by
      have hsplit : ∑ i : Fin N,
          (y i - liePredict αs βs γs (x1 i) (x2 i)) *
            ((α - αs) * x1 i + (β - βs) * x2 i + (γ - γs)) =
          (α - αs) * (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i)) * x1 i) +
          (β - βs) * (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i)) * x2 i) +
          (γ - γs) * (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hsplit, h0, h1, h2]; ring
    have hexp : ∑ i : Fin N, (y i - liePredict α β γ (x1 i) (x2 i)) ^ 2 =
        (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i)) ^ 2) -
        2 * (∑ i : Fin N, (y i - liePredict αs βs γs (x1 i) (x2 i)) *
          ((α - αs) * x1 i + (β - βs) * x2 i + (γ - γs))) +
        ∑ i : Fin N, ((α - αs) * x1 i + (β - βs) * x2 i + (γ - γs)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold liePredict; ring
    rw [hexp, hcross]; ring
  · intro N y yhat hvy hsum0 horth
    have hpyth : ∑ i : Fin N, (y i - sampleMean y) ^ 2 =
        (∑ i : Fin N, (y i - yhat i) ^ 2) + ∑ i : Fin N, (yhat i - sampleMean y) ^ 2 := by
      have hcross : ∑ i : Fin N, (y i - yhat i) * (yhat i - sampleMean y) = 0 := by
        have hs : ∑ i : Fin N, (y i - yhat i) * (yhat i - sampleMean y) =
            (∑ i : Fin N, (y i - yhat i) * yhat i) -
            sampleMean y * (∑ i : Fin N, (y i - yhat i)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [hs, horth, hsum0]; ring
      have heq : ∑ i : Fin N, (y i - sampleMean y) ^ 2 =
          (∑ i : Fin N, (y i - yhat i) ^ 2) +
          2 * (∑ i : Fin N, (y i - yhat i) * (yhat i - sampleMean y)) +
          ∑ i : Fin N, (yhat i - sampleMean y) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [heq, hcross]; ring
    have hmse_le : mse y yhat ≤ sampleVar y := by
      unfold mse sampleVar
      rw [hpyth]
      have hnn : 0 ≤ ∑ i : Fin N, (yhat i - sampleMean y) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
      nlinarith
    have hmse_nn : 0 ≤ mse y yhat := by
      unfold mse
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    unfold r2Det
    constructor
    · have : mse y yhat / sampleVar y ≤ 1 := (div_le_one hvy).mpr hmse_le
      linarith
    · have : 0 ≤ mse y yhat / sampleVar y := div_nonneg hmse_nn (le_of_lt hvy)
      linarith
  · intro N hN y x hxx hxy hvy hmy
    have hα : ols1DAlpha y x = 0 := by
      unfold ols1DAlpha; rw [hxy, zero_div]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hmse : mse y (fun i => ols1DAlpha y x * x i) = sampleVar y + (sampleMean y) ^ 2 := by
      rw [hα]
      unfold mse sampleVar
      have hpyth : ∑ i : Fin N, y i ^ 2 =
          (∑ i : Fin N, (y i - sampleMean y) ^ 2) + (N : ℝ) * (sampleMean y) ^ 2 := by
        have hc := sum_centered_eq_zero hN y
        have heq : ∑ i : Fin N, y i ^ 2 =
            (∑ i : Fin N, (y i - sampleMean y) ^ 2) +
            2 * sampleMean y * (∑ i : Fin N, (y i - sampleMean y)) +
            ∑ _i : Fin N, (sampleMean y) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [heq, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have h0 : ∑ i : Fin N, (y i - 0 * x i) ^ 2 = ∑ i : Fin N, y i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [h0, hpyth]
      field_simp [hN0]
    have hr2 : r2Det y (fun i => ols1DAlpha y x * x i) = -(sampleMean y) ^ 2 / sampleVar y := by
      unfold r2Det
      rw [hmse]
      have hvy_ne : sampleVar y ≠ 0 := ne_of_gt hvy
      field_simp [hvy_ne]; ring
    refine ⟨hα, hr2, ?_⟩
    rw [hr2]
    have hsq : 0 < (sampleMean y) ^ 2 := sq_pos_of_ne_zero hmy
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsq) hvy

/-! ### Suite 3: Multi-Pose Boltzmann-Weighted Iterative LIE & Verbatim Erratum 2 (`Eqs. 7-8`, `Fig. 4`) -/

/-- **Suite 3 (`Eqs. 7-8`, `Fig. 4`, Verbatim Erratum 2)**:
    Proves probability simplex and strict pose ordering of Boltzmann weights `W_i`, exact
    invariance under offset `gamma`, collapse of Eq. (8) to the convex average `sum W_i DeltaG_i`
    (with zero stabilization on degenerate poses vs. `-scale * ln M` in exact statistical
    mechanics), the exact Gibbs-Shannon mixing-entropy identity
    `DeltaG_Eq8 - DeltaG_exact = scale * H(W) in [0, scale * ln M]` (strictly positive for
    `M >= 2`), and **Verbatim Erratum 2** proving that Eq. (7)'s molecular `k_B T` raises pose
    weight ratios to the power `N_A` and collapses sub-optimal pose weights strictly below
    `10^-10` in contradiction to Fig. 4's smooth weights. -/
theorem solution_boltzmann_multipose_lie_and_erratum2 :
    (∀ {M : ℕ} (scale : ℝ) (dG : Fin M → ℝ),
      0 < M → 0 < scale →
      (∀ i : Fin M, 0 < boltzmannWeight scale dG i ∧ boltzmannWeight scale dG i ≤ 1) ∧
      (∑ i : Fin M, boltzmannWeight scale dG i) = 1 ∧
      (∀ i j : Fin M, boltzmannWeight scale dG j < boltzmannWeight scale dG i ↔ dG i < dG j)) ∧
    (∀ {M : ℕ} (scale γ : ℝ) (dG : Fin M → ℝ) (i : Fin M),
      0 < scale →
      boltzmannWeight scale (fun k => dG k + γ) i = boltzmannWeight scale dG i) ∧
    (∀ {M : ℕ} (scale α β γ : ℝ) (dG dVvdw dVele : Fin M → ℝ),
      0 < M →
      lieMultiPose α β γ (boltzmannWeight scale dG) dVvdw dVele =
        ∑ i : Fin M, boltzmannWeight scale dG i * liePredict α β γ (dVvdw i) (dVele i)) ∧
    (∀ {M : ℕ} (scale c : ℝ),
      0 < M → 0 < scale →
      (∑ i : Fin M, boltzmannWeight scale (fun _ : Fin M => c) i * c) = c ∧
      exactMultiPoseFreeEnergy scale (fun _ : Fin M => c) = c - scale * Real.log (M : ℝ)) ∧
    (∀ {M : ℕ} (scale : ℝ) (dG : Fin M → ℝ),
      0 < M → 0 < scale →
      exactMultiPoseFreeEnergy scale dG =
        (∑ i : Fin M, boltzmannWeight scale dG i * dG i) -
          scale * shannonEntropy (boltzmannWeight scale dG) ∧
      0 ≤ shannonEntropy (boltzmannWeight scale dG) ∧
      shannonEntropy (boltzmannWeight scale dG) ≤ Real.log (M : ℝ) ∧
      (2 ≤ M → 0 < shannonEntropy (boltzmannWeight scale dG))) ∧
    (∀ {M : ℕ} (kB T NA : ℝ) (dG : Fin M → ℝ) (i j : Fin M),
      0 < M → 0 < kB → 0 < T → 1 < NA → dG i < dG j →
      boltzmannWeight (kB * T) dG j / boltzmannWeight (kB * T) dG i =
        (boltzmannWeight (NA * kB * T) dG j / boltzmannWeight (NA * kB * T) dG i) ^ NA ∧
      boltzmannWeight (kB * T) dG j / boltzmannWeight (kB * T) dG i <
        boltzmannWeight (NA * kB * T) dG j / boltzmannWeight (NA * kB * T) dG i ∧
      ((1 : ℝ) / 100 ≤ (dG j - dG i) / (NA * kB * T) →
        (10 : ℝ) ^ 12 ≤ NA →
        boltzmannWeight (kB * T) dG j < (1 : ℝ) / (10 : ℝ) ^ 10)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M scale dG hM hsc
    refine ⟨fun i => ⟨boltzmannWeight_pos hM scale dG i, boltzmannWeight_le_one hM scale dG i⟩,
      boltzmannWeight_sum_one hM scale dG, ?_⟩
    intro i j
    unfold boltzmannWeight
    have hZ : 0 < boltzmannPartition scale dG := boltzmannPartition_pos hM scale dG
    rw [div_lt_div_iff_of_pos_right hZ, Real.exp_lt_exp, div_lt_div_iff_of_pos_right hsc]
    constructor <;> intro h <;> linarith
  · intro M scale γ dG i hsc
    unfold boltzmannWeight boltzmannPartition
    have hfactor : ∀ k : Fin M,
        Real.exp (-(dG k + γ) / scale) = Real.exp (-γ / scale) * Real.exp (-dG k / scale) := by
      intro k
      rw [← Real.exp_add]
      congr 1
      have hsc_ne : scale ≠ 0 := ne_of_gt hsc
      field_simp [hsc_ne]; ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum]
    exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))
  · intro M scale α β γ dG dVvdw dVele hM
    unfold lieMultiPose liePredict
    have hsum1 := boltzmannWeight_sum_one hM scale dG
    have hsplit : ∑ i : Fin M, boltzmannWeight scale dG i * (α * dVvdw i + β * dVele i + γ) =
        α * (∑ i : Fin M, boltzmannWeight scale dG i * dVvdw i) +
        β * (∑ i : Fin M, boltzmannWeight scale dG i * dVele i) +
        γ * (∑ i : Fin M, boltzmannWeight scale dG i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hsplit, hsum1, mul_one]
  · intro M scale c hM hsc
    have hsum1 := boltzmannWeight_sum_one hM scale (fun _ : Fin M => c)
    constructor
    · rw [← Finset.sum_mul, hsum1, one_mul]
    · unfold exactMultiPoseFreeEnergy boltzmannPartition
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [Real.log_mul (ne_of_gt hM_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      have hsc_ne : scale ≠ 0 := ne_of_gt hsc
      field_simp [hsc_ne]; ring
  · intro M scale dG hM hsc
    set W := boltzmannWeight scale dG
    set Z := boltzmannPartition scale dG
    have hZ : 0 < Z := boltzmannPartition_pos hM scale dG
    have hsum1 : ∑ i : Fin M, W i = 1 := boltzmannWeight_sum_one hM scale dG
    have hlogW : ∀ i : Fin M, Real.log (W i) = -dG i / scale - Real.log Z := by
      intro i
      change Real.log (Real.exp (-dG i / scale) / Z) = _
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ), Real.log_exp]
    have hident : exactMultiPoseFreeEnergy scale dG =
        (∑ i : Fin M, W i * dG i) - scale * shannonEntropy W := by
      unfold exactMultiPoseFreeEnergy shannonEntropy
      have hH : ∑ i : Fin M, W i * Real.log (W i) =
          -(∑ i : Fin M, W i * dG i) / scale - Real.log Z := by
        have hstep : ∑ i : Fin M, W i * Real.log (W i) =
            ∑ i : Fin M, (W i * (-dG i / scale) - W i * Real.log Z) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hlogW i]; ring
        rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
        congr 1
        rw [show -(∑ i : Fin M, W i * dG i) / scale = ∑ i : Fin M, -(W i * dG i) / scale by
          rw [← Finset.sum_div, Finset.sum_neg_distrib]]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hH]
      have hsc_ne : scale ≠ 0 := ne_of_gt hsc
      field_simp [hsc_ne]; ring
    have hH_nn : 0 ≤ shannonEntropy W := by
      unfold shannonEntropy
      rw [neg_nonneg]
      refine Finset.sum_nonpos fun i _ => ?_
      have hWi_pos : 0 < W i := boltzmannWeight_pos hM scale dG i
      have hWi_le : W i ≤ 1 := boltzmannWeight_le_one hM scale dG i
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hWi_pos) (Real.log_nonpos (le_of_lt hWi_pos) hWi_le)
    have hH_le : shannonEntropy W ≤ Real.log (M : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hbound : ∑ i : Fin M, W i * Real.log (((M : ℝ) * W i)⁻¹) ≤
          ∑ i : Fin M, W i * (((M : ℝ) * W i)⁻¹ - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hWi_pos : 0 < W i := boltzmannWeight_pos hM scale dG i
        exact mul_le_mul_of_nonneg_left
          (log_le_sub_one (((M : ℝ) * W i)⁻¹) (inv_pos.mpr (mul_pos hM_pos hWi_pos)))
          (le_of_lt hWi_pos)
      have hrhs : ∑ i : Fin M, W i * (((M : ℝ) * W i)⁻¹ - 1) = 0 := by
        have hterm : ∑ i : Fin M, W i * (((M : ℝ) * W i)⁻¹ - 1) =
            ∑ i : Fin M, ((M : ℝ)⁻¹ - W i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hWi_ne : W i ≠ 0 := ne_of_gt (boltzmannWeight_pos hM scale dG i)
          have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
          field_simp [hWi_ne, hM_ne]
        rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hsum1, mul_inv_cancel₀ (ne_of_gt hM_pos), sub_self]
      have hlhs : ∑ i : Fin M, W i * Real.log (((M : ℝ) * W i)⁻¹) =
          shannonEntropy W - Real.log (M : ℝ) := by
        unfold shannonEntropy
        have hterm : ∑ i : Fin M, W i * Real.log (((M : ℝ) * W i)⁻¹) =
            ∑ i : Fin M, (-(W i * Real.log (W i)) - W i * Real.log (M : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hWi_pos : 0 < W i := boltzmannWeight_pos hM scale dG i
          rw [Real.log_inv, Real.log_mul (ne_of_gt hM_pos) (ne_of_gt hWi_pos)]
          ring
        rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum1, one_mul]
      linarith
    refine ⟨hident, hH_nn, hH_le, ?_⟩
    intro hM2
    unfold shannonEntropy
    rw [neg_pos]
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    refine Finset.sum_neg (fun i _ => ?_) hne
    have hWi_pos : 0 < W i := boltzmannWeight_pos hM scale dG i
    have hWi_lt1 : W i < 1 := by
      have hother : ∃ j : Fin M, j ≠ i := by
        by_cases hi0 : i = ⟨0, hM⟩
        · exact ⟨⟨1, by omega⟩, by
            intro hc
            rw [hi0] at hc
            have hv : (1 : ℕ) = 0 := congrArg Fin.val hc
            omega⟩
        · exact ⟨⟨0, hM⟩, fun hc => hi0 hc.symm⟩
      rcases hother with ⟨j, hji⟩
      have hWj_pos : 0 < W j := boltzmannWeight_pos hM scale dG j
      have hpair : W i + W j ≤ ∑ k : Fin M, W k := by
        have hsub : ({i, j} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => le_of_lt (boltzmannWeight_pos hM scale dG k))
        rw [Finset.sum_pair hji.symm] at hle
        exact hle
      linarith
    exact mul_neg_of_pos_of_neg hWi_pos (Real.log_neg hWi_pos hWi_lt1)
  · intro M kB T NA dG i j hM hkB hT hNA hlt
    have hkT : 0 < kB * T := mul_pos hkB hT
    have hRT : 0 < NA * kB * T := by positivity
    have hrat_kB : boltzmannWeight (kB * T) dG j / boltzmannWeight (kB * T) dG i =
        Real.exp (-(dG j - dG i) / (kB * T)) := by
      unfold boltzmannWeight
      have hZ_ne : boltzmannPartition (kB * T) dG ≠ 0 :=
        ne_of_gt (boltzmannPartition_pos hM (kB * T) dG)
      rw [div_div_div_cancel_right₀ hZ_ne, ← Real.exp_sub]
      congr 1; ring
    have hrat_RT : boltzmannWeight (NA * kB * T) dG j / boltzmannWeight (NA * kB * T) dG i =
        Real.exp (-(dG j - dG i) / (NA * kB * T)) := by
      unfold boltzmannWeight
      have hZ_ne : boltzmannPartition (NA * kB * T) dG ≠ 0 :=
        ne_of_gt (boltzmannPartition_pos hM (NA * kB * T) dG)
      rw [div_div_div_cancel_right₀ hZ_ne, ← Real.exp_sub]
      congr 1; ring
    have hpow : boltzmannWeight (kB * T) dG j / boltzmannWeight (kB * T) dG i =
        (boltzmannWeight (NA * kB * T) dG j / boltzmannWeight (NA * kB * T) dG i) ^ NA := by
      rw [hrat_kB, hrat_RT, ← Real.exp_mul]
      congr 1
      have hNA_ne : NA ≠ 0 := ne_of_gt (by linarith)
      have hkT_ne : kB * T ≠ 0 := ne_of_gt hkT
      field_simp [hNA_ne, hkT_ne]
    have hstrict : boltzmannWeight (kB * T) dG j / boltzmannWeight (kB * T) dG i <
        boltzmannWeight (NA * kB * T) dG j / boltzmannWeight (NA * kB * T) dG i := by
      rw [hrat_kB, hrat_RT, Real.exp_lt_exp]
      have hΔ : 0 < dG j - dG i := sub_pos.mpr hlt
      have hden : kB * T < NA * kB * T := by nlinarith
      have hpos_div : (dG j - dG i) / (NA * kB * T) < (dG j - dG i) / (kB * T) :=
        div_lt_div_of_pos_left hΔ hkT hden
      rw [neg_div, neg_div]
      linarith
    refine ⟨hpow, hstrict, ?_⟩
    intro hΔ_ge hNA_ge
    have hWj_le_rat : boltzmannWeight (kB * T) dG j ≤
        boltzmannWeight (kB * T) dG j / boltzmannWeight (kB * T) dG i := by
      have hWi_pos : 0 < boltzmannWeight (kB * T) dG i := boltzmannWeight_pos hM (kB * T) dG i
      have hWi_le1 : boltzmannWeight (kB * T) dG i ≤ 1 := boltzmannWeight_le_one hM (kB * T) dG i
      have hWj_pos : 0 < boltzmannWeight (kB * T) dG j := boltzmannWeight_pos hM (kB * T) dG j
      exact (le_div_iff₀ hWi_pos).mpr (by nlinarith)
    have harg_ge : (10 : ℝ) ^ 10 ≤ (dG j - dG i) / (kB * T) := by
      have heq : (dG j - dG i) / (kB * T) = NA * ((dG j - dG i) / (NA * kB * T)) := by
        have hNA_ne : NA ≠ 0 := ne_of_gt (by linarith)
        have hkT_ne : kB * T ≠ 0 := ne_of_gt hkT
        field_simp [hNA_ne, hkT_ne]
      rw [heq]
      nlinarith
    have hexp_inv : Real.exp (-(dG j - dG i) / (kB * T)) < (1 : ℝ) / (10 : ℝ) ^ 10 := by
      rw [show -(dG j - dG i) / (kB * T) = -((dG j - dG i) / (kB * T)) by ring, Real.exp_neg,
        one_div]
      have hlin : (10 : ℝ) ^ 10 < Real.exp ((dG j - dG i) / (kB * T)) := by
        have h := Real.add_one_le_exp ((dG j - dG i) / (kB * T))
        linarith
      exact inv_strictAnti₀ (by positivity) hlin
    rw [hrat_kB] at hWj_le_rat
    linarith

/-! ### Suite 4: MM/PBSA Thermodynamic Cycle, SASA Offset, Interaction Entropy & Verbatim Erratum 3 (`Eqs. 4-5, 9-11, 13`) -/

/-- **Suite 4 (`Eqs. 4-5, 9-11, 13`, Verbatim Erratum 3)**:
    Proves exact thermodynamic cycle linearity of Eqs. (4)-(5), exact bonded and intramolecular
    nonbonded cancellation in the single-trajectory approximation, **Verbatim Erratum 3a**
    (Eq. 9's overloaded `V_complex` symbol deviates from intermolecular interaction energy by
    the entire intramolecular self-energy `V_prot-prot + V_lig-lig`), **Verbatim Erratum 3b**
    (Eq. 9 silently omits `-T DeltaS`, while Duan interaction entropy `-T DeltaS_IE >= 0` is
    unconditionally nonnegative and strictly positive for any non-constant trajectory), and
    **Verbatim Erratum 3c** (Eqs. 11 & 13 leave an uncancelled nonpolar offset
    `-b = -3.84982 kJ/mol`, shifting absolute `DeltaG^nonpolar` while canceling identically in
    relative `DeltaDeltaG^nonpolar`). -/
theorem solution_mmpbsa_cycle_sasa_and_erratum3 :
    (∀ vb_c vv_c ve_c gp_c gn_c S_c vb_p vv_p ve_p gp_p gn_p S_p vb_l vv_l ve_l gp_l gn_l S_l T : ℝ,
      mmpbsaBindDiff (mmpbsaSpeciesG vb_c vv_c ve_c gp_c gn_c T S_c)
        (mmpbsaSpeciesG vb_p vv_p ve_p gp_p gn_p T S_p)
        (mmpbsaSpeciesG vb_l vv_l ve_l gp_l gn_l T S_l) =
      (vb_c - (vb_p + vb_l)) + (vv_c - (vv_p + vv_l)) + (ve_c - (ve_p + ve_l)) +
        mmpbsaBindDiff gp_c gp_p gp_l + mmpbsaBindDiff gn_c gn_p gn_l -
        T * (S_c - (S_p + S_l))) ∧
    (∀ vb_p vb_l vv_p vv_l vv_pl ve_p ve_l ve_pl gp_c gp_p gp_l gn_c gn_p gn_l S_c S_p S_l T : ℝ,
      mmpbsaBindDiff (mmpbsaSpeciesG (vb_p + vb_l) (vv_p + vv_l + vv_pl) (ve_p + ve_l + ve_pl)
          gp_c gn_c T S_c)
        (mmpbsaSpeciesG vb_p vv_p ve_p gp_p gn_p T S_p)
        (mmpbsaSpeciesG vb_l vv_l ve_l gp_l gn_l T S_l) =
      mmpbsaSingleTrajEff vv_pl ve_pl (mmpbsaBindDiff gp_c gp_p gp_l)
        (mmpbsaBindDiff gn_c gn_p gn_l) - T * (S_c - (S_p + S_l))) ∧
    (∀ vv_p vv_l vv_pl ve_p ve_l ve_pl dGp dGn : ℝ,
      mmpbsaSingleTrajEff (vv_p + vv_l + vv_pl) (ve_p + ve_l + ve_pl) dGp dGn -
        mmpbsaSingleTrajEff vv_pl ve_pl dGp dGn =
      vv_p + vv_l + ve_p + ve_l) ∧
    (∀ {K : ℕ} (RT : ℝ) (dE : Fin K → ℝ),
      0 < K → 0 < RT →
      0 ≤ interactionEntropyPenalty RT dE ∧
      ((∃ k₁ k₂ : Fin K, dE k₁ ≠ dE k₂) → 0 < interactionEntropyPenalty RT dE)) ∧
    (∀ γ s_c s_p s_l b : ℝ,
      mmpbsaBindDiff (gNonpolarSASA γ s_c b) (gNonpolarSASA γ s_p b) (gNonpolarSASA γ s_l b) =
        γ * (s_c - (s_p + s_l)) - b) ∧
    (∀ s_c s_p s_l : ℝ,
      s_c ≤ s_p + s_l →
      mmpbsaBindDiff
        (gNonpolarSASA witnessRifai2019Params.gammaSurf s_c witnessRifai2019Params.sasaOffsetB)
        (gNonpolarSASA witnessRifai2019Params.gammaSurf s_p witnessRifai2019Params.sasaOffsetB)
        (gNonpolarSASA witnessRifai2019Params.gammaSurf s_l witnessRifai2019Params.sasaOffsetB) ≤
        -(384982 : ℝ) / 100000) ∧
    (∀ γ dSASA_A dSASA_B b : ℝ,
      (γ * dSASA_A - b) - (γ * dSASA_B - b) = γ * (dSASA_A - dSASA_B)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro vb_c vv_c ve_c gp_c gn_c S_c vb_p vv_p ve_p gp_p gn_p S_p vb_l vv_l ve_l gp_l gn_l S_l T
    unfold mmpbsaBindDiff mmpbsaSpeciesG; ring
  · intro vb_p vb_l vv_p vv_l vv_pl ve_p ve_l ve_pl gp_c gp_p gp_l gn_c gn_p gn_l S_c S_p S_l T
    unfold mmpbsaBindDiff mmpbsaSpeciesG mmpbsaSingleTrajEff; ring
  · intro vv_p vv_l vv_pl ve_p ve_l ve_pl dGp dGn
    unfold mmpbsaSingleTrajEff; ring
  · intro K RT dE hK hRT
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hsum_zero : ∑ k : Fin K, (dE k - sampleMean dE) / RT = 0 := by
      rw [← Finset.sum_div, sum_centered_eq_zero hK dE, zero_div]
    have hsum_ge : (K : ℝ) ≤ ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT) := by
      have h1 : ∑ k : Fin K, ((dE k - sampleMean dE) / RT + 1) ≤
          ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT) :=
        Finset.sum_le_sum fun k _ => Real.add_one_le_exp _
      rw [Finset.sum_add_distrib, hsum_zero, zero_add, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      exact h1
    have havg_ge : (1 : ℝ) ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT) := by
      have h := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hK_pos))
      rwa [inv_mul_cancel₀ hK_ne] at h
    constructor
    · unfold interactionEntropyPenalty
      exact mul_nonneg (le_of_lt hRT) (Real.log_nonneg havg_ge)
    · rintro ⟨k₁, k₂, hne⟩
      have hex_ne : ∃ k : Fin K, (dE k - sampleMean dE) / RT ≠ 0 := by
        by_contra hall
        push Not at hall
        have h1 : dE k₁ = sampleMean dE := by
          have := (div_eq_zero_iff.mp (hall k₁)).resolve_right (ne_of_gt hRT)
          linarith
        have h2 : dE k₂ = sampleMean dE := by
          have := (div_eq_zero_iff.mp (hall k₂)).resolve_right (ne_of_gt hRT)
          linarith
        exact hne (h1.trans h2.symm)
      rcases hex_ne with ⟨k₀, hk₀⟩
      have hsum_gt : (K : ℝ) < ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT) := by
        have h1 : ∑ k : Fin K, ((dE k - sampleMean dE) / RT + 1) <
            ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT) :=
          Finset.sum_lt_sum (fun k _ => Real.add_one_le_exp _)
            ⟨k₀, Finset.mem_univ k₀, Real.add_one_lt_exp hk₀⟩
        rw [Finset.sum_add_distrib, hsum_zero, zero_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
        exact h1
      have havg_gt : (1 : ℝ) < (K : ℝ)⁻¹ * ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT) := by
        have h := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hK_pos)
        rwa [inv_mul_cancel₀ hK_ne] at h
      unfold interactionEntropyPenalty
      exact mul_pos hRT (Real.log_pos havg_gt)
  · intro γ s_c s_p s_l b
    unfold mmpbsaBindDiff gNonpolarSASA; ring
  · intro s_c s_p s_l hbur
    unfold mmpbsaBindDiff gNonpolarSASA witnessRifai2019Params
    nlinarith
  · intro γ dSASA_A dSASA_B b; ring

/-! ### Suite 5: Poisson-Boltzmann Operator, Dielectric Scaling & Verbatim Erratum 1 (`Eq. 12`, `Table 3`) -/

/-- **Suite 5 (`Eq. 12`, `Table 3`, Verbatim Erratum 1)**:
    Proves exact Dirichlet + `phi sinh(phi)` energy positivity and uniqueness of the repaired
    elliptic Poisson-Boltzmann operator `div(eps grad phi) - eps kappa^2 sinh(phi)` (contrasting
    with **Verbatim Erratum 1a**'s ill-typed inner divergence `div(eps * div(phi))` in Eq. 12),
    **Verbatim Erratum 1b** (missing elementary charge `e` in Eq. 12's source term
    `4 pi rho^f / (k_B T)` under dimensionless `phi = e psi / (k_B T)`), **Verbatim Erratum 1c**
    (strict cubic linearization gap `sinh(phi) - phi >= phi^3 / 6` between nonlinear Eq. 12 and
    `g_mmpbsa`'s linear PB solver), exact Born and Onsager dielectric scaling for
    `eps_in in {1, 2, 4, 8}` (`eps_out = 80`), consistent vs. unscaled-vacuum-`V_ele` cycle
    mismatch, and exact electrostatic-polar variance cancellation explaining `MM/PBSA_{noele}`'s
    collapse (`r_P = 0.20`). -/
theorem solution_pb_operator_dielectric_and_erratum1 :
    (∀ {V : ℕ} (epsEdge : Fin V → Fin V → ℝ) (epsNode kappa φ : Fin V → ℝ),
      (∀ i j, epsEdge i j = epsEdge j i ∧ 0 ≤ epsEdge i j) →
      (∀ i, 0 ≤ epsNode i) →
      pbNonlinearEnergy epsEdge epsNode kappa φ =
        ((1 : ℝ) / 2) * (∑ i : Fin V, ∑ j : Fin V, epsEdge i j * (φ i - φ j) ^ 2) +
          (∑ i : Fin V, epsNode i * kappa i ^ 2 * φ i * Real.sinh (φ i)) ∧
      0 ≤ pbNonlinearEnergy epsEdge epsNode kappa φ) ∧
    (∀ a b : ℝ, a ≠ b → 0 < (a - b) * (Real.sinh a - Real.sinh b)) ∧
    (∀ e kT ρ : ℝ, 0 < e → 0 < kT → e ≠ 1 → ρ ≠ 0 →
      (4 * Real.pi * e * ρ) / kT - (4 * Real.pi * ρ) / kT =
        4 * Real.pi * ρ * (e - 1) / kT ∧
      (4 * Real.pi * e * ρ) / kT ≠ (4 * Real.pi * ρ) / kT) ∧
    (∀ D eps kappa φ rhs : ℝ, 0 < eps → kappa ≠ 0 → 0 < φ →
      pbLinearResidual D eps kappa φ rhs - pbNonlinearResidual D eps kappa φ rhs =
        eps * kappa ^ 2 * (Real.sinh φ - φ) ∧
      eps * kappa ^ 2 * (φ ^ 3 / 6) ≤
        pbLinearResidual D eps kappa φ rhs - pbNonlinearResidual D eps kappa φ rhs ∧
      0 < pbLinearResidual D eps kappa φ rhs - pbNonlinearResidual D eps kappa φ rhs) ∧
    (∀ C e1 e2 eOut : ℝ, 0 < C → 0 < e1 → e1 < e2 →
      bornDesolvationPenalty C e2 eOut < bornDesolvationPenalty C e1 eOut ∧
      bornDesolvationPenalty C eOut eOut = 0) ∧
    (bornDesolvationPenalty 1 1 80 = (79 : ℝ) / 80 ∧
      bornDesolvationPenalty 1 2 80 = (39 : ℝ) / 80 ∧
      bornDesolvationPenalty 1 4 80 = (19 : ℝ) / 80 ∧
      bornDesolvationPenalty 1 8 80 = (9 : ℝ) / 80) ∧
    (∀ vEle C eIn eOut : ℝ, 0 < eIn →
      totalElecUnscaled vEle C eIn eOut - totalElecConsistent vEle C eIn eOut =
        vEle * (1 - 1 / eIn)) ∧
    (∀ muSq e1 e2 eOut : ℝ, 0 < muSq → 0 < e1 → e1 < e2 → e2 ≤ eOut →
      onsagerDipoleSolv muSq e1 eOut < onsagerDipoleSolv muSq e2 eOut ∧
      onsagerDipoleSolv muSq e2 eOut ≤ 0) ∧
    (∀ {N : ℕ} (E P : Fin N → ℝ),
      sampleVar (fun i => E i + P i) = sampleVar E + sampleVar P + 2 * sampleCov E P ∧
      (sampleCov E P < -(sampleVar E) / 2 → sampleVar (fun i => E i + P i) < sampleVar P)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V epsEdge epsNode kappa φ hedge hnode
    have hdir : ∑ i : Fin V, φ i * pbEllipticOp epsEdge φ i =
        ((1 : ℝ) / 2) * ∑ i : Fin V, ∑ j : Fin V, epsEdge i j * (φ i - φ j) ^ 2 := by
      unfold pbEllipticOp
      have h1 : ∑ i : Fin V, φ i * (∑ j : Fin V, epsEdge i j * (φ i - φ j)) =
          ∑ i : Fin V, ∑ j : Fin V, epsEdge i j * φ i * (φ i - φ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      have h2 : ∑ i : Fin V, ∑ j : Fin V, epsEdge i j * φ i * (φ i - φ j) =
          ∑ i : Fin V, ∑ j : Fin V, epsEdge i j * φ j * (φ j - φ i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [(hedge j i).1]
      have hadd : (∑ i : Fin V, ∑ j : Fin V, epsEdge i j * φ i * (φ i - φ j)) +
          (∑ i : Fin V, ∑ j : Fin V, epsEdge i j * φ j * (φ j - φ i)) =
          ∑ i : Fin V, ∑ j : Fin V, epsEdge i j * (φ i - φ j) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      linarith
    have heq : pbNonlinearEnergy epsEdge epsNode kappa φ =
        ((1 : ℝ) / 2) * (∑ i : Fin V, ∑ j : Fin V, epsEdge i j * (φ i - φ j) ^ 2) +
          (∑ i : Fin V, epsNode i * kappa i ^ 2 * φ i * Real.sinh (φ i)) := by
      unfold pbNonlinearEnergy
      rw [hdir]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hnn1 : 0 ≤ ((1 : ℝ) / 2) * ∑ i : Fin V, ∑ j : Fin V, epsEdge i j * (φ i - φ j) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hedge i j).2 (sq_nonneg _))
    have hnn2 : 0 ≤ ∑ i : Fin V, epsNode i * kappa i ^ 2 * φ i * Real.sinh (φ i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hms := mul_sinh_nonneg (φ i)
      have hpre : 0 ≤ epsNode i * kappa i ^ 2 := mul_nonneg (hnode i) (sq_nonneg _)
      have hre : epsNode i * kappa i ^ 2 * φ i * Real.sinh (φ i) =
          (epsNode i * kappa i ^ 2) * (φ i * Real.sinh (φ i)) := by ring
      rw [hre]
      exact mul_nonneg hpre hms
    linarith
  · intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hs : Real.sinh a < Real.sinh b := sinh_strictMono_local hlt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hs)
    · have hs : Real.sinh b < Real.sinh a := sinh_strictMono_local hgt
      exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hs)
  · intro e kT ρ he hkT he1 hρ
    have hdiff : (4 * Real.pi * e * ρ) / kT - (4 * Real.pi * ρ) / kT =
        4 * Real.pi * ρ * (e - 1) / kT := by ring
    refine ⟨hdiff, ?_⟩
    intro hc
    have hz : 4 * Real.pi * ρ * (e - 1) / kT = 0 := by linarith
    have hnum : 4 * Real.pi * ρ * (e - 1) = 0 := (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt hkT)
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h1 : (4 * Real.pi * ρ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) hρ
    have h2 : e - 1 = 0 := (mul_eq_zero.mp hnum).resolve_left h1
    exact he1 (by linarith)
  · intro D eps kappa φ rhs heps hkap hφ
    have hdiff : pbLinearResidual D eps kappa φ rhs - pbNonlinearResidual D eps kappa φ rhs =
        eps * kappa ^ 2 * (Real.sinh φ - φ) := by
      unfold pbLinearResidual pbNonlinearResidual; ring
    have hcub := sinh_ge_cubic φ (le_of_lt hφ)
    have hpre : 0 < eps * kappa ^ 2 := mul_pos heps (sq_pos_of_ne_zero hkap)
    refine ⟨hdiff, ?_, ?_⟩
    · rw [hdiff]
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpre)
    · rw [hdiff]
      have hpos : 0 < φ ^ 3 / 6 := by positivity
      exact mul_pos hpre (by linarith)
  · intro C e1 e2 eOut hC he1 hlt
    unfold bornDesolvationPenalty
    constructor
    · have hinv : 1 / e2 < 1 / e1 := one_div_lt_one_div_of_lt he1 hlt
      exact mul_lt_mul_of_pos_left (by linarith) hC
    · ring
  · unfold bornDesolvationPenalty
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro vEle C eIn eOut _
    unfold totalElecUnscaled totalElecConsistent; ring
  · intro muSq e1 e2 eOut hmu he1 hlt hle
    unfold onsagerDipoleSolv
    have he2 : 0 < e2 := lt_trans he1 hlt
    have heOut : 0 < eOut := lt_of_lt_of_le he2 hle
    have hd1 : 0 < e1 * (2 * eOut + e1) := by positivity
    have hd2 : 0 < e2 * (2 * eOut + e2) := by positivity
    constructor
    · rw [div_lt_div_iff₀ hd1 hd2]
      have hnum : (eOut - e2) * (e1 * (2 * eOut + e1)) <
          (eOut - e1) * (e2 * (2 * eOut + e2)) := by
        have hfact : (eOut - e1) * (e2 * (2 * eOut + e2)) -
            (eOut - e2) * (e1 * (2 * eOut + e1)) =
            (e2 - e1) * (2 * eOut ^ 2 + eOut * e1 + e2 * (eOut - e1)) := by ring
        have hpos : 0 < (e2 - e1) * (2 * eOut ^ 2 + eOut * e1 + e2 * (eOut - e1)) := by
          have hgap : 0 < eOut - e1 := by linarith
          exact mul_pos (sub_pos.mpr hlt) (by positivity)
        linarith
      nlinarith
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hd2)
  · intro N E P
    have hmean : sampleMean (fun i => E i + P i) = sampleMean E + sampleMean P := by
      unfold sampleMean
      rw [Finset.sum_add_distrib, mul_add]
    have hvar : sampleVar (fun i => E i + P i) =
        sampleVar E + sampleVar P + 2 * sampleCov E P := by
      unfold sampleVar sampleCov
      have hsum : ∑ i : Fin N, ((E i + P i) - sampleMean (fun j => E j + P j)) ^ 2 =
          (∑ i : Fin N, (E i - sampleMean E) ^ 2) +
          (∑ i : Fin N, (P i - sampleMean P) ^ 2) +
          2 * ∑ i : Fin N, (E i - sampleMean E) * (P i - sampleMean P) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hmean]; ring
      rw [hsum]; ring
    refine ⟨hvar, ?_⟩
    intro hcov
    linarith

/-! ### Suite 6: Statistical Error & Correlation Metrics, Allen PRESS & Verbatim Erratum 4 (`Tables 1-2`) -/

/-- **Suite 6 (`Tables 1-2`, Verbatim Erratum 4)**:
    Proves Cauchy-Schwarz `|r_P| <= 1`, exact positive/negative affine invariance of Pearson
    `r_P`, the exact bias-slope decomposition
    `R^2_det = r_P^2 - ((mean(yhat) - mean(y))^2 + (sd(yhat) - r_P sd(y))^2) / var(y) <= r_P^2`,
    the exact 1D Allen PRESS LOO-CV leverage identity `e_i^LOO = e_i / (1 - h_i)` proving
    `RMSE <= SDEP` and `q^2 <= R^2_det <= r_P^2` unconditionally, **Verbatim Erratum 4a**
    (masking strictly negative training `R^2_det = -0.136` for `LIE_mult` and creating a
    `>28.3`-unit phantom gap between `r^2 = +0.05` and `R^2_det = -28.33` for `LIE_{alpha=0}`
    in Table 2), and **Verbatim Erratum 4b** (refuting Section 3.1's prose claim that
    `LIE_{gamma=-10.24}` did not increase correlation coefficients over `LIE_single`). -/
theorem solution_stats_metrics_table2_erratum4 :
    (∀ {N : ℕ} (x y : Fin N → ℝ),
      0 < sampleVar x → 0 < sampleVar y →
      -1 ≤ pearsonR x y ∧ pearsonR x y ≤ 1 ∧ (pearsonR x y) ^ 2 ≤ 1) ∧
    (∀ {N : ℕ} (a b : ℝ) (x y : Fin N → ℝ),
      0 < N → 0 < a → pearsonR (fun i => a * x i + b) y = pearsonR x y) ∧
    (∀ {N : ℕ} (a b : ℝ) (x y : Fin N → ℝ),
      0 < N → a < 0 → pearsonR (fun i => a * x i + b) y = -pearsonR x y) ∧
    (∀ {N : ℕ} (y yhat : Fin N → ℝ),
      0 < N → 0 < sampleVar y → 0 < sampleVar yhat →
      r2Det y yhat = (pearsonR y yhat) ^ 2 -
        ((sampleMean yhat - sampleMean y) ^ 2 +
          (Real.sqrt (sampleVar yhat) - pearsonR y yhat * Real.sqrt (sampleVar y)) ^ 2) /
          sampleVar y ∧
      r2Det y yhat ≤ (pearsonR y yhat) ^ 2) ∧
    (∀ {N : ℕ} (y x : Fin N → ℝ) (i : Fin N),
      0 < (∑ j : Fin N, x j ^ 2) →
      leverage1D x i < 1 →
      0 ≤ leverage1D x i ∧
      y i - ols1DAlphaLOO y x i * x i =
        (y i - ols1DAlpha y x * x i) / (1 - leverage1D x i) ∧
      (y i - ols1DAlpha y x * x i) ^ 2 ≤ (y i - ols1DAlphaLOO y x i * x i) ^ 2) ∧
    (q2FromSdep witnessTable2.rmseMult (sampleVar table1DgExp) < -(13 : ℝ) / 100 ∧
      -(31 : ℝ) / 100 < q2FromSdep witnessTable2.sdepMult (sampleVar table1DgExp) ∧
      q2FromSdep witnessTable2.sdepMult (sampleVar table1DgExp) < -(29 : ℝ) / 100 ∧
      q2FromSdep witnessTable2.rmseAlpha0 (sampleVar table1DgExp) < -(283 : ℝ) / 10 ∧
      (283 : ℝ) / 10 <
        witnessTable2.r2Alpha0 - q2FromSdep witnessTable2.rmseAlpha0 (sampleVar table1DgExp) ∧
      q2FromSdep witnessTable2.sdepAlpha0 (sampleVar table1DgExp) < -(298 : ℝ) / 10) ∧
    (witnessTable2.rmseGamma < witnessTable2.rmseSingle ∧
      witnessTable2.rmseSingle - witnessTable2.rmseGamma = (21 : ℝ) / 100 ∧
      witnessTable2.sdepGamma < witnessTable2.sdepSingle ∧
      witnessTable2.sdepSingle - witnessTable2.sdepGamma = (12 : ℝ) / 100 ∧
      witnessTable2.q2Single < witnessTable2.q2Gamma ∧
      witnessTable2.rhoSingle < witnessTable2.rhoGamma ∧
      q2FromSdep witnessTable2.rmseSingle (sampleVar table1DgExp) <
        q2FromSdep witnessTable2.rmseGamma (sampleVar table1DgExp)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N x y hvx hvy
    have hprod : 0 < sampleVar x * sampleVar y := mul_pos hvx hvy
    have hcs := sampleCov_sq_le_mul_var x y
    have hsq : (pearsonR x y) ^ 2 ≤ 1 := by
      unfold pearsonR
      rw [div_pow, Real.sq_sqrt (le_of_lt hprod)]
      exact (div_le_one hprod).mpr hcs
    have habs : |pearsonR x y| ≤ 1 := by
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
      exact this
    exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2, hsq⟩
  · intro N a b x y hN ha
    unfold pearsonR
    rw [sampleCov_affine_left hN a b x y, sampleVar_affine hN a b x]
    have hmul : a ^ 2 * sampleVar x * sampleVar y = a ^ 2 * (sampleVar x * sampleVar y) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha)]
    exact mul_div_mul_left _ _ (ne_of_gt ha)
  · intro N a b x y hN ha
    unfold pearsonR
    rw [sampleCov_affine_left hN a b x y, sampleVar_affine hN a b x]
    have hmul : a ^ 2 * sampleVar x * sampleVar y = (-a) ^ 2 * (sampleVar x * sampleVar y) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg (-a)), Real.sqrt_sq (by linarith)]
    have hna : -a ≠ 0 := ne_of_gt (by linarith)
    rw [show a * sampleCov x y = -((-a) * sampleCov x y) by ring, neg_div,
      mul_div_mul_left _ _ hna]
  · intro N y yhat hN hvy hvyhat
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hvy_ne : sampleVar y ≠ 0 := ne_of_gt hvy
    have hprod : 0 < sampleVar y * sampleVar yhat := mul_pos hvy hvyhat
    have hmse_exp : mse y yhat =
        (sampleMean yhat - sampleMean y) ^ 2 + sampleVar y + sampleVar yhat -
          2 * sampleCov y yhat := by
      unfold mse sampleVar sampleCov
      have hcy := sum_centered_eq_zero hN y
      have hcyh := sum_centered_eq_zero hN yhat
      have hsum : ∑ i : Fin N, (y i - yhat i) ^ 2 =
          (∑ i : Fin N, (y i - sampleMean y) ^ 2) +
          (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) -
          2 * (∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) +
          2 * (sampleMean y - sampleMean yhat) * (∑ i : Fin N, (y i - sampleMean y)) -
          2 * (sampleMean y - sampleMean yhat) * (∑ i : Fin N, (yhat i - sampleMean yhat)) +
          ∑ _i : Fin N, (sampleMean yhat - sampleMean y) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hsum, hcy, hcyh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]; ring
    have hcov_r : sampleCov y yhat =
        pearsonR y yhat * Real.sqrt (sampleVar y) * Real.sqrt (sampleVar yhat) := by
      unfold pearsonR
      rw [Real.sqrt_mul (le_of_lt hvy)]
      have hsy : Real.sqrt (sampleVar y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hvy)
      have hsyh : Real.sqrt (sampleVar yhat) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hvyhat)
      field_simp [hsy, hsyh]
    have hsq_y : Real.sqrt (sampleVar y) ^ 2 = sampleVar y := Real.sq_sqrt (le_of_lt hvy)
    have hsq_yh : Real.sqrt (sampleVar yhat) ^ 2 = sampleVar yhat := Real.sq_sqrt (le_of_lt hvyhat)
    have hmse_decomp : mse y yhat =
        (sampleMean yhat - sampleMean y) ^ 2 +
        (Real.sqrt (sampleVar yhat) - pearsonR y yhat * Real.sqrt (sampleVar y)) ^ 2 +
        (1 - (pearsonR y yhat) ^ 2) * sampleVar y := by
      rw [hmse_exp, hcov_r]
      nlinarith [hsq_y, hsq_yh]
    have hr2_eq : r2Det y yhat = (pearsonR y yhat) ^ 2 -
        ((sampleMean yhat - sampleMean y) ^ 2 +
          (Real.sqrt (sampleVar yhat) - pearsonR y yhat * Real.sqrt (sampleVar y)) ^ 2) /
          sampleVar y := by
      unfold r2Det
      rw [hmse_decomp]
      field_simp [hvy_ne]; ring
    refine ⟨hr2_eq, ?_⟩
    rw [hr2_eq]
    have hpen : 0 ≤ ((sampleMean yhat - sampleMean y) ^ 2 +
        (Real.sqrt (sampleVar yhat) - pearsonR y yhat * Real.sqrt (sampleVar y)) ^ 2) /
        sampleVar y :=
      div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hvy)
    linarith
  · intro N y x i hxx hlev
    set Sxx := ∑ j : Fin N, x j ^ 2
    set Sxy := ∑ j : Fin N, x j * y j
    have hSxx_ne : Sxx ≠ 0 := ne_of_gt hxx
    have hlev_nn : 0 ≤ leverage1D x i := div_nonneg (sq_nonneg _) (le_of_lt hxx)
    have h1mh_pos : 0 < 1 - leverage1D x i := sub_pos.mpr hlev
    have hden_eq : Sxx - x i ^ 2 = Sxx * (1 - leverage1D x i) := by
      unfold leverage1D
      change Sxx - x i ^ 2 = Sxx * (1 - x i ^ 2 / Sxx)
      field_simp [hSxx_ne]
    have hden_ne : Sxx - x i ^ 2 ≠ 0 := by
      rw [hden_eq]; exact mul_ne_zero hSxx_ne (ne_of_gt h1mh_pos)
    have hpress : y i - ols1DAlphaLOO y x i * x i =
        (y i - ols1DAlpha y x * x i) / (1 - leverage1D x i) := by
      unfold ols1DAlphaLOO ols1DAlpha leverage1D
      change y i - (Sxy - x i * y i) / (Sxx - x i ^ 2) * x i =
        (y i - Sxy / Sxx * x i) / (1 - x i ^ 2 / Sxx)
      have h1mh_ne : 1 - x i ^ 2 / Sxx ≠ 0 := ne_of_gt h1mh_pos
      field_simp [hSxx_ne, hden_ne, h1mh_ne]
      ring
    refine ⟨hlev_nn, hpress, ?_⟩
    rw [hpress, div_pow]
    have h1mh_le1 : 1 - leverage1D x i ≤ 1 := by linarith
    have hsq_le1 : (1 - leverage1D x i) ^ 2 ≤ 1 := by nlinarith
    have hsq_pos : 0 < (1 - leverage1D x i) ^ 2 := sq_pos_of_pos h1mh_pos
    exact (le_div_iff₀ hsq_pos).mpr (by nlinarith [sq_nonneg (y i - ols1DAlpha y x * x i)])
  · rw [table1_var]
    unfold q2FromSdep witnessTable2
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [table1_var]
    unfold q2FromSdep witnessTable2
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Suite 7: Complete Published SIRT1 Tables 1-3 Hierarchies, Fig. 4 & Verbatim Erratum 5a -/

/-- **Suite 7 (`Tables 1-3`, `Fig. 4`, Verbatim Erratum 5a)**:
    Verifies the complete published SIRT1 performance hierarchies across Table 2 (proving
    `vdw_bound` strictly dominates across all 6 metrics, `LIE_{beta=0}` and `LIE_{first1ns}`
    improve LOO-CV over `LIE_single`, and all published Table 2 `q^2` rows agree with
    `1 - SDEP^2 / sampleVar(table1DgExp)` within `+-0.005`), Table 3 (proving `eps_in = 2`
    peaks over `{1, 4, 8}`, `MM/PBSA_{vdW}` and `MM/PBSA_{SASA}` outperform full
    `MM/PBSA_{eps=2}`, `MM/PBSA_{polar}` has negative correlation `-0.60`, and `MM/PBSA_{noele}`
    collapses to `r^2 = 0.04`), Fig. 4's `22/27 > 80%` supervised pose recovery and ligand 19
    weight simplex, and **Verbatim Erratum 5a** (Table 3 caption citing 4 metrics including
    phantom `q^2` vs. 3 published columns). -/
theorem solution_published_sirt1_tables_and_audit :
    (witnessTable2.rmseVdwBound < witnessTable2.rmseFirst1ns ∧
      witnessTable2.rmseFirst1ns < witnessTable2.rmseGamma ∧
      witnessTable2.rmseGamma < witnessTable2.rmseSingle ∧
      witnessTable2.rmseSingle < witnessTable2.rmseBeta0 ∧
      witnessTable2.rmseBeta0 < witnessTable2.rmseComb ∧
      witnessTable2.rmseComb < witnessTable2.rmseVdwUnbound ∧
      witnessTable2.rmseVdwUnbound < witnessTable2.rmseMult ∧
      witnessTable2.rmseMult < witnessTable2.rmseAlpha0) ∧
    (witnessTable2.sdepVdwBound < witnessTable2.sdepFirst1ns ∧
      witnessTable2.sdepFirst1ns < witnessTable2.sdepBeta0 ∧
      witnessTable2.sdepBeta0 < witnessTable2.sdepGamma ∧
      witnessTable2.sdepGamma < witnessTable2.sdepSingle ∧
      witnessTable2.q2Single < witnessTable2.q2Beta0 ∧
      witnessTable2.q2Beta0 < witnessTable2.q2VdwBound ∧
      witnessTable2.r2Single < witnessTable2.r2First1ns ∧
      witnessTable2.r2First1ns < witnessTable2.r2VdwBound) ∧
    (|q2FromSdep witnessTable2.sdepSingle (sampleVar table1DgExp) - witnessTable2.q2Single| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepGamma (sampleVar table1DgExp) - witnessTable2.q2Gamma| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepMult (sampleVar table1DgExp) - witnessTable2.q2Mult| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepComb (sampleVar table1DgExp) - witnessTable2.q2Comb| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepFirst1ns (sampleVar table1DgExp) - witnessTable2.q2First1ns| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepBeta0 (sampleVar table1DgExp) - witnessTable2.q2Beta0| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepVdwBound (sampleVar table1DgExp) - witnessTable2.q2VdwBound| < (1 : ℝ) / 200 ∧
      |q2FromSdep witnessTable2.sdepVdwUnbound (sampleVar table1DgExp) - witnessTable2.q2VdwUnbound| < (1 : ℝ) / 200) ∧
    (witnessTable3.r2Eps8 < witnessTable3.r2Eps4 ∧
      witnessTable3.r2Eps4 < witnessTable3.r2Eps1 ∧
      witnessTable3.r2Eps1 < witnessTable3.r2Eps2 ∧
      witnessTable3.rPEps8 < witnessTable3.rPEps4 ∧
      witnessTable3.rPEps4 < witnessTable3.rPEps1 ∧
      witnessTable3.rPEps1 < witnessTable3.rPEps2) ∧
    (witnessTable3.r2NoEle < witnessTable3.r2Ele ∧
      witnessTable3.r2Ele < witnessTable3.r2Polar ∧
      witnessTable3.r2Polar < witnessTable3.r2Eps2 ∧
      witnessTable3.r2Eps2 < witnessTable3.r2NoPolar ∧
      witnessTable3.r2NoPolar < witnessTable3.r2SASA ∧
      witnessTable3.r2SASA < witnessTable3.r2VdW ∧
      witnessTable3.rPPolar < 0 ∧
      witnessTable3.rPEps2 < witnessTable2.rPSingle ∧
      witnessTable2.rPVdwBound < witnessTable3.rPVdW) ∧
    (witnessRifai2019Params.nPose0Dominant + witnessRifai2019Params.nDockedDominant = 27 ∧
      (4 : ℝ) / 5 < (witnessRifai2019Params.nPose0Dominant : ℝ) / (witnessRifai2019Params.nLigands : ℝ) ∧
      (∑ i : Fin 4, fig4WeightsLigand19 i) = 1 ∧
      fig4WeightsLigand19 ⟨0, by decide⟩ < fig4WeightsLigand19 ⟨1, by decide⟩ ∧
      witnessTable3.captionMetricCount = 4 ∧
      witnessTable3.actualColumnCount = 3 ∧
      witnessTable3.captionMetricCount - witnessTable3.actualColumnCount = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessTable2
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  · unfold witnessTable2
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  · rw [table1_var]
    unfold q2FromSdep witnessTable2
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  · unfold witnessTable3
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · unfold witnessTable2 witnessTable3
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by unfold witnessRifai2019Params; norm_num,
      by unfold witnessRifai2019Params; norm_num, ?_, ?_,
      by unfold witnessTable3; norm_num, by unfold witnessTable3; norm_num,
      by unfold witnessTable3; norm_num⟩
    · unfold fig4WeightsLigand19
      rw [Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · unfold fig4WeightsLigand19
      norm_num

end

end BioProblems.SIRT1LigandLIEMMPBSA
