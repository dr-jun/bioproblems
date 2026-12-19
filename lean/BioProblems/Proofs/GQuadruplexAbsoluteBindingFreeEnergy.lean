import BioProblems.Statements.GQuadruplexAbsoluteBindingFreeEnergy

/-!
# Formal Proofs for Ligand-Binding Specificity in c-MYC G-Quadruplex DNA

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata (audited directly against `PMC5825213.xml`) for:

Nanjie Deng, Lauren Wickstrom, Piotr Cieplak, Clement Lin & Danzhou Yang (2017), *Resolving the
Ligand-Binding Specificity in c-MYC G-Quadruplex DNA: Absolute Binding Free Energy Calculations
and SPR Experiment*, *The Journal of Physical Chemistry B* 121(46), 10484-10497,
DOI:10.1021/acs.jpcb.7b09406, PMID:29086571, PMCID:PMC5825213.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.GQuadruplexAbsoluteBindingFreeEnergy

noncomputable section

open Finset

/-! ### Auxiliary Analytical, Statistical & Numerical Helpers -/

private lemma exp_one_bounds :
    (27182 : ℝ) / 10000 < Real.exp 1 ∧ Real.exp 1 < (27183 : ℝ) / 10000 := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

private lemma exp_fifteen_bounds :
    ((27182 : ℝ) / 10000) ^ 15 < Real.exp 15 ∧ Real.exp 15 < ((27183 : ℝ) / 10000) ^ 15 := by
  have ⟨hlo, hhi⟩ := exp_one_bounds
  have h15 : Real.exp 15 = (Real.exp 1) ^ 15 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h15]
  constructor
  · exact pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  · exact pow_lt_pow_left₀ hhi (le_of_lt (Real.exp_pos 1)) (by norm_num)

private lemma log_3270000_bounds :
    (15 : ℝ) < Real.log 3270000 ∧ Real.log 3270000 < (15001 : ℝ) / 1000 := by
  have ⟨h15_lo, h15_hi⟩ := exp_fifteen_bounds
  constructor
  · have hlt : Real.exp 15 < 3270000 := by
      have hnum : ((27183 : ℝ) / 10000) ^ 15 < 3270000 := by norm_num
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 15) hlt
    simpa [Real.log_exp] using hlog
  · have hstep : (1001 : ℝ) / 1000 ≤ Real.exp ((1 : ℝ) / 1000) := by
      have h := Real.add_one_le_exp ((1 : ℝ) / 1000)
      linarith
    have hmul : ((27182 : ℝ) / 10000) ^ 15 * ((1001 : ℝ) / 1000) <
        Real.exp 15 * Real.exp ((1 : ℝ) / 1000) := by
      have h1 : ((27182 : ℝ) / 10000) ^ 15 * ((1001 : ℝ) / 1000) <
          Real.exp 15 * ((1001 : ℝ) / 1000) :=
        mul_lt_mul_of_pos_right h15_lo (by norm_num)
      have h2 : Real.exp 15 * ((1001 : ℝ) / 1000) ≤
          Real.exp 15 * Real.exp ((1 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos 15))
      linarith
    have hexp_eq : Real.exp 15 * Real.exp ((1 : ℝ) / 1000) = Real.exp ((15001 : ℝ) / 1000) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hnum : (3270000 : ℝ) < ((27182 : ℝ) / 10000) ^ 15 * ((1001 : ℝ) / 1000) := by norm_num
    have hlt : (3270000 : ℝ) < Real.exp ((15001 : ℝ) / 1000) := by linarith
    have hlog := Real.log_lt_log (by norm_num) hlt
    simpa [Real.log_exp] using hlog

private lemma exp_lower_pow (y : ℝ) (n : ℕ) (hn : n ≠ 0) (hy : 0 ≤ 1 + y / (n : ℝ)) :
    (1 + y / (n : ℝ)) ^ n ≤ Real.exp y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1 : 1 + y / (n : ℝ) ≤ Real.exp (y / (n : ℝ)) := by
    have h := Real.add_one_le_exp (y / (n : ℝ))
    linarith
  have hp : (1 + y / (n : ℝ)) ^ n ≤ (Real.exp (y / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ hy h1 n
  have heq : (Real.exp (y / (n : ℝ))) ^ n = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hn_pos]
  rwa [heq] at hp

private lemma exp_upper_inv_pow (y : ℝ) (n : ℕ) (hn : n ≠ 0) (hy : 0 < 1 - y / (n : ℝ)) :
    Real.exp y ≤ ((1 - y / (n : ℝ)) ^ n)⁻¹ := by
  have hlow : (1 - y / (n : ℝ)) ^ n ≤ Real.exp (-y) := by
    have h := exp_lower_pow (-y) n hn (by rw [neg_div]; linarith)
    simpa [neg_div, sub_eq_add_neg] using h
  have hpow_pos : 0 < (1 - y / (n : ℝ)) ^ n := pow_pos hy n
  have hinv := (inv_le_inv₀ (Real.exp_pos (-y)) hpow_pos).mpr hlow
  simpa [Real.exp_neg, inv_inv] using hinv

private lemma hasDerivAt_sprAssocSol (k_on k_off R_max C t : ℝ) :
    HasDerivAt (sprAssocSol k_on k_off R_max C)
      (sprEqResponse k_on k_off R_max C * sprRelaxRate k_on k_off C *
        Real.exp (-sprRelaxRate k_on k_off C * t)) t := by
  unfold sprAssocSol
  have h1 : HasDerivAt (fun s : ℝ => -sprRelaxRate k_on k_off C * s)
      (-sprRelaxRate k_on k_off C * 1) t :=
    (hasDerivAt_id t).const_mul (-sprRelaxRate k_on k_off C)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-sprRelaxRate k_on k_off C * s))
      (Real.exp (-sprRelaxRate k_on k_off C * t) * (-sprRelaxRate k_on k_off C * 1)) t :=
    h1.exp
  have h3 := ((hasDerivAt_const t (1 : ℝ)).sub h2).const_mul (sprEqResponse k_on k_off R_max C)
  refine h3.congr_deriv ?_
  ring

private lemma hasDerivAt_sprDissocSol (k_off R0 t : ℝ) :
    HasDerivAt (sprDissocSol k_off R0) (-k_off * sprDissocSol k_off R0 t) t := by
  unfold sprDissocSol
  have h1 : HasDerivAt (fun s : ℝ => -k_off * s) (-k_off * 1) t :=
    (hasDerivAt_id t).const_mul (-k_off)
  have h2 := h1.exp.const_mul R0
  refine h2.congr_deriv ?_
  ring

private lemma replicaMean_add {N : ℕ} (x y : Fin N → ℝ) :
    replicaMean (fun r => x r + y r) = replicaMean x + replicaMean y := by
  unfold replicaMean
  rw [Finset.sum_add_distrib, mul_add]

private lemma replicaMean_sum {K N : ℕ} (X : Fin K → Fin N → ℝ) :
    replicaMean (fun r => ∑ i : Fin K, X i r) = ∑ i : Fin K, replicaMean (X i) := by
  unfold replicaMean
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma replicaVar_nonneg {N : ℕ} (x : Fin N → ℝ) :
    0 ≤ replicaVar x := by
  unfold replicaVar replicaCov
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hsum : 0 ≤ ∑ r : Fin N, (x r - replicaMean x) * (x r - replicaMean x) := by
    refine Finset.sum_nonneg fun r _ => ?_
    nlinarith
  exact mul_nonneg hN hsum

private lemma replicaCov_sq_le_var_mul_var {N : ℕ} (x y : Fin N → ℝ) :
    (replicaCov x y) ^ 2 ≤ replicaVar x * replicaVar y := by
  unfold replicaVar replicaCov
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N)))
    (f := fun r => x r - replicaMean x) (g := fun r => y r - replicaMean y)
  have hinv_nn : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcs hinv_nn
  have hlhs : ((N : ℝ)⁻¹ * ∑ r : Fin N, (x r - replicaMean x) * (y r - replicaMean y)) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * (∑ r : Fin N, (x r - replicaMean x) * (y r - replicaMean y)) ^ 2 := by
    ring
  have hrhs : ((N : ℝ)⁻¹ * ∑ r : Fin N, (x r - replicaMean x) * (x r - replicaMean x)) *
      ((N : ℝ)⁻¹ * ∑ r : Fin N, (y r - replicaMean y) * (y r - replicaMean y)) =
      ((N : ℝ)⁻¹) ^ 2 * ((∑ r : Fin N, (x r - replicaMean x) ^ 2) *
        (∑ r : Fin N, (y r - replicaMean y) ^ 2)) := by
    have hx : ∑ r : Fin N, (x r - replicaMean x) * (x r - replicaMean x) =
        ∑ r : Fin N, (x r - replicaMean x) ^ 2 :=
      Finset.sum_congr rfl fun r _ => (sq _).symm
    have hy : ∑ r : Fin N, (y r - replicaMean y) * (y r - replicaMean y) =
        ∑ r : Fin N, (y r - replicaMean y) ^ 2 :=
      Finset.sum_congr rfl fun r _ => (sq _).symm
    rw [hx, hy]; ring
  rw [hlhs, hrhs]
  exact hmul

private lemma replicaCov_abs_le_std_mul {N : ℕ} (x y : Fin N → ℝ) :
    |replicaCov x y| ≤ replicaStd x * replicaStd y := by
  unfold replicaStd
  have hsq : |replicaCov x y| ^ 2 ≤ (Real.sqrt (replicaVar x) * Real.sqrt (replicaVar y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (replicaVar_nonneg x), Real.sq_sqrt (replicaVar_nonneg y)]
    exact replicaCov_sq_le_var_mul_var x y
  have hnn : 0 ≤ Real.sqrt (replicaVar x) * Real.sqrt (replicaVar y) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (replicaCov x y)]

private lemma replicaVar_add {N : ℕ} (x y : Fin N → ℝ) :
    replicaVar (fun r => x r + y r) = replicaVar x + 2 * replicaCov x y + replicaVar y := by
  unfold replicaVar replicaCov
  have hsum :
      ∑ r : Fin N, ((x r + y r) - replicaMean (fun s => x s + y s)) *
          ((x r + y r) - replicaMean (fun s => x s + y s)) =
        (∑ r : Fin N, (x r - replicaMean x) * (x r - replicaMean x)) +
          2 * (∑ r : Fin N, (x r - replicaMean x) * (y r - replicaMean y)) +
          (∑ r : Fin N, (y r - replicaMean y) * (y r - replicaMean y)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [replicaMean_add]
    ring
  rw [hsum]
  ring

private lemma replicaStd_add_le {N : ℕ} (x y : Fin N → ℝ) :
    replicaStd (fun r => x r + y r) ≤ replicaStd x + replicaStd y := by
  have hcov : replicaCov x y ≤ replicaStd x * replicaStd y :=
    le_trans (le_abs_self _) (replicaCov_abs_le_std_mul x y)
  have hvar : replicaVar (fun r => x r + y r) ≤ (replicaStd x + replicaStd y) ^ 2 := by
    rw [replicaVar_add]
    unfold replicaStd at hcov ⊢
    rw [add_sq, Real.sq_sqrt (replicaVar_nonneg x), Real.sq_sqrt (replicaVar_nonneg y)]
    linarith
  have hnn : 0 ≤ replicaStd x + replicaStd y :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold replicaStd at hnn ⊢
  calc Real.sqrt (replicaVar (fun r => x r + y r))
      ≤ Real.sqrt ((Real.sqrt (replicaVar x) + Real.sqrt (replicaVar y)) ^ 2) :=
        Real.sqrt_le_sqrt hvar
    _ = Real.sqrt (replicaVar x) + Real.sqrt (replicaVar y) := Real.sqrt_sq hnn

private lemma replicaStd_neg {N : ℕ} (x : Fin N → ℝ) :
    replicaStd (fun r => -x r) = replicaStd x := by
  unfold replicaStd replicaVar replicaCov
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm : replicaMean (fun s => -x s) = -replicaMean x := by
    unfold replicaMean
    rw [Finset.sum_neg_distrib, mul_neg]
  rw [hm]
  ring

private lemma replicaStd_sum_le {ι : Type*} {N : ℕ} (s : Finset ι) (X : ι → Fin N → ℝ) :
    replicaStd (fun r => ∑ i ∈ s, X i r) ≤ ∑ i ∈ s, replicaStd (X i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    have h0 : replicaVar (fun _ : Fin N => (0 : ℝ)) = 0 := by
      unfold replicaVar replicaCov replicaMean
      simp
    unfold replicaStd
    rw [h0, Real.sqrt_zero]
  · intro a t ha ih
    have hfun : (fun r => ∑ i ∈ insert a t, X i r) =
        (fun r => X a r + ∑ i ∈ t, X i r) := by
      ext r; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact le_trans (replicaStd_add_le (X a) (fun r => ∑ i ∈ t, X i r))
      (add_le_add (le_refl _) ih)

private lemma replicaStd_reverse_triangle {K N : ℕ} (X : Fin K → Fin N → ℝ) (k : Fin K) :
    replicaStd (X k) - ∑ i ∈ Finset.univ.erase k, replicaStd (X i) ≤
      replicaStd (fun r => ∑ i : Fin K, X i r) := by
  have hsplit : X k = fun r =>
      (∑ i : Fin K, X i r) + (∑ i ∈ Finset.univ.erase k, -X i r) := by
    ext r
    have h := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin K)))
      (f := fun i => X i r) (Finset.mem_univ k)
    rw [Finset.sum_neg_distrib]
    linarith
  have h1 : replicaStd (X k) ≤
      replicaStd (fun r => ∑ i : Fin K, X i r) +
        replicaStd (fun r => ∑ i ∈ Finset.univ.erase k, -X i r) := by
    conv_lhs => rw [hsplit]
    exact replicaStd_add_le _ _
  have h2 : replicaStd (fun r => ∑ i ∈ Finset.univ.erase k, -X i r) ≤
      ∑ i ∈ Finset.univ.erase k, replicaStd (X i) := by
    calc replicaStd (fun r => ∑ i ∈ Finset.univ.erase k, -X i r)
        ≤ ∑ i ∈ Finset.univ.erase k, replicaStd (fun r => -X i r) :=
          replicaStd_sum_le (Finset.univ.erase k) (fun i r => -X i r)
      _ = ∑ i ∈ Finset.univ.erase k, replicaStd (X i) :=
          Finset.sum_congr rfl fun i _ => replicaStd_neg (X i)
  linarith

private lemma replicaVar_sum_uncorrelated {K N : ℕ} (X : Fin K → Fin N → ℝ)
    (huncorr : ∀ i j : Fin K, i ≠ j → replicaCov (X i) (X j) = 0) :
    replicaVar (fun r => ∑ i : Fin K, X i r) = ∑ i : Fin K, replicaVar (X i) := by
  unfold replicaVar replicaCov
  have hsum :
      (N : ℝ)⁻¹ * ∑ r : Fin N,
          ((∑ i : Fin K, X i r) - replicaMean (fun s => ∑ i : Fin K, X i s)) *
          ((∑ j : Fin K, X j r) - replicaMean (fun s => ∑ j : Fin K, X j s)) =
        ∑ i : Fin K, ∑ j : Fin K, replicaCov (X i) (X j) := by
    have hrew : ∀ r : Fin N,
        ((∑ i : Fin K, X i r) - replicaMean (fun s => ∑ i : Fin K, X i s)) *
          ((∑ j : Fin K, X j r) - replicaMean (fun s => ∑ j : Fin K, X j s)) =
        ∑ i : Fin K, ∑ j : Fin K,
          (X i r - replicaMean (X i)) * (X j r - replicaMean (X j)) := by
      intro r
      rw [replicaMean_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    calc (N : ℝ)⁻¹ * ∑ r : Fin N,
            ((∑ i : Fin K, X i r) - replicaMean (fun s => ∑ i : Fin K, X i s)) *
            ((∑ j : Fin K, X j r) - replicaMean (fun s => ∑ j : Fin K, X j s))
        = (N : ℝ)⁻¹ * ∑ r : Fin N, ∑ i : Fin K, ∑ j : Fin K,
            (X i r - replicaMean (X i)) * (X j r - replicaMean (X j)) := by
          congr 1; exact Finset.sum_congr rfl fun r _ => hrew r
      _ = ∑ i : Fin K, ∑ j : Fin K,
            (N : ℝ)⁻¹ * ∑ r : Fin N,
              (X i r - replicaMean (X i)) * (X j r - replicaMean (X j)) := by
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ i : Fin K, ∑ j : Fin K, replicaCov (X i) (X j) := rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    exact huncorr i j (Ne.symm hji)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Theorem Suite 1: SPR 1:1 Langmuir Kinetics, 2-Site Isotherm & Verbatim Erratum 1 -/

/-- **Suite 1 (`FD1`, `P8`, `P19`, `Table 1`, `P36`)**:
    Proves that `sprAssocSol` and `sprDissocSol` solve the verbatim SPR 1:1 Langmuir binding ODE
    `dR/dt = k_on C (R_max - R) - k_off R` and buffer-wash dissociation ODE `dR/dt = -k_off R`,
    establishes exact relaxation half-times, equilibrium isotherm equivalence, thermodynamic
    sign identities, the two-site independent G-quadruplex binding midpoint theorem
    `twoSiteFractionalOcc K_1 K_2 (1 / sqrt(K_1 K_2)) = 1/2`, and **Verbatim Erratum 1**
    (proving Table 1's `-8.94 ± 0.005 kcal/mol` matches `T = 300 K` [`-8.9426`] rather than the
    explicitly stated `25 C = 298.15 K` SPR temperature [`-8.8875`, rounds to `-8.89`], leaving
    a `> 10 sigma` discrepancy `> 0.05 kcal/mol`). -/
theorem solution_spr_langmuir_kinetics_and_erratum1 :
    (∀ k_on k_off R_max C t : ℝ, 0 < k_on → 0 < k_off → 0 < R_max → 0 < C →
      HasDerivAt (sprAssocSol k_on k_off R_max C)
        (sprLangmuirRHS k_on k_off R_max C (sprAssocSol k_on k_off R_max C t)) t ∧
      sprAssocSol k_on k_off R_max C 0 = 0 ∧
      (0 ≤ t → 0 ≤ sprAssocSol k_on k_off R_max C t ∧
        sprAssocSol k_on k_off R_max C t < sprEqResponse k_on k_off R_max C) ∧
      sprEqResponse k_on k_off R_max C < R_max ∧
      sprAssocSol k_on k_off R_max C (Real.log 2 / sprRelaxRate k_on k_off C) =
        sprEqResponse k_on k_off R_max C / 2) ∧
    (∀ k_off R0 t : ℝ, 0 < k_off → 0 < R0 →
      HasDerivAt (sprDissocSol k_off R0)
        (sprLangmuirRHS 0 k_off R0 0 (sprDissocSol k_off R0 t)) t ∧
      sprDissocSol k_off R0 0 = R0 ∧
      sprDissocSol k_off R0 (Real.log 2 / k_off) = R0 / 2) ∧
    (∀ k_on k_off R_max C RT : ℝ, 0 < k_on → 0 < k_off → 0 < R_max → 0 < C → 0 < RT →
      sprEqResponse k_on k_off R_max C = R_max * C / (sprKd k_on k_off + C) ∧
      sprEqResponse k_on k_off R_max C =
        R_max * (sprKa k_on k_off * C) / (1 + sprKa k_on k_off * C) ∧
      sprKa k_on k_off * sprKd k_on k_off = 1 ∧
      bindingFreeEnergyFromKa RT (sprKa k_on k_off) =
        bindingFreeEnergyFromKd RT (sprKd k_on k_off) ∧
      kdFromFreeEnergy RT (bindingFreeEnergyFromKd RT (sprKd k_on k_off)) =
        sprKd k_on k_off) ∧
    (∀ K1 K2 C RT : ℝ, 0 < K1 → 0 < K2 → 0 < C → 0 < RT →
      twoSiteFractionalOcc K1 K1 C = singleSiteFractionalOcc K1 C ∧
      twoSiteFractionalOcc K1 K2 (1 / Real.sqrt (K1 * K2)) = (1 : ℝ) / 2 ∧
      bindingFreeEnergyFromKa RT (K1 + K2) < bindingFreeEnergyFromKa RT K1 ∧
      bindingFreeEnergyFromKa RT (K1 + K2) < bindingFreeEnergyFromKa RT K2) ∧
    (∀ R T1 T2 Ka : ℝ,
      bindingFreeEnergyFromKa (R * T2) Ka - bindingFreeEnergyFromKa (R * T1) Ka =
        -R * (T2 - T1) * Real.log Ka) ∧
    ((3265000 : ℝ) < sprKa witnessDeng2017.kOn witnessDeng2017.kOff ∧
      sprKa witnessDeng2017.kOn witnessDeng2017.kOff < (3266000 : ℝ) ∧
      (38000 : ℝ) < (1000000000 : ℝ) / witnessDeng2017.kOn ∧
      -(889 : ℝ) / 100 <
        bindingFreeEnergyFromKa (molarGasConstKcal * tempSPR) witnessDeng2017.kaPub ∧
      bindingFreeEnergyFromKa (molarGasConstKcal * tempSPR) witnessDeng2017.kaPub <
        -(8885 : ℝ) / 1000 ∧
      -(8945 : ℝ) / 1000 <
        bindingFreeEnergyFromKa (molarGasConstKcal * tempMD) witnessDeng2017.kaPub ∧
      bindingFreeEnergyFromKa (molarGasConstKcal * tempMD) witnessDeng2017.kaPub <
        -(894 : ℝ) / 100 ∧
      10 * witnessDeng2017.ddGExpPub <
        bindingFreeEnergyFromKa (molarGasConstKcal * tempSPR) witnessDeng2017.kaPub -
          witnessDeng2017.dGExpPub) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k_on k_off R_max C t hkon hkoff hrmax hC
    have hkobs_pos : 0 < sprRelaxRate k_on k_off C := by
      unfold sprRelaxRate; positivity
    have hkobs_ne : sprRelaxRate k_on k_off C ≠ 0 := ne_of_gt hkobs_pos
    have hreq_pos : 0 < sprEqResponse k_on k_off R_max C := by
      unfold sprEqResponse; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_sprAssocSol k_on k_off R_max C t).congr_deriv ?_
      unfold sprLangmuirRHS sprAssocSol sprEqResponse sprRelaxRate
      have hden : k_on * C + k_off ≠ 0 := by positivity
      field_simp [hden]
      ring
    · unfold sprAssocSol; simp
    · intro ht
      unfold sprAssocSol
      have hexp_pos : 0 < Real.exp (-sprRelaxRate k_on k_off C * t) := Real.exp_pos _
      have hexp_le1 : Real.exp (-sprRelaxRate k_on k_off C * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      constructor
      · exact mul_nonneg (le_of_lt hreq_pos) (by linarith)
      · nlinarith
    · unfold sprEqResponse
      have hden : 0 < k_on * C + k_off := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith
    · unfold sprAssocSol
      have harg : -sprRelaxRate k_on k_off C * (Real.log 2 / sprRelaxRate k_on k_off C) =
          -Real.log 2 := by
        field_simp [hkobs_ne]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
  · intro k_off R0 t hkoff _hR0
    have hkoff_ne : k_off ≠ 0 := ne_of_gt hkoff
    refine ⟨?_, ?_, ?_⟩
    · refine (hasDerivAt_sprDissocSol k_off R0 t).congr_deriv ?_
      unfold sprLangmuirRHS; ring
    · unfold sprDissocSol; simp
    · unfold sprDissocSol
      have harg : -k_off * (Real.log 2 / k_off) = -Real.log 2 := by
        field_simp [hkoff_ne]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
  · intro k_on k_off R_max C RT hkon hkoff _hrmax _hC hRT
    have hkon_ne : k_on ≠ 0 := ne_of_gt hkon
    have hkoff_ne : k_off ≠ 0 := ne_of_gt hkoff
    have hRT_ne : RT ≠ 0 := ne_of_gt hRT
    have hden1 : k_on * C + k_off ≠ 0 := by positivity
    have hden2 : k_off / k_on + C ≠ 0 := by positivity
    have hden3 : 1 + k_on / k_off * C ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold sprEqResponse sprKd
      field_simp [hkon_ne, hden1, hden2]
      ring
    · unfold sprEqResponse sprKa
      field_simp [hkoff_ne, hden1, hden3]
      ring
    · unfold sprKa sprKd
      field_simp [hkon_ne, hkoff_ne]
    · unfold bindingFreeEnergyFromKa bindingFreeEnergyFromKd sprKa sprKd
      rw [Real.log_div hkon_ne hkoff_ne, Real.log_div hkoff_ne hkon_ne]
      ring
    · unfold kdFromFreeEnergy bindingFreeEnergyFromKd sprKd
      have hkd_pos : 0 < k_off / k_on := div_pos hkoff hkon
      have harg : RT * Real.log (k_off / k_on) / RT = Real.log (k_off / k_on) := by
        field_simp [hRT_ne]
      rw [harg, Real.exp_log hkd_pos]
  · intro K1 K2 C RT hK1 hK2 _hC hRT
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold twoSiteFractionalOcc singleSiteFractionalOcc
      ring
    · unfold twoSiteFractionalOcc
      have hs1 : 0 < Real.sqrt K1 := Real.sqrt_pos.mpr hK1
      have hs2 : 0 < Real.sqrt K2 := Real.sqrt_pos.mpr hK2
      have hprod : Real.sqrt (K1 * K2) = Real.sqrt K1 * Real.sqrt K2 :=
        Real.sqrt_mul (le_of_lt hK1) K2
      rw [hprod]
      have hterm1 : K1 * (1 / (Real.sqrt K1 * Real.sqrt K2)) = Real.sqrt K1 / Real.sqrt K2 := by
        calc K1 * (1 / (Real.sqrt K1 * Real.sqrt K2))
            = (Real.sqrt K1 * Real.sqrt K1) * (1 / (Real.sqrt K1 * Real.sqrt K2)) := by
              rw [Real.mul_self_sqrt (le_of_lt hK1)]
          _ = Real.sqrt K1 / Real.sqrt K2 := by
              field_simp [ne_of_gt hs1, ne_of_gt hs2]
      have hterm2 : K2 * (1 / (Real.sqrt K1 * Real.sqrt K2)) = Real.sqrt K2 / Real.sqrt K1 := by
        calc K2 * (1 / (Real.sqrt K1 * Real.sqrt K2))
            = (Real.sqrt K2 * Real.sqrt K2) * (1 / (Real.sqrt K1 * Real.sqrt K2)) := by
              rw [Real.mul_self_sqrt (le_of_lt hK2)]
          _ = Real.sqrt K2 / Real.sqrt K1 := by
              field_simp [ne_of_gt hs1, ne_of_gt hs2]
      rw [hterm1, hterm2]
      have hd1 : Real.sqrt K1 + Real.sqrt K2 ≠ 0 := ne_of_gt (add_pos hs1 hs2)
      field_simp [ne_of_gt hs1, ne_of_gt hs2, hd1]
      ring
    · unfold bindingFreeEnergyFromKa
      have hlt : Real.log K1 < Real.log (K1 + K2) :=
        Real.log_lt_log hK1 (by linarith)
      nlinarith
    · unfold bindingFreeEnergyFromKa
      have hlt : Real.log K2 < Real.log (K1 + K2) :=
        Real.log_lt_log hK2 (by linarith)
      nlinarith
  · intro R T1 T2 Ka
    unfold bindingFreeEnergyFromKa
    ring
  · have ⟨hlog_lo, hlog_hi⟩ := log_3270000_bounds
    have hRT_spr : molarGasConstKcal * tempSPR = (1987204 : ℝ) / 1000000000 * (29815 / 100) := by
      unfold molarGasConstKcal tempSPR; rfl
    have hRT_md : molarGasConstKcal * tempMD = (1987204 : ℝ) / 1000000000 * 300 := by
      unfold molarGasConstKcal tempMD; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold sprKa witnessDeng2017; norm_num
    · unfold sprKa witnessDeng2017; norm_num
    · unfold witnessDeng2017; norm_num
    · unfold bindingFreeEnergyFromKa witnessDeng2017
      rw [hRT_spr]
      nlinarith
    · unfold bindingFreeEnergyFromKa witnessDeng2017
      rw [hRT_spr]
      nlinarith
    · unfold bindingFreeEnergyFromKa witnessDeng2017
      rw [hRT_md]
      nlinarith
    · unfold bindingFreeEnergyFromKa witnessDeng2017
      rw [hRT_md]
      nlinarith
    · unfold bindingFreeEnergyFromKa witnessDeng2017
      rw [hRT_spr]
      nlinarith

/-! ### Theorem Suite 2: PMF Absolute Binding Free Energy Cycle, Invariances & Verbatim Erratum 2 -/

/-- **Suite 2 (`Eq. 1 / FD2`, `P11`-`P12`, `P22`, `Table 3`, `P36`)**:
    Proves exact additive PMF gauge invariance `w(r) |-> w(r) + c`, exact cancellation of the
    arbitrary bulk harmonic restraint constant `k_r` via `(2 pi k_B T / k_r)^{1/2}`, exact
    bulk reference distance `r*`-invariance under spherical Jacobian `-2 k_B T ln r*`, exact
    harmonic bound-well reduction `-(k_B T / 2) ln(k_r / k_eff)`, the statistical-mechanics
    Boltzmann restraint sign theorem (`boltzmannRestraintFreeEnergy >= 0`, strictly `> 0` for
    any nontrivial nonnegative restraint) proving **Verbatim Erratum 2** (Methods `P12`
    mislabels `-Delta G_restr^bound < 0` as restraining rather than releasing bound restraints),
    exact Table 3 PMF summations, and the 300 K conversion of `-8.8 kcal/mol` to `0.39 uM`
    (`P36`). -/
theorem solution_pmf_absolute_binding_and_erratum2 :
    (∀ dG_bound w_rstar kBT kr I_bound dG_bulk c : ℝ,
      0 < kBT → 0 < kr → 0 < I_bound →
      pmfBindingFreeEnergy dG_bound (w_rstar + c) kBT kr (Real.exp (-c / kBT) * I_bound) dG_bulk =
        pmfBindingFreeEnergy dG_bound w_rstar kBT kr I_bound dG_bulk) ∧
    (∀ dG_bound w_rstar kBT kr1 kr2 I_bound rstar C_ang_rot V0 : ℝ,
      0 < kBT → 0 < kr1 → 0 < kr2 → 0 < I_bound → 0 < rstar → 0 < C_ang_rot → 0 < V0 →
      pmfBindingFreeEnergy dG_bound w_rstar kBT kr1 I_bound
          (bulkRestraintFreeEnergy kBT kr1 rstar C_ang_rot V0) =
        pmfBindingFreeEnergy dG_bound w_rstar kBT kr2 I_bound
          (bulkRestraintFreeEnergy kBT kr2 rstar C_ang_rot V0)) ∧
    (∀ dG_bound w0 kBT kr I_bound r1 r2 C_ang_rot V0 : ℝ,
      0 < kBT → 0 < kr → 0 < I_bound → 0 < r1 → 0 < r2 → 0 < C_ang_rot → 0 < V0 →
      pmfBindingFreeEnergy dG_bound (w0 - 2 * kBT * Real.log r1) kBT kr I_bound
          (bulkRestraintFreeEnergy kBT kr r1 C_ang_rot V0) =
        pmfBindingFreeEnergy dG_bound (w0 - 2 * kBT * Real.log r2) kBT kr I_bound
          (bulkRestraintFreeEnergy kBT kr r2 C_ang_rot V0)) ∧
    (∀ kBT kr k_eff : ℝ, 0 < kBT → 0 < kr → 0 < k_eff →
      pmfIntegralTerm kBT kr (gaussianWidth kBT k_eff) =
        -(kBT / 2) * Real.log (kr / k_eff) ∧
      pmfIntegralTerm kBT kr (gaussianWidth kBT kr) = 0 ∧
      (k_eff < kr → pmfIntegralTerm kBT kr (gaussianWidth kBT k_eff) < 0)) ∧
    (∀ {n : ℕ} (kBT : ℝ) (p U : Fin n → ℝ),
      0 < kBT → (∀ i, 0 ≤ p i) → 0 < (∑ i : Fin n, p i) → (∀ i, 0 ≤ U i) →
      0 ≤ boltzmannRestraintFreeEnergy kBT p U ∧
      ((∃ i0 : Fin n, 0 < p i0 ∧ 0 < U i0) →
        0 < boltzmannRestraintFreeEnergy kBT p U ∧
        -boltzmannRestraintFreeEnergy kBT p U < 0)) ∧
    (witnessDeng2017.pmfNegW5 + witnessDeng2017.pmfInt5 +
        witnessDeng2017.pmfBulk5 + witnessDeng2017.pmfBound5 = witnessDeng2017.pmfTot5 ∧
      witnessDeng2017.pmfNegW3 + witnessDeng2017.pmfInt3 +
        witnessDeng2017.pmfBulk3 + witnessDeng2017.pmfBound3 = witnessDeng2017.pmfTot3 ∧
      siteSelectivity witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 = -(11 : ℝ) / 10 ∧
      witnessDeng2017.pmfBound5 < 0 ∧ witnessDeng2017.pmfBound3 < 0 ∧
      0 < witnessDeng2017.pmfBulk5 ∧ 0 < witnessDeng2017.pmfBulk3 ∧
      (385 : ℝ) / 1000 <
        kdFromFreeEnergy (molarGasConstKcal * tempMD) witnessDeng2017.pmfTot5 * 1000000 ∧
      kdFromFreeEnergy (molarGasConstKcal * tempMD) witnessDeng2017.pmfTot5 * 1000000 <
        (395 : ℝ) / 1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dG_bound w_rstar kBT kr I_bound dG_bulk c hkBT hkr hI
    unfold pmfBindingFreeEnergy pmfIntegralTerm gaussianWidth
    have hgw_pos : 0 < Real.sqrt (2 * Real.pi * kBT / kr) :=
      Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
    have hmul_div :
        Real.exp (-c / kBT) * I_bound / Real.sqrt (2 * Real.pi * kBT / kr) =
          Real.exp (-c / kBT) * (I_bound / Real.sqrt (2 * Real.pi * kBT / kr)) := by ring
    rw [hmul_div, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (div_pos hI hgw_pos)),
      Real.log_exp]
    have hkBT_ne : kBT ≠ 0 := ne_of_gt hkBT
    field_simp [hkBT_ne]
    ring
  · intro dG_bound w_rstar kBT kr1 kr2 I_bound rstar C_ang_rot V0 hkBT hkr1 hkr2 hI hr hC hV
    have hsimplify : ∀ kr : ℝ, 0 < kr →
        pmfBindingFreeEnergy dG_bound w_rstar kBT kr I_bound
          (bulkRestraintFreeEnergy kBT kr rstar C_ang_rot V0) =
        -dG_bound - w_rstar - kBT * Real.log (I_bound * rstar ^ 2 * C_ang_rot / V0) := by
      intro kr hkr
      unfold pmfBindingFreeEnergy pmfIntegralTerm bulkRestraintFreeEnergy gaussianWidth
      have hgw_pos : 0 < Real.sqrt (2 * Real.pi * kBT / kr) :=
        Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
      have h1 : 0 < I_bound / Real.sqrt (2 * Real.pi * kBT / kr) := div_pos hI hgw_pos
      have h2 : 0 < Real.sqrt (2 * Real.pi * kBT / kr) * rstar ^ 2 * C_ang_rot / V0 := by
        positivity
      have hadd :
          -kBT * Real.log (I_bound / Real.sqrt (2 * Real.pi * kBT / kr)) +
            -kBT * Real.log (Real.sqrt (2 * Real.pi * kBT / kr) * rstar ^ 2 * C_ang_rot / V0) =
          -kBT * Real.log ((I_bound / Real.sqrt (2 * Real.pi * kBT / kr)) *
            (Real.sqrt (2 * Real.pi * kBT / kr) * rstar ^ 2 * C_ang_rot / V0)) := by
        rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]; ring
      have hcancel :
          (I_bound / Real.sqrt (2 * Real.pi * kBT / kr)) *
            (Real.sqrt (2 * Real.pi * kBT / kr) * rstar ^ 2 * C_ang_rot / V0) =
          I_bound * rstar ^ 2 * C_ang_rot / V0 := by
        field_simp [ne_of_gt hgw_pos]
      linarith [hadd, congrArg (fun x => -kBT * Real.log x) hcancel]
    rw [hsimplify kr1 hkr1, hsimplify kr2 hkr2]
  · intro dG_bound w0 kBT kr I_bound r1 r2 C_ang_rot V0 hkBT hkr hI hr1 hr2 hC hV
    have hsimplify : ∀ rstar : ℝ, 0 < rstar →
        pmfBindingFreeEnergy dG_bound (w0 - 2 * kBT * Real.log rstar) kBT kr I_bound
          (bulkRestraintFreeEnergy kBT kr rstar C_ang_rot V0) =
        -dG_bound - w0 + pmfIntegralTerm kBT kr I_bound -
          kBT * Real.log (gaussianWidth kBT kr * C_ang_rot / V0) := by
      intro rstar hr
      unfold pmfBindingFreeEnergy bulkRestraintFreeEnergy
      have hgw_pos : 0 < gaussianWidth kBT kr := by
        unfold gaussianWidth; exact Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
      have hrew : gaussianWidth kBT kr * rstar ^ 2 * C_ang_rot / V0 =
          rstar ^ 2 * (gaussianWidth kBT kr * C_ang_rot / V0) := by ring
      rw [hrew, Real.log_mul (ne_of_gt (pow_pos hr 2)) (ne_of_gt (by positivity)),
        Real.log_pow]
      push_cast
      ring
    rw [hsimplify r1 hr1, hsimplify r2 hr2]
  · intro kBT kr k_eff hkBT hkr hkeff
    have hred : ∀ k' : ℝ, 0 < k' →
        pmfIntegralTerm kBT kr (gaussianWidth kBT k') = -(kBT / 2) * Real.log (kr / k') := by
      intro k' hk'
      unfold pmfIntegralTerm gaussianWidth
      have hpi : 0 < Real.pi := Real.pi_pos
      have hdiv : Real.sqrt (2 * Real.pi * kBT / k') / Real.sqrt (2 * Real.pi * kBT / kr) =
          Real.sqrt (kr / k') := by
        rw [← Real.sqrt_div (by positivity)]
        congr 1
        field_simp [ne_of_gt hpi, ne_of_gt hkBT, ne_of_gt hkr, ne_of_gt hk']
      rw [hdiv, Real.log_sqrt (by positivity)]
      ring
    refine ⟨hred k_eff hkeff, ?_, ?_⟩
    · rw [hred kr hkr, div_self (ne_of_gt hkr), Real.log_one, mul_zero]
    · intro hlt
      rw [hred k_eff hkeff]
      have hgt1 : 1 < kr / k_eff := (one_lt_div hkeff).mpr hlt
      have hlog_pos : 0 < Real.log (kr / k_eff) := Real.log_pos hgt1
      nlinarith
  · intro n kBT p U hkBT hp hpsum hU
    have hnum_pos : 0 < ∑ i : Fin n, p i * Real.exp (-U i / kBT) := by
      have hne : ∃ i0 : Fin n, 0 < p i0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin n, p i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      rcases hne with ⟨i0, hi0⟩
      have hterm : 0 < p i0 * Real.exp (-U i0 / kBT) := mul_pos hi0 (Real.exp_pos _)
      have hle : p i0 * Real.exp (-U i0 / kBT) ≤ ∑ i : Fin n, p i * Real.exp (-U i / kBT) :=
        Finset.single_le_sum (f := fun i => p i * Real.exp (-U i / kBT))
          (fun i _ => mul_nonneg (hp i) (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ i0)
      linarith
    have hnum_le : ∑ i : Fin n, p i * Real.exp (-U i / kBT) ≤ ∑ i : Fin n, p i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hexp_le : Real.exp (-U i / kBT) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ U i / kBT := div_nonneg (hU i) (le_of_lt hkBT)
        linarith [show -U i / kBT = -(U i / kBT) by ring]
      nlinarith [hp i]
    constructor
    · unfold boltzmannRestraintFreeEnergy
      have hrat_le : (∑ i : Fin n, p i * Real.exp (-U i / kBT)) / (∑ i : Fin n, p i) ≤ 1 :=
        (div_le_one hpsum).mpr hnum_le
      have hlog_le : Real.log ((∑ i : Fin n, p i * Real.exp (-U i / kBT)) / (∑ i : Fin n, p i)) ≤ 0 :=
        Real.log_nonpos (le_of_lt (div_pos hnum_pos hpsum)) hrat_le
      nlinarith
    · rintro ⟨i0, hp0, hU0⟩
      have hnum_lt : ∑ i : Fin n, p i * Real.exp (-U i / kBT) < ∑ i : Fin n, p i := by
        refine Finset.sum_lt_sum ?_ ⟨i0, Finset.mem_univ i0, ?_⟩
        · intro i _
          have hexp_le : Real.exp (-U i / kBT) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have h1 : 0 ≤ U i / kBT := div_nonneg (hU i) (le_of_lt hkBT)
            linarith [show -U i / kBT = -(U i / kBT) by ring]
          nlinarith [hp i]
        · have hexp_lt : Real.exp (-U i0 / kBT) < 1 := by
            rw [Real.exp_lt_one_iff]
            have h1 : 0 < U i0 / kBT := div_pos hU0 hkBT
            linarith [show -U i0 / kBT = -(U i0 / kBT) by ring]
          nlinarith
      have hrat_lt : (∑ i : Fin n, p i * Real.exp (-U i / kBT)) / (∑ i : Fin n, p i) < 1 :=
        (div_lt_one hpsum).mpr hnum_lt
      have hlog_neg : Real.log ((∑ i : Fin n, p i * Real.exp (-U i / kBT)) / (∑ i : Fin n, p i)) < 0 :=
        Real.log_neg (div_pos hnum_pos hpsum) hrat_lt
      have hpos : 0 < boltzmannRestraintFreeEnergy kBT p U := by
        unfold boltzmannRestraintFreeEnergy; nlinarith
      exact ⟨hpos, by linarith⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold witnessDeng2017; norm_num
    · unfold witnessDeng2017; norm_num
    · unfold siteSelectivity witnessDeng2017; norm_num
    · unfold witnessDeng2017; norm_num
    · unfold witnessDeng2017; norm_num
    · unfold witnessDeng2017; norm_num
    · unfold witnessDeng2017; norm_num
    · -- Lower bound on PMF 5' Kd at 300 K: 0.385 < exp(-8.8 / RT_300) * 10^6
      unfold kdFromFreeEnergy molarGasConstKcal tempMD witnessDeng2017
      set y : ℝ := 15 + (-(88 : ℝ) / 10) / ((1987204 : ℝ) / 1000000000 * 300) with hy_def
      have hy_lo : (2388 : ℝ) / 10000 < y := by rw [hy_def]; norm_num
      have hrew : (-(88 : ℝ) / 10) / ((1987204 : ℝ) / 1000000000 * 300) = y - 15 := by
        rw [hy_def]; ring
      rw [hrew, Real.exp_sub]
      have hexp_y_lo : ((1 : ℝ) + (2388 : ℝ) / 80000) ^ 8 < Real.exp y := by
        have h1 : ((1 : ℝ) + (2388 : ℝ) / 80000) ^ 8 ≤ Real.exp ((2388 : ℝ) / 10000) := by
          have h := exp_lower_pow ((2388 : ℝ) / 10000) 8 (by norm_num) (by norm_num)
          convert h using 2; norm_num
        have h2 : Real.exp ((2388 : ℝ) / 10000) < Real.exp y := Real.exp_lt_exp.mpr hy_lo
        linarith
      have h15_hi := exp_fifteen_bounds.2
      have hdiv_lo : ((1 : ℝ) + (2388 : ℝ) / 80000) ^ 8 / ((27183 : ℝ) / 10000) ^ 15 <
          Real.exp y / Real.exp 15 := by
        calc ((1 : ℝ) + (2388 : ℝ) / 80000) ^ 8 / ((27183 : ℝ) / 10000) ^ 15
            < Real.exp y / ((27183 : ℝ) / 10000) ^ 15 :=
              div_lt_div_of_pos_right hexp_y_lo (by norm_num)
          _ < Real.exp y / Real.exp 15 :=
              div_lt_div_of_pos_left (Real.exp_pos y) (Real.exp_pos 15) h15_hi
      have hnum : (385 : ℝ) / 1000 <
          ((1 : ℝ) + (2388 : ℝ) / 80000) ^ 8 / ((27183 : ℝ) / 10000) ^ 15 * 1000000 := by
        norm_num
      linarith [mul_lt_mul_of_pos_right hdiv_lo (by norm_num : (0 : ℝ) < 1000000)]
    · -- Upper bound on PMF 5' Kd at 300 K: exp(-8.8 / RT_300) * 10^6 < 0.395
      unfold kdFromFreeEnergy molarGasConstKcal tempMD witnessDeng2017
      set y : ℝ := 15 + (-(88 : ℝ) / 10) / ((1987204 : ℝ) / 1000000000 * 300) with hy_def
      have hy_hi : y < (2390 : ℝ) / 10000 := by rw [hy_def]; norm_num
      have hrew : (-(88 : ℝ) / 10) / ((1987204 : ℝ) / 1000000000 * 300) = y - 15 := by
        rw [hy_def]; ring
      rw [hrew, Real.exp_sub]
      have hexp_y_hi : Real.exp y < (((1 : ℝ) - (2390 : ℝ) / 80000) ^ 8)⁻¹ := by
        have h1 : Real.exp y < Real.exp ((2390 : ℝ) / 10000) := Real.exp_lt_exp.mpr hy_hi
        have h2 : Real.exp ((2390 : ℝ) / 10000) ≤ (((1 : ℝ) - (2390 : ℝ) / 80000) ^ 8)⁻¹ := by
          have h := exp_upper_inv_pow ((2390 : ℝ) / 10000) 8 (by norm_num) (by norm_num)
          convert h using 3; norm_num
        linarith
      have h15_lo := exp_fifteen_bounds.1
      have hdiv_hi : Real.exp y / Real.exp 15 <
          (((1 : ℝ) - (2390 : ℝ) / 80000) ^ 8)⁻¹ / ((27182 : ℝ) / 10000) ^ 15 := by
        calc Real.exp y / Real.exp 15
            < (((1 : ℝ) - (2390 : ℝ) / 80000) ^ 8)⁻¹ / Real.exp 15 :=
              div_lt_div_of_pos_right hexp_y_hi (Real.exp_pos 15)
          _ < (((1 : ℝ) - (2390 : ℝ) / 80000) ^ 8)⁻¹ / ((27182 : ℝ) / 10000) ^ 15 :=
              div_lt_div_of_pos_left (by norm_num) (by norm_num) h15_lo
      have hnum : (((1 : ℝ) - (2390 : ℝ) / 80000) ^ 8)⁻¹ / ((27182 : ℝ) / 10000) ^ 15 * 1000000 <
          (395 : ℝ) / 1000 := by
        norm_num
      linarith [mul_lt_mul_of_pos_right hdiv_hi (by norm_num : (0 : ℝ) < 1000000)]

/-! ### Theorem Suite 3: Alchemical Double-Decoupling Cycle, Invariance & Verbatim Erratum 4 -/

/-- **Suite 3 (`Eq. 2 / FD3`, `P13`, `P26`-`P30`, `P33`, `Tables 4-5`)**:
    Proves exact thermodynamic cycle invariance under arbitrary decoupled gas-phase intramolecular
    energy shifts `Delta G_intra` (establishing that Table 4 and Table 5 represent identical
    thermodynamic cycles so their divergence reflects finite-time kinetic trapping), exact
    cancellation of shared gas-phase restraints (`Delta G_restr^gas = 3.2 kcal/mol`) in
    `Delta Delta G^circ(5' - 3')`, exact Table 4 and Table 5 component sums, and **Verbatim
    Erratum 4** (proving Table 5's electrostatic term `Delta G_Coulomb` favors the **5'-end**
    by `-0.6 kcal/mol`, and remains 5'-favoring by `-0.07 kcal/mol` even after adding
    `Delta G_elec_corr^finite_size`, directly contradicting Discussion `P33`'s claim that both
    Table 4 and Table 5 show electrostatics favoring the 3'-end). -/
theorem solution_ddm_cycle_invariance_and_erratum4 :
    (∀ dG_coup dC_b dC_c dL_b dL_c dF_b dF_c dG_gas dG_intra : ℝ,
      ddmBindingFreeEnergy dG_coup (ddmLegDiff (dC_b + dG_intra) (dC_c + dG_intra))
          (ddmLegDiff dL_b dL_c) (ddmLegDiff dF_b dF_c) dG_gas =
        ddmBindingFreeEnergy dG_coup (ddmLegDiff dC_b dC_c)
          (ddmLegDiff dL_b dL_c) (ddmLegDiff dF_b dF_c) dG_gas) ∧
    (∀ dCoup5 dCoup3 dCoul5 dCoul3 dLj5 dLj3 dCorr5 dCorr3 dGas : ℝ,
      siteSelectivity
          (ddmBindingFreeEnergy dCoup5 dCoul5 dLj5 dCorr5 dGas)
          (ddmBindingFreeEnergy dCoup3 dCoul3 dLj3 dCorr3 dGas) =
        -(dCoup5 - dCoup3) + (dCoul5 - dCoul3) + (dLj5 - dLj3) + (dCorr5 - dCorr3)) ∧
    (ddmBindingFreeEnergy (-witnessDeng2017.t4Coup5) witnessDeng2017.t4Coul5
        witnessDeng2017.t4Lj5 witnessDeng2017.t4Corr5 witnessDeng2017.t4Gas5 =
          -(1116 : ℝ) / 100 ∧
      ddmBindingFreeEnergy (-witnessDeng2017.t4Coup3) witnessDeng2017.t4Coul3
        witnessDeng2017.t4Lj3 witnessDeng2017.t4Corr3 witnessDeng2017.t4Gas3 =
          -(963 : ℝ) / 100 ∧
      ddmBindingFreeEnergy (-witnessDeng2017.t5Coup5) witnessDeng2017.t5Coul5
        witnessDeng2017.t5Lj5 witnessDeng2017.t5Corr5 witnessDeng2017.t5Gas5 =
          -(1235 : ℝ) / 100 ∧
      ddmBindingFreeEnergy (-witnessDeng2017.t5Coup3) witnessDeng2017.t5Coul3
        witnessDeng2017.t5Lj3 witnessDeng2017.t5Corr3 witnessDeng2017.t5Gas3 =
          -(751 : ℝ) / 100) ∧
    (siteSelectivity witnessDeng2017.t4Coul5 witnessDeng2017.t4Coul3 = (17 : ℝ) / 10 ∧
      siteSelectivity witnessDeng2017.t4Lj5 witnessDeng2017.t4Lj3 = -(33 : ℝ) / 10 ∧
      siteSelectivity witnessDeng2017.t4Tot5 witnessDeng2017.t4Tot3 = -(16 : ℝ) / 10 ∧
      siteSelectivity (-(1116 : ℝ) / 100) (-(963 : ℝ) / 100) = -(153 : ℝ) / 100 ∧
      witnessDeng2017.t4Coul3 < witnessDeng2017.t4Coul5 ∧
      witnessDeng2017.t4Coul3 + witnessDeng2017.t4Corr3 <
        witnessDeng2017.t4Coul5 + witnessDeng2017.t4Corr5) ∧
    (siteSelectivity witnessDeng2017.t5Coul5 witnessDeng2017.t5Coul3 = -(6 : ℝ) / 10 ∧
      siteSelectivity (witnessDeng2017.t5Coul5 + witnessDeng2017.t5Corr5)
        (witnessDeng2017.t5Coul3 + witnessDeng2017.t5Corr3) = -(7 : ℝ) / 100 ∧
      witnessDeng2017.t5Coul5 < witnessDeng2017.t5Coul3 ∧
      witnessDeng2017.t5Coul5 + witnessDeng2017.t5Corr5 <
        witnessDeng2017.t5Coul3 + witnessDeng2017.t5Corr3 ∧
      siteSelectivity witnessDeng2017.t5Lj5 witnessDeng2017.t5Lj3 = -(48 : ℝ) / 10 ∧
      siteSelectivity (-(1235 : ℝ) / 100) (-(751 : ℝ) / 100) = -(484 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro dG_coup dC_b dC_c dL_b dL_c dF_b dF_c dG_gas dG_intra
    unfold ddmBindingFreeEnergy ddmLegDiff
    ring
  · intro dCoup5 dCoup3 dCoul5 dCoul3 dLj5 dLj3 dCorr5 dCorr3 dGas
    unfold siteSelectivity ddmBindingFreeEnergy
    ring
  · unfold ddmBindingFreeEnergy witnessDeng2017
    norm_num
  · unfold siteSelectivity witnessDeng2017
    norm_num
  · unfold siteSelectivity witnessDeng2017
    norm_num

/-! ### Theorem Suite 4: Statistical Uncertainty Propagation & Verbatim Erratum 3 -/

/-- **Suite 4 (`Tables 1, 3, 4, 5`)**:
    Proves the exact finite-sample Cauchy-Schwarz bound `|Cov(x,y)| <= sigma(x) sigma(y)`,
    Minkowski triangle and reverse-triangle inequalities
    `sigma(X_k) - sum_{i != k} sigma(X_i) <= sigma(sum_i X_i) <= sum_i sigma(X_i)`, exact
    uncorrelated quadrature `sigma(sum_i X_i) = sqrt(sum_i sigma(X_i)^2)`, **Verbatim Erratum 3**
    (proving Table 3's 3'-site uncertainty `± 0.7 kcal/mol` violates both the universal
    correlation-free Minkowski lower bound `0.8 - 0.05 = 0.75 > 0.70` and independent quadrature
    even under worst-case rounding `sqrt(0.75^2 + 0.045^2) > 0.75`, alongside independent
    quadrature violations in Tables 4 and 5), and SPR Table 1 error-propagation bounds. -/
theorem solution_uncertainty_propagation_and_erratum3 :
    (∀ {N : ℕ} (x y : Fin N → ℝ),
      |replicaCov x y| ≤ replicaStd x * replicaStd y ∧
      replicaStd (fun r => x r + y r) ≤ replicaStd x + replicaStd y) ∧
    (∀ {K N : ℕ} (X : Fin K → Fin N → ℝ) (k : Fin K),
      replicaStd (X k) - ∑ i ∈ Finset.univ.erase k, replicaStd (X i) ≤
        replicaStd (fun r => ∑ i : Fin K, X i r) ∧
      replicaStd (fun r => ∑ i : Fin K, X i r) ≤ ∑ i : Fin K, replicaStd (X i)) ∧
    (∀ {K N : ℕ} (X : Fin K → Fin N → ℝ),
      (∀ i j : Fin K, i ≠ j → replicaCov (X i) (X j) = 0) →
      replicaStd (fun r => ∑ i : Fin K, X i r) = quadStd (fun i => replicaStd (X i))) ∧
    (witnessDeng2017.pmfTot3Err <
        witnessDeng2017.pmfNegW3Err - witnessDeng2017.pmfBound3Err ∧
      witnessDeng2017.pmfNegW3Err - witnessDeng2017.pmfBound3Err = (3 : ℝ) / 4 ∧
      witnessDeng2017.pmfTot3Err ^ 2 <
        witnessDeng2017.pmfNegW3Err ^ 2 + witnessDeng2017.pmfBound3Err ^ 2 ∧
      ((75 : ℝ) / 100) ^ 2 < ((75 : ℝ) / 100) ^ 2 + ((45 : ℝ) / 1000) ^ 2) ∧
    (witnessDeng2017.t4Tot5Err ^ 2 <
        witnessDeng2017.t4Coul5Err ^ 2 + witnessDeng2017.t4Lj5Err ^ 2 +
          witnessDeng2017.t4Corr5Err ^ 2 + witnessDeng2017.t4Coup5Err ^ 2 ∧
      (337 : ℝ) / 100 * witnessDeng2017.t4Tot3Err <
        Real.sqrt (witnessDeng2017.t4Coul3Err ^ 2 + witnessDeng2017.t4Lj3Err ^ 2 +
          witnessDeng2017.t4Corr3Err ^ 2 + witnessDeng2017.t4Coup3Err ^ 2) ∧
      (287 : ℝ) / 100 * witnessDeng2017.t5Tot3Err <
        Real.sqrt (witnessDeng2017.t5Coul3Err ^ 2 + witnessDeng2017.t5Lj3Err ^ 2 +
          witnessDeng2017.t5Corr3Err ^ 2 + witnessDeng2017.t5Coup3Err ^ 2)) ∧
    ((21400 : ℝ) ^ 2 <
        (sprKa witnessDeng2017.kOn witnessDeng2017.kOff) ^ 2 *
          ((witnessDeng2017.dkOn / witnessDeng2017.kOn) ^ 2 +
            (witnessDeng2017.dkOff / witnessDeng2017.kOff) ^ 2) ∧
      (sprKa witnessDeng2017.kOn witnessDeng2017.kOff) ^ 2 *
          ((witnessDeng2017.dkOn / witnessDeng2017.kOn) ^ 2 +
            (witnessDeng2017.dkOff / witnessDeng2017.kOff) ^ 2) <
        (21600 : ℝ) ^ 2 ∧
      sprKa witnessDeng2017.kOn witnessDeng2017.kOff *
          (witnessDeng2017.dkOn / witnessDeng2017.kOn +
            witnessDeng2017.dkOff / witnessDeng2017.kOff) <
        witnessDeng2017.dkaPub) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N x y
    exact ⟨replicaCov_abs_le_std_mul x y, replicaStd_add_le x y⟩
  · intro K N X k
    exact ⟨replicaStd_reverse_triangle X k, replicaStd_sum_le Finset.univ X⟩
  · intro K N X huncorr
    unfold replicaStd quadStd
    rw [replicaVar_sum_uncorrelated X huncorr]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Real.sq_sqrt (replicaVar_nonneg (X i))).symm
  · unfold witnessDeng2017
    norm_num
  · refine ⟨?_, ?_, ?_⟩
    · unfold witnessDeng2017; norm_num
    · unfold witnessDeng2017
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    · unfold witnessDeng2017
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
  · unfold sprKa witnessDeng2017
    norm_num

/-! ### Theorem Suite 5: Hydration Site Analysis (HSA) Thermodynamics & Enclosure (`FD4`, `FD5`) -/

/-- **Suite 5 (`FD4`, `FD5`, `P14`-`P17`, `P31`)**:
    Proves exact pairwise system-energy partition conservation for `E_tot = (1/2)(E_sw + E_ww)`,
    exact `(1/2) E_sw` difference relative to full IST/GIST water-displacement enthalpy, exact
    TIP3P bulk water energy consistency (`-9.53 kcal/mol`) and unfavorable-water classification,
    exact `[0, 1]` bounds, boundary values, and strict antitone monotonicity of fractional
    enclosure `f_enc = 1 - N_nbr / N_{nbr-bulk}`, plus H-bond additivity and geometric cutoffs. -/
theorem solution_hydration_site_thermodynamics_and_enclosure :
    (∀ {M : ℕ} (U_ss : ℝ) (u_sw : Fin M → ℝ) (u_ww : Fin M → Fin M → ℝ),
      soluteHalfPartitionEnergy U_ss u_sw +
          ∑ i : Fin M, hsaEnergy (u_sw i) (waterPairSum u_ww i) =
        totalSolvatedEnergy U_ss u_sw u_ww) ∧
    (∀ E_sw E_ww : ℝ,
      istDisplacementEnergy E_sw E_ww - hsaEnergy E_sw E_ww = ((1 : ℝ) / 2) * E_sw ∧
      (E_sw < 0 → istDisplacementEnergy E_sw E_ww < hsaEnergy E_sw E_ww) ∧
      (E_sw = 0 → istDisplacementEnergy E_sw E_ww = hsaEnergy E_sw E_ww)) ∧
    (hsaEnergy 0 (-(1906 : ℝ) / 100) = tip3pBulkEnergy ∧
      ∀ E_sw E_ww : ℝ,
        (tip3pBulkEnergy < hsaEnergy E_sw E_ww ↔ -(1906 : ℝ) / 100 < E_sw + E_ww) ∧
        (hsaEnergy E_sw E_ww < tip3pBulkEnergy ↔ E_sw + E_ww < -(1906 : ℝ) / 100)) ∧
    (∀ N_nbr N_bulk : ℝ, 0 < N_bulk →
      enclosureFraction 0 N_bulk = 1 ∧
      enclosureFraction N_bulk N_bulk = 0 ∧
      enclosureFraction N_nbr N_bulk + N_nbr / N_bulk = 1 ∧
      (0 ≤ N_nbr → N_nbr ≤ N_bulk →
        0 ≤ enclosureFraction N_nbr N_bulk ∧ enclosureFraction N_nbr N_bulk ≤ 1)) ∧
    (∀ N1 N2 N_bulk : ℝ, 0 < N_bulk → N1 < N2 →
      enclosureFraction N2 N_bulk < enclosureFraction N1 N_bulk) ∧
    (∀ HB_sw HB_ww : ℝ, 0 ≤ HB_sw → 0 ≤ HB_ww →
      HB_sw ≤ totalHBond HB_sw HB_ww ∧ HB_ww ≤ totalHBond HB_sw HB_ww) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M U_ss u_sw u_ww
    unfold soluteHalfPartitionEnergy hsaEnergy waterPairSum totalSolvatedEnergy
    have hsplit :
        ∑ i : Fin M, ((1 : ℝ) / 2) * (u_sw i + ∑ j : Fin M, u_ww i j) =
          ((1 : ℝ) / 2) * (∑ i : Fin M, u_sw i) +
            ((1 : ℝ) / 2) * (∑ i : Fin M, ∑ j : Fin M, u_ww i j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [hsplit]
    ring
  · intro E_sw E_ww
    unfold istDisplacementEnergy hsaEnergy
    refine ⟨by ring, fun h => by linarith, fun h => by linarith⟩
  · refine ⟨?_, ?_⟩
    · unfold hsaEnergy tip3pBulkEnergy; norm_num
    · intro E_sw E_ww
      unfold hsaEnergy tip3pBulkEnergy
      constructor <;> constructor <;> intro h <;> linarith
  · intro N_nbr N_bulk hNb
    have hNb_ne : N_bulk ≠ 0 := ne_of_gt hNb
    unfold enclosureFraction
    refine ⟨by simp, by rw [div_self hNb_ne]; ring, by ring, ?_⟩
    intro h0 hle
    have hd0 : 0 ≤ N_nbr / N_bulk := div_nonneg h0 (le_of_lt hNb)
    have hd1 : N_nbr / N_bulk ≤ 1 := (div_le_one hNb).mpr hle
    exact ⟨by linarith, by linarith⟩
  · intro N1 N2 N_bulk hNb hlt
    unfold enclosureFraction
    have hdiv : N1 / N_bulk < N2 / N_bulk := div_lt_div_of_pos_right hlt hNb
    linarith
  · intro HB_sw HB_ww h1 h2
    unfold totalHBond
    exact ⟨by linarith, by linarith⟩

/-! ### Theorem Suite 6: Hydrophobic Surface-Area Enclosure Model & Verbatim Erratum 5 -/

/-- **Suite 6 (`P29`, `Table 4`)**:
    Proves linearity, negativity, and monotonicity of the hydrophobic surface-area binding model
    `Delta G = -gamma Delta A`, exact dimensional-exponent algebra establishing **Verbatim
    Erratum 5a** (printed `gamma` unit `kcal mol^-1 A^2` yields `[E L^4]` rather than pure energy
    `[E L^0]`, missing the `-2` exponent), **Verbatim Erratum 5b** (exact
    `-0.072 * 26 = -1.872 kcal/mol` rounds to `-1.9`, not the published `-1.8 kcal/mol`, which
    instead corresponds to `Delta A = 25 A^2`), and proves that direct intermolecular Lennard-Jones
    interactions still contribute `-1.428 kcal/mol` favoring the 5' pocket beyond cavity desolvation. -/
theorem solution_hydrophobic_surface_model_and_erratum5 :
    (∀ γ dA1 dA2 : ℝ,
      surfaceAreaDeltaG γ (dA1 + dA2) = surfaceAreaDeltaG γ dA1 + surfaceAreaDeltaG γ dA2 ∧
      (0 < γ → 0 < dA1 → surfaceAreaDeltaG γ dA1 < 0) ∧
      (0 < γ → dA1 < dA2 → surfaceAreaDeltaG γ dA2 < surfaceAreaDeltaG γ dA1)) ∧
    (dimMul dimSurfaceTensionTrue dimArea = dimEnergy ∧
      dimMul dimSurfaceTensionPrinted dimArea = ⟨1, 4⟩ ∧
      dimMul dimSurfaceTensionPrinted dimArea ≠ dimEnergy) ∧
    (surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA = -(234 : ℝ) / 125 ∧
      surfaceAreaDeltaG witnessDeng2017.gammaSA 25 = witnessDeng2017.dGSAPub ∧
      |surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA - (-(19 : ℝ) / 10)| <
        |surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA -
          witnessDeng2017.dGSAPub| ∧
      (5 : ℝ) / 100 <
        |surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA -
          witnessDeng2017.dGSAPub|) ∧
    (siteSelectivity witnessDeng2017.t4Lj5 witnessDeng2017.t4Lj3 -
        surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA = -(1428 : ℝ) / 1000 ∧
      siteSelectivity witnessDeng2017.t4Lj5 witnessDeng2017.t4Lj3 <
        surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA ∧
      siteSelectivity witnessDeng2017.t4Lj5 witnessDeng2017.t4Lj3 < witnessDeng2017.dGSAPub) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ dA1 dA2
    unfold surfaceAreaDeltaG
    refine ⟨by ring, fun hγ hA => by nlinarith, fun hγ hlt => by nlinarith⟩
  · refine ⟨?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  · unfold surfaceAreaDeltaG witnessDeng2017
    norm_num
  · unfold siteSelectivity surfaceAreaDeltaG witnessDeng2017
    norm_num

/-! ### Theorem Suite 7: Cross-Method Selectivity, Boltzmann Occupancy, Protonation & Witnesses -/

/-- **Suite 7 (`Tables 1-5`, `P8`-`P9`, `P23`, `P25`, `P33`, `P36`)**:
    Proves unanimous 5'-end binding selectivity across all three independent free energy methods
    (PMF, DDM-no-intra, DDM-with-intra), exact two-site Boltzmann occupancy partition properties
    with quantitative PMF ratio `p_{5'}/p_{3'} in (6, 6.5)` (`> 85.7%` 5' occupancy at 300 K),
    Henderson-Hasselbalch proof that quindoline N1 (`pKa = 10.2` at `pH = 7.4`) is `> 99.8%`
    protonated (justifying the +1 charged MD topology), exact error envelopes against SPR
    (`-8.94 kcal/mol`), and all published biophysical parameter witnesses. -/
theorem solution_cross_method_selectivity_and_published_witnesses :
    (siteSelectivity witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 < 0 ∧
      siteSelectivity witnessDeng2017.t4Tot5 witnessDeng2017.t4Tot3 < 0 ∧
      siteSelectivity witnessDeng2017.t5Tot5 witnessDeng2017.t5Tot3 < 0) ∧
    (∀ RT dG5 dG3 : ℝ, 0 < RT →
      siteFivePrimeFraction RT dG5 dG3 =
        siteBoltzmannRatio RT dG5 dG3 / (1 + siteBoltzmannRatio RT dG5 dG3) ∧
      0 < siteFivePrimeFraction RT dG5 dG3 ∧
      siteFivePrimeFraction RT dG5 dG3 < 1 ∧
      (dG5 < dG3 → (1 : ℝ) / 2 < siteFivePrimeFraction RT dG5 dG3)) ∧
    ((6 : ℝ) < siteBoltzmannRatio (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 ∧
      siteBoltzmannRatio (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 < (65 : ℝ) / 10 ∧
      (6 : ℝ) / 7 < siteFivePrimeFraction (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3) ∧
    ((600 : ℝ) < (10 : ℝ) ^ (witnessDeng2017.quindolinePKa - witnessDeng2017.sprPH) ∧
      (998 : ℝ) / 1000 <
        protonatedFraction witnessDeng2017.quindolinePKa witnessDeng2017.sprPH ∧
      protonatedFraction witnessDeng2017.quindolinePKa witnessDeng2017.sprPH < 1) ∧
    (|witnessDeng2017.pmfTot5 - witnessDeng2017.dGExpPub| = (14 : ℝ) / 100 ∧
      |witnessDeng2017.pmfTot3 - witnessDeng2017.dGExpPub| = (124 : ℝ) / 100 ∧
      |witnessDeng2017.t4Tot5 - witnessDeng2017.dGExpPub| = (226 : ℝ) / 100 ∧
      |witnessDeng2017.t4Tot3 - witnessDeng2017.dGExpPub| = (66 : ℝ) / 100 ∧
      |witnessDeng2017.t5Tot5 - witnessDeng2017.dGExpPub| = (346 : ℝ) / 100 ∧
      |witnessDeng2017.t5Tot3 - witnessDeng2017.dGExpPub| = (144 : ℝ) / 100) ∧
    (witnessDeng2017.pmfPlateau3A < witnessDeng2017.pmfPlateau5A ∧
      witnessDeng2017.hbondREndA - witnessDeng2017.hbondRStartA = (16 : ℝ) / 10 ∧
      witnessDeng2017.ic50MicroM < witnessDeng2017.pmfKd5PubMicroM ∧
      witnessDeng2017.totalRU = 2193) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold siteSelectivity witnessDeng2017
    norm_num
  · intro RT dG5 dG3 hRT
    have hexp_pos : 0 < Real.exp ((dG5 - dG3) / RT) := Real.exp_pos _
    have hrat_eq : siteBoltzmannRatio RT dG5 dG3 = (Real.exp ((dG5 - dG3) / RT))⁻¹ := by
      unfold siteBoltzmannRatio
      rw [← Real.exp_neg]
      congr 1; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold siteFivePrimeFraction
      rw [hrat_eq]
      have hne1 : Real.exp ((dG5 - dG3) / RT) ≠ 0 := ne_of_gt hexp_pos
      have hne2 : 1 + Real.exp ((dG5 - dG3) / RT) ≠ 0 := by positivity
      have hne3 : 1 + (Real.exp ((dG5 - dG3) / RT))⁻¹ ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      ring
    · unfold siteFivePrimeFraction
      positivity
    · unfold siteFivePrimeFraction
      rw [div_lt_one (by positivity)]
      linarith
    · intro hlt
      unfold siteFivePrimeFraction
      have harg_neg : (dG5 - dG3) / RT < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hRT
      have hexp_lt1 : Real.exp ((dG5 - dG3) / RT) < 1 := Real.exp_lt_one_iff.mpr harg_neg
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
  · -- PMF Boltzmann ratio at 300 K: 6 < exp(1.1 / RT_300) < 6.5 and frac > 6/7
    have hboltz_lo : (6 : ℝ) < siteBoltzmannRatio (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 := by
      unfold siteBoltzmannRatio molarGasConstKcal tempMD witnessDeng2017
      set w : ℝ := 2 - (-(-(88 : ℝ) / 10 - -(77 : ℝ) / 10)) /
          ((1987204 : ℝ) / 1000000000 * 300) with hw_def
      have hw_hi : w < (155 : ℝ) / 1000 := by rw [hw_def]; norm_num
      have hrew : (-(-(88 : ℝ) / 10 - -(77 : ℝ) / 10)) /
          ((1987204 : ℝ) / 1000000000 * 300) = 2 - w := by
        rw [hw_def]; ring
      rw [hrew, Real.exp_sub]
      have h2_lo : ((27182 : ℝ) / 10000) ^ 2 < Real.exp 2 := by
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he2]
        exact pow_lt_pow_left₀ exp_one_bounds.1 (by norm_num) (by norm_num)
      have hw_exp_hi : Real.exp w < (((1 : ℝ) - (155 : ℝ) / 4000) ^ 4)⁻¹ := by
        have h1 : Real.exp w < Real.exp ((155 : ℝ) / 1000) := Real.exp_lt_exp.mpr hw_hi
        have h2 : Real.exp ((155 : ℝ) / 1000) ≤ (((1 : ℝ) - (155 : ℝ) / 4000) ^ 4)⁻¹ := by
          have h := exp_upper_inv_pow ((155 : ℝ) / 1000) 4 (by norm_num) (by norm_num)
          convert h using 3; norm_num
        linarith
      have hdiv_lo : ((27182 : ℝ) / 10000) ^ 2 / (((1 : ℝ) - (155 : ℝ) / 4000) ^ 4)⁻¹ <
          Real.exp 2 / Real.exp w := by
        calc ((27182 : ℝ) / 10000) ^ 2 / (((1 : ℝ) - (155 : ℝ) / 4000) ^ 4)⁻¹
            < Real.exp 2 / (((1 : ℝ) - (155 : ℝ) / 4000) ^ 4)⁻¹ :=
              div_lt_div_of_pos_right h2_lo (by norm_num)
          _ < Real.exp 2 / Real.exp w :=
              div_lt_div_of_pos_left (Real.exp_pos 2) (Real.exp_pos w) hw_exp_hi
      have hnum : (6 : ℝ) <
          ((27182 : ℝ) / 10000) ^ 2 / (((1 : ℝ) - (155 : ℝ) / 4000) ^ 4)⁻¹ := by norm_num
      linarith
    have hboltz_hi : siteBoltzmannRatio (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 < (65 : ℝ) / 10 := by
      unfold siteBoltzmannRatio molarGasConstKcal tempMD witnessDeng2017
      set w : ℝ := 2 - (-(-(88 : ℝ) / 10 - -(77 : ℝ) / 10)) /
          ((1987204 : ℝ) / 1000000000 * 300) with hw_def
      have hw_lo : (154 : ℝ) / 1000 < w := by rw [hw_def]; norm_num
      have hrew : (-(-(88 : ℝ) / 10 - -(77 : ℝ) / 10)) /
          ((1987204 : ℝ) / 1000000000 * 300) = 2 - w := by
        rw [hw_def]; ring
      rw [hrew, Real.exp_sub]
      have h2_hi : Real.exp 2 < ((27183 : ℝ) / 10000) ^ 2 := by
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he2]
        exact pow_lt_pow_left₀ exp_one_bounds.2 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hw_exp_lo : ((1 : ℝ) + (154 : ℝ) / 4000) ^ 4 < Real.exp w := by
        have h1 : ((1 : ℝ) + (154 : ℝ) / 4000) ^ 4 ≤ Real.exp ((154 : ℝ) / 1000) := by
          have h := exp_lower_pow ((154 : ℝ) / 1000) 4 (by norm_num) (by norm_num)
          convert h using 2; norm_num
        have h2 : Real.exp ((154 : ℝ) / 1000) < Real.exp w := Real.exp_lt_exp.mpr hw_lo
        linarith
      have hdiv_hi : Real.exp 2 / Real.exp w <
          ((27183 : ℝ) / 10000) ^ 2 / ((1 : ℝ) + (154 : ℝ) / 4000) ^ 4 := by
        calc Real.exp 2 / Real.exp w
            < ((27183 : ℝ) / 10000) ^ 2 / Real.exp w :=
              div_lt_div_of_pos_right h2_hi (Real.exp_pos w)
          _ < ((27183 : ℝ) / 10000) ^ 2 / ((1 : ℝ) + (154 : ℝ) / 4000) ^ 4 :=
              div_lt_div_of_pos_left (by norm_num) (by norm_num) hw_exp_lo
      have hnum : ((27183 : ℝ) / 10000) ^ 2 / ((1 : ℝ) + (154 : ℝ) / 4000) ^ 4 <
          (65 : ℝ) / 10 := by norm_num
      linarith
    have hfrac_lo : (6 : ℝ) / 7 < siteFivePrimeFraction (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 := by
      set r := siteBoltzmannRatio (molarGasConstKcal * tempMD)
        witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 with hr_def
      have hr_pos : 0 < r := by linarith
      have hfrac_eq : siteFivePrimeFraction (molarGasConstKcal * tempMD)
          witnessDeng2017.pmfTot5 witnessDeng2017.pmfTot3 = r / (1 + r) := by
        unfold siteFivePrimeFraction
        have heq : Real.exp ((witnessDeng2017.pmfTot5 - witnessDeng2017.pmfTot3) /
            (molarGasConstKcal * tempMD)) = r⁻¹ := by
          rw [hr_def]; unfold siteBoltzmannRatio
          rw [← Real.exp_neg]; congr 1; ring
        rw [heq]
        field_simp [ne_of_gt hr_pos, ne_of_gt (show 0 < 1 + r by linarith)]
        ring
      rw [hfrac_eq, div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact ⟨hboltz_lo, hboltz_hi, hfrac_lo⟩
  · -- Henderson-Hasselbalch protonation fraction > 0.998 at pKa = 10.2, pH = 7.4
    have hpow_gt : (600 : ℝ) < (10 : ℝ) ^ (witnessDeng2017.quindolinePKa - witnessDeng2017.sprPH) := by
      have hexp_eq : witnessDeng2017.quindolinePKa - witnessDeng2017.sprPH = (14 : ℝ) / 5 := by
        unfold witnessDeng2017; norm_num
      rw [hexp_eq]
      have h5 : (600 : ℝ) ^ (5 : ℕ) < ((10 : ℝ) ^ ((14 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((10 : ℝ) ^ ((14 : ℝ) / 5)) 5,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        have h14 : ((14 : ℝ) / 5) * (5 : ℕ) = (14 : ℕ) := by norm_num
        rw [h14, Real.rpow_natCast]
        norm_num
      by_contra hle
      push Not at hle
      have hle5 : ((10 : ℝ) ^ ((14 : ℝ) / 5)) ^ (5 : ℕ) ≤ (600 : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 5
      linarith
    refine ⟨hpow_gt, ?_, ?_⟩
    · unfold protonatedFraction
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · unfold protonatedFraction
      rw [div_lt_one (by linarith)]
      linarith
  · unfold witnessDeng2017
    norm_num
  · unfold witnessDeng2017
    norm_num

end

end BioProblems.GQuadruplexAbsoluteBindingFreeEnergy
