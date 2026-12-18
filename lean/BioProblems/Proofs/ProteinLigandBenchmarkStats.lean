import BioProblems.Statements.ProteinLigandBenchmarkStats

/-!
# Formal Proofs for Protein-Ligand Binding Affinity Benchmarks

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
and all 4 verbatim-verified published mathematical errata for:

David F. Hahn et al. (2022),
*Best Practices for Constructing, Preparing, and Evaluating Protein-Ligand Binding Affinity
Benchmarks [Article v1.0]*, *Living Journal of Computational Molecular Science* 4(1), 1497,
DOI:10.33011/livecoms.4.1.1497, PMID:36382113, PMCID:PMC9662604.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO `native_decide`, ZERO warnings
under `-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ProteinLigandBenchmarkStats

noncomputable section

open Finset

/-! ### Auxiliary Analytical & Statistical Helpers -/

private lemma exp_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ Real.exp x := fun x _ => by
    linarith [Real.add_one_le_exp x]
  have h2 : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    intro x hx
    let g : ℝ → ℝ := fun u => Real.exp u - (1 + u + u ^ 2 / 2)
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (Real.exp u - (1 + u)) u := by
      intro u _
      have hd1 := Real.hasDerivAt_exp u
      have hd2 : HasDerivAt (fun v : ℝ => 1 + v + v ^ 2 / 2) (1 + u) u := by
        have h1 : HasDerivAt (fun v : ℝ => (1 : ℝ) + v) (0 + 1) u :=
          (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) u :=
          (hasDerivAt_pow 2 u).div_const 2
        have htot := h1.fun_add hsq
        have hval : 0 + 1 + ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 = 1 + u := by norm_num
        rwa [hval] at htot
      exact hd1.fun_sub hd2
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u (interior_subset hu)).deriv]
          linarith [h1 u (interior_subset hu)])
    have h0 : g 0 ≤ g x := hmono (le_refl (0 : ℝ)) hx hx
    simp only [g, Real.exp_zero] at h0
    linarith
  let f : ℝ → ℝ := fun u => Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (Real.exp u - (1 + u + u ^ 2 / 2)) u := by
    intro u _
    have hd1 := Real.hasDerivAt_exp u
    have hd2 : HasDerivAt (fun v : ℝ => 1 + v + v ^ 2 / 2 + v ^ 3 / 6)
        (1 + u + u ^ 2 / 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => (1 : ℝ) + v) (0 + 1) u :=
        (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have hcb : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) u :=
        (hasDerivAt_pow 3 u).div_const 6
      have htot := (h1.fun_add hsq).fun_add hcb
      have hval : 0 + 1 + ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 + ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 =
          1 + u + u ^ 2 / 2 := by norm_num; ring
      rwa [hval] at htot
    exact hd1.fun_sub hd2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv u (interior_subset hu)).deriv]
        linarith [h2 u (interior_subset hu)])
  have h0 : f 0 ≤ f t := hmono (le_refl (0 : ℝ)) ht ht
  simp only [f, Real.exp_zero] at h0
  linarith

private lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 - x ≤ Real.exp (-x) := fun x _ => by
    linarith [Real.add_one_le_exp (-x)]
  have h2 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    intro x hx
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (Real.exp (-u) - (1 - u)) u := by
      intro u _
      have hd1 : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2) (-1 + u) u := by
        have h1' : HasDerivAt (fun v : ℝ => (1 : ℝ) - v) (0 - 1) u :=
          (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) u :=
          (hasDerivAt_pow 2 u).div_const 2
        have htot := h1'.fun_add hsq
        have hval : 0 - 1 + ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 = -1 + u := by norm_num
        rwa [hval] at htot
      have hd2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
        have hc := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).fun_neg
        have hval : Real.exp (-u) * (-1) = -Real.exp (-u) := by ring
        rwa [hval] at hc
      have htot := hd1.fun_sub hd2
      have hval : -1 + u - -Real.exp (-u) = Real.exp (-u) - (1 - u) := by ring
      rwa [hval] at htot
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u (interior_subset hu)).deriv]
          linarith [h1 u (interior_subset hu)])
    have h0 : g 0 ≤ g x := hmono (le_refl (0 : ℝ)) hx hx
    simp only [g, neg_zero, Real.exp_zero] at h0
    linarith
  let f : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f ((1 - u + u ^ 2 / 2) - Real.exp (-u)) u := by
    intro u _
    have hd1 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
      have hc := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).fun_neg
      have hval : Real.exp (-u) * (-1) = -Real.exp (-u) := by ring
      rwa [hval] at hc
    have hd2 : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2 - v ^ 3 / 6)
        (-1 + u - u ^ 2 / 2) u := by
      have h1' : HasDerivAt (fun v : ℝ => (1 : ℝ) - v) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have hcb : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) u :=
        (hasDerivAt_pow 3 u).div_const 6
      have htot := (h1'.fun_add hsq).fun_sub hcb
      have hval : 0 - 1 + ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 =
          -1 + u - u ^ 2 / 2 := by norm_num; ring
      rwa [hval] at htot
    have htot := hd1.fun_sub hd2
    have hval : -Real.exp (-u) - (-1 + u - u ^ 2 / 2) = 1 - u + u ^ 2 / 2 - Real.exp (-u) := by ring
    rwa [hval] at htot
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv u (interior_subset hu)).deriv]
        linarith [h2 u (interior_subset hu)])
  have h0 : f 0 ≤ f t := hmono (le_refl (0 : ℝ)) ht ht
  simp only [f, neg_zero, Real.exp_zero] at h0
  linarith

private lemma log_ten_bounds : (23 : ℝ) / 10 < Real.log 10 ∧ Real.log 10 < (231 : ℝ) / 100 := by
  constructor
  · have ht : (0 : ℝ) ≤ (23 : ℝ) / 160 := by norm_num
    have hstep := exp_neg_ge_cubic ht
    have hpos : (0 : ℝ) < 1 - (23 : ℝ) / 160 + ((23 : ℝ) / 160) ^ 2 / 2 - ((23 : ℝ) / 160) ^ 3 / 6 := by
      norm_num
    have hpow : (1 - (23 : ℝ) / 160 + ((23 : ℝ) / 160) ^ 2 / 2 - ((23 : ℝ) / 160) ^ 3 / 6) ^ 16 ≤
        (Real.exp (-((23 : ℝ) / 160))) ^ 16 :=
      pow_le_pow_left₀ (le_of_lt hpos) hstep 16
    have hexp_pow : (Real.exp (-((23 : ℝ) / 160))) ^ 16 = Real.exp (-((23 : ℝ) / 10)) := by
      rw [← Real.exp_nat_mul]
      congr 1; norm_num
    rw [hexp_pow] at hpow
    have hnum : (1 : ℝ) / 10 <
        (1 - (23 : ℝ) / 160 + ((23 : ℝ) / 160) ^ 2 / 2 - ((23 : ℝ) / 160) ^ 3 / 6) ^ 16 := by
      norm_num
    have hlt_inv : (1 : ℝ) / 10 < Real.exp (-((23 : ℝ) / 10)) := lt_of_lt_of_le hnum hpow
    rw [Real.exp_neg] at hlt_inv
    have hexp_lt : Real.exp ((23 : ℝ) / 10) < 10 := by
      have hp : 0 < Real.exp ((23 : ℝ) / 10) := Real.exp_pos _
      rw [one_div, inv_lt_inv₀ (by norm_num) hp] at hlt_inv
      exact hlt_inv
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at hlog
  · have ht : (0 : ℝ) ≤ (231 : ℝ) / 800 := by norm_num
    have hstep := exp_ge_cubic ht
    have hpos : (0 : ℝ) < 1 + (231 : ℝ) / 800 + ((231 : ℝ) / 800) ^ 2 / 2 + ((231 : ℝ) / 800) ^ 3 / 6 := by
      norm_num
    have hpow : (1 + (231 : ℝ) / 800 + ((231 : ℝ) / 800) ^ 2 / 2 + ((231 : ℝ) / 800) ^ 3 / 6) ^ 8 ≤
        (Real.exp ((231 : ℝ) / 800)) ^ 8 :=
      pow_le_pow_left₀ (le_of_lt hpos) hstep 8
    have hexp_pow : (Real.exp ((231 : ℝ) / 800)) ^ 8 = Real.exp ((231 : ℝ) / 100) := by
      rw [← Real.exp_nat_mul]
      congr 1; norm_num
    rw [hexp_pow] at hpow
    have hnum : (10 : ℝ) <
        (1 + (231 : ℝ) / 800 + ((231 : ℝ) / 800) ^ 2 / 2 + ((231 : ℝ) / 800) ^ 3 / 6) ^ 8 := by
      norm_num
    have hlt : (10 : ℝ) < Real.exp ((231 : ℝ) / 100) := lt_of_lt_of_le hnum hpow
    have hlog := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at hlog

private lemma sum_centered_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - sampleMean x) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold sampleMean
  field_simp [hnR]
  ring

private lemma cauchy_schwarz_fin {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa using h

private lemma sampleVar_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleVar x := by
  unfold sampleVar sumCenteredProd
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i _
    exact mul_self_nonneg _
  · exact Nat.cast_nonneg n

private lemma weighted_am_gm {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ (1 - t) * b ^ t ≤ (1 - t) * a + t * b := by
  have hm : 0 < (1 - t) * a + t * b := by
    by_cases h : t = 0
    · subst h; simpa using ha
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
      have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt ha)
      have h2 : 0 < t * b := mul_pos ht_pos hb
      linarith
  have hlog : Real.log (a ^ (1 - t) * b ^ t) ≤ Real.log ((1 - t) * a + t * b) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
      Real.log_rpow ha, Real.log_rpow hb]
    have hu : Real.log (a / ((1 - t) * a + t * b)) ≤ a / ((1 - t) * a + t * b) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha hm)
    have hv : Real.log (b / ((1 - t) * a + t * b)) ≤ b / ((1 - t) * a + t * b) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb hm)
    rw [Real.log_div ha.ne' hm.ne'] at hu
    rw [Real.log_div hb.ne' hm.ne'] at hv
    have hcomb :
        (1 - t) * (Real.log a - Real.log ((1 - t) * a + t * b)) +
          t * (Real.log b - Real.log ((1 - t) * a + t * b)) ≤
        (1 - t) * (a / ((1 - t) * a + t * b) - 1) +
          t * (b / ((1 - t) * a + t * b) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left hv ht0)
    have hrhs :
        (1 - t) * (a / ((1 - t) * a + t * b) - 1) +
          t * (b / ((1 - t) * a + t * b) - 1) = 0 := by
      field_simp [hm.ne']
      ring
    rw [hrhs] at hcomb
    linarith
  exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)) hm).mp hlog

private lemma partitionZ_pos {N : ℕ} (sys : AlchemicalSystem N) (lam : ℝ) :
    0 < partitionZ sys lam := by
  unfold partitionZ
  refine Finset.sum_pos (fun i _ => Real.exp_pos _) ?_
  exact ⟨⟨0, sys.hN⟩, Finset.mem_univ _⟩

private lemma boltzmannProb_pos {N : ℕ} (sys : AlchemicalSystem N) (lam : ℝ) (i : Fin N) :
    0 < boltzmannProb sys lam i :=
  div_pos (Real.exp_pos _) (partitionZ_pos sys lam)

private lemma boltzmannProb_sum_one {N : ℕ} (sys : AlchemicalSystem N) (lam : ℝ) :
    ∑ i : Fin N, boltzmannProb sys lam i = 1 := by
  unfold boltzmannProb
  rw [← Finset.sum_div]
  exact div_self (partitionZ_pos sys lam).ne'

private lemma hasDerivAt_linearHamiltonian {N : ℕ} (sys : AlchemicalSystem N) (lam : ℝ) (i : Fin N) :
    HasDerivAt (fun l => linearHamiltonian sys l i) (deltaH sys i) lam := by
  unfold linearHamiltonian deltaH
  have hd1 : HasDerivAt (fun l : ℝ => (1 - l) * sys.H0 i) ((0 - 1) * sys.H0 i) lam :=
    ((hasDerivAt_const lam (1 : ℝ)).fun_sub (hasDerivAt_id lam)).mul_const (sys.H0 i)
  have hd2 : HasDerivAt (fun l : ℝ => l * sys.H1 i) (1 * sys.H1 i) lam :=
    (hasDerivAt_id lam).mul_const (sys.H1 i)
  have htot := hd1.fun_add hd2
  have hval : (0 - 1) * sys.H0 i + 1 * sys.H1 i = sys.H1 i - sys.H0 i := by ring
  rwa [hval] at htot

private lemma hasDerivAt_partitionZ {N : ℕ} (sys : AlchemicalSystem N) (lam : ℝ) :
    HasDerivAt (partitionZ sys)
      (-sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i)
      lam := by
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun l => Real.exp (-sys.beta * linearHamiltonian sys l i))
        (-sys.beta * (Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i)) lam := by
    intro i
    have hmul := (hasDerivAt_linearHamiltonian sys lam i).const_mul (-sys.beta)
    have hexp := (Real.hasDerivAt_exp (-sys.beta * linearHamiltonian sys lam i)).comp lam hmul
    have hval : Real.exp (-sys.beta * linearHamiltonian sys lam i) * (-sys.beta * deltaH sys i) =
        -sys.beta * (Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i) := by ring
    rwa [hval] at hexp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hval : ∑ i : Fin N, -sys.beta * (Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i) =
      -sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i := by
    rw [Finset.mul_sum]
  rw [hval] at hsum
  exact hsum

private lemma rpow_pos_lt_of_pow_lt {x y : ℝ} {n : ℕ} (_hn : 0 < n) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ n < y ^ n) : x < y := by
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ hy hle n
  linarith

/-! ### Suite 1: Cruickshank / Blow DPI (Eq. 1, `FD1`) & Verbatim Erratum 1 -/

/-- **Theorem 1 (`Cruickshank / Blow Coordinate Error & Verbatim Erratum 1`)**:
    1. Exact algebraic derivation of Blow's (2002) Eq. (9) DPI from Cruickshank (1999) +
       reciprocal-space reflection count `n_obs = C * (2*pi/3) * V_a * d_min^(-3)`.
    2. Tight numerical bounds on analytical prefactors (`1.27 < (2*pi/3)^(1/3) < 1.29` and
       `2.21 < sqrt(3) * (2*pi/3)^(1/3) < 2.22`).
    3. Strict monotonicity of repaired `coordErrRepaired` in `R_free, N_i, V_a` and strict
       antitonicity in `n_obs`.
    4. Exact `[L]^1` length homogeneity of repaired Eq. (1) under `V_a -> alpha^3 * V_a`,
       contrasted with Verbatim Erratum 1's wrong `[L]^(3/4)` dimension (`alpha^(3/4)`).
    5. Exact intensive ASU-replication invariance `(N_i, V_a, n_obs) -> (k N_i, k V_a, k n_obs)`
       of repaired Eq. (1), contrasted with Verbatim Erratum 1's `k^(11/12)` blow-up.
    6. Exact inflation ratio `coordErrVerbatim / coordErrRepaired = N_i / V_a^(1/12)` and
       Table 1 PDB witnesses (`4DJW`: repaired `< 0.25 < 0.7 A` vs verbatim `> 400`, >2000x;
       `4GIH`: repaired `< 0.30 < 0.7 A` vs verbatim `> 250`, >900x). -/
theorem solution_cruickshank_blow_dpi_and_erratum1 :
    -- (1) Exact Cruickshank -> Blow Eq. (9) derivation
    (∀ N_i C R_free d_min V_a : ℝ,
      0 < N_i → 0 < C → 0 < R_free → 0 < d_min → 0 < V_a →
      let n_obs := reciprocalReflections C V_a d_min
      cruickshankDPI N_i n_obs C R_free d_min = blowDPIRepaired R_free N_i V_a n_obs) ∧
    -- (2) Analytical prefactor bounds (~1.28 and ~2.22)
    ((127 : ℝ) / 100 < blowPrefactor1D ∧ blowPrefactor1D < (129 : ℝ) / 100 ∧
     (221 : ℝ) / 100 < blowPrefactor3D ∧ blowPrefactor3D < (222 : ℝ) / 100) ∧
    -- (3) Monotonicity in (R_free, N_i, V_a) and antitonicity in n_obs
    (∀ R1 R2 N1 N2 V1 V2 n1 n2 : ℝ,
      0 < R1 → R1 < R2 → 0 < N1 → N1 < N2 → 0 < V1 → V1 < V2 → 0 < n1 → n1 < n2 →
      coordErrRepaired R1 N1 V1 n1 < coordErrRepaired R2 N1 V1 n1 ∧
      coordErrRepaired R1 N1 V1 n1 < coordErrRepaired R1 N2 V1 n1 ∧
      coordErrRepaired R1 N1 V1 n1 < coordErrRepaired R1 N1 V2 n1 ∧
      coordErrRepaired R1 N1 V1 n2 < coordErrRepaired R1 N1 V1 n1) ∧
    -- (4) Dimensional homogeneity: repaired [L]^1 vs verbatim [L]^(3/4)
    (∀ R_free N_i V_a n_obs alpha : ℝ,
      0 < R_free → 0 < N_i → 0 < V_a → 0 < n_obs → 0 < alpha →
      coordErrRepaired R_free N_i (alpha ^ 3 * V_a) n_obs =
        alpha * coordErrRepaired R_free N_i V_a n_obs ∧
      coordErrVerbatim R_free N_i (alpha ^ 3 * V_a) n_obs =
        alpha ^ ((3 : ℝ) / 4) * coordErrVerbatim R_free N_i V_a n_obs) ∧
    -- (5) Intensive ASU replication: repaired k^0 = 1 vs verbatim k^(11/12)
    (∀ R_free N_i V_a n_obs k : ℝ,
      0 < R_free → 0 < N_i → 0 < V_a → 0 < n_obs → 0 < k →
      coordErrRepaired R_free (k * N_i) (k * V_a) (k * n_obs) =
        coordErrRepaired R_free N_i V_a n_obs ∧
      coordErrVerbatim R_free (k * N_i) (k * V_a) (k * n_obs) =
        k ^ ((11 : ℝ) / 12) * coordErrVerbatim R_free N_i V_a n_obs) ∧
    -- (6) Exact Verbatim Erratum 1 ratio & Table 1 PDB 4DJW / 4GIH blow-up witnesses
    ((∀ R_free N_i V_a n_obs : ℝ,
      0 < R_free → 0 < N_i → 0 < V_a → 0 < n_obs →
      coordErrVerbatim R_free N_i V_a n_obs / coordErrRepaired R_free N_i V_a n_obs =
        N_i / V_a ^ ((1 : ℝ) / 12)) ∧
     coordErrRepaired witness4DJW.R_free witness4DJW.N_i witness4DJW.V_a witness4DJW.n_obs < (1 : ℝ) / 4 ∧
     (400 : ℝ) < coordErrVerbatim witness4DJW.R_free witness4DJW.N_i witness4DJW.V_a witness4DJW.n_obs ∧
     coordErrRepaired witness4GIH.R_free witness4GIH.N_i witness4GIH.V_a witness4GIH.n_obs < (3 : ℝ) / 10 ∧
     (250 : ℝ) < coordErrVerbatim witness4GIH.R_free witness4GIH.N_i witness4GIH.V_a witness4GIH.n_obs) := by
  -- Helper: rewrite coordErrVerbatim in rpow form
  have hverb_eq : ∀ R_free N_i V_a n_obs : ℝ, 0 < N_i → 0 < V_a →
      coordErrVerbatim R_free N_i V_a n_obs =
        ((222 : ℝ) / 100) * R_free * N_i ^ ((3 : ℝ) / 2) * V_a ^ ((1 : ℝ) / 4) /
          n_obs ^ ((5 : ℝ) / 6) := by
    intro R_free N_i V_a n_obs hN hV
    unfold coordErrVerbatim
    have hsq : Real.sqrt (N_i ^ (3 : ℕ) * Real.sqrt V_a) =
        N_i ^ ((3 : ℝ) / 2) * V_a ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_mul (pow_nonneg (le_of_lt hN) 3),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast N_i 3, ← Real.rpow_mul (le_of_lt hN),
        ← Real.rpow_mul (le_of_lt hV)]
      norm_num
    rw [hsq]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Cruickshank -> Blow Eq. (9)
    intro N_i C R_free d_min V_a hN hC hRf hd hV
    dsimp only
    unfold cruickshankDPI blowDPIRepaired blowPrefactor1D reciprocalReflections
    have h2pi3 : 0 < 2 * Real.pi / 3 := by positivity
    have hn_pos : 0 < C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ)) := by positivity
    -- First express C^(-1/3) * d_min = (2*pi/3)^(1/3) * V_a^(1/3) / n_obs^(1/3)
    have hcd : C ^ (-(1 : ℝ) / 3) * d_min =
        (2 * Real.pi / 3) ^ ((1 : ℝ) / 3) * V_a ^ ((1 : ℝ) / 3) /
          (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (le_of_lt hV),
        Real.mul_rpow (le_of_lt hC) (le_of_lt h2pi3),
        ← Real.rpow_mul (le_of_lt hd)]
      have h3 : (-(3 : ℝ)) * ((1 : ℝ) / 3) = -1 := by norm_num
      have hneg13 : -(1 : ℝ) / 3 = -((1 : ℝ) / 3) := by ring
      rw [h3, Real.rpow_neg_one, hneg13, Real.rpow_neg (le_of_lt hC)]
      have hC13 : C ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
      have hpi13 : (2 * Real.pi / 3) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos h2pi3 _).ne'
      have hV13 : V_a ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
      field_simp [hC13, hpi13, hV13, hd.ne']
    rw [Real.sqrt_div (le_of_lt hN), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hmul_assoc : N_i ^ ((1 : ℝ) / 2) / (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 2) *
        C ^ (-(1 : ℝ) / 3) * R_free * d_min =
        N_i ^ ((1 : ℝ) / 2) / (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 2) *
          (C ^ (-(1 : ℝ) / 3) * d_min) * R_free := by ring
    rw [hmul_assoc, hcd]
    have hpow_comb :
        (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 2) *
          (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 3) =
        (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; norm_num
    rw [← hpow_comb]
    have hden1 : (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    have hden2 : (C * (2 * Real.pi / 3) * V_a * d_min ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 3) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hden1, hden2]
  · -- (2) Analytical prefactor bounds
    have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
    have h2pi3 : 0 < 2 * Real.pi / 3 := by positivity
    have h1D_cube : blowPrefactor1D ^ 3 = 2 * Real.pi / 3 := by
      unfold blowPrefactor1D
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h2pi3)]
      norm_num
    have h3D_sixth : blowPrefactor3D ^ 6 = 12 * Real.pi ^ 2 := by
      unfold blowPrefactor3D
      rw [mul_pow]
      have hsq3 : (Real.sqrt 3) ^ 6 = 27 := by
        have : (Real.sqrt 3) ^ 6 = ((Real.sqrt 3) ^ 2) ^ 3 := by ring
        rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hb6 : blowPrefactor1D ^ 6 = (blowPrefactor1D ^ 3) ^ 2 := by ring
      rw [hsq3, hb6, h1D_cube]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply rpow_pos_lt_of_pow_lt (n := 3) (by norm_num) (by norm_num) (by unfold blowPrefactor1D; positivity)
      rw [h1D_cube]; linarith
    · apply rpow_pos_lt_of_pow_lt (n := 3) (by norm_num) (by unfold blowPrefactor1D; positivity) (by norm_num)
      rw [h1D_cube]; linarith
    · apply rpow_pos_lt_of_pow_lt (n := 6) (by norm_num) (by norm_num)
        (by unfold blowPrefactor3D blowPrefactor1D; positivity)
      rw [h3D_sixth]
      nlinarith
    · apply rpow_pos_lt_of_pow_lt (n := 6) (by norm_num)
        (by unfold blowPrefactor3D blowPrefactor1D; positivity) (by norm_num)
      rw [h3D_sixth]
      nlinarith
  · -- (3) Strict monotonicity and antitonicity
    intro R1 R2 N1 N2 V1 V2 n1 n2 hR1 hR12 hN1 hN12 hV1 hV12 hn1 hn12
    have hN2 : 0 < N2 := lt_trans hN1 hN12
    have hV2 : 0 < V2 := lt_trans hV1 hV12
    have hn2 : 0 < n2 := lt_trans hn1 hn12
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold coordErrRepaired
      apply div_lt_div_of_pos_right _ (Real.rpow_pos_of_pos hn1 _)
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hV1 _)
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hN1 _)
      exact mul_lt_mul_of_pos_left hR12 (by norm_num)
    · unfold coordErrRepaired
      apply div_lt_div_of_pos_right _ (Real.rpow_pos_of_pos hn1 _)
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hV1 _)
      apply mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hN1) hN12 (by norm_num))
      positivity
    · unfold coordErrRepaired
      apply div_lt_div_of_pos_right _ (Real.rpow_pos_of_pos hn1 _)
      apply mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hV1) hV12 (by norm_num))
      positivity
    · unfold coordErrRepaired
      exact div_lt_div_of_pos_left (by positivity) (Real.rpow_pos_of_pos hn1 _)
        (Real.rpow_lt_rpow (le_of_lt hn1) hn12 (by norm_num))
  · -- (4) Dimensional homogeneity under V_a -> alpha^3 * V_a
    intro R_free N_i V_a n_obs alpha hRf hN hV hn ha
    constructor
    · unfold coordErrRepaired
      rw [Real.mul_rpow (pow_nonneg (le_of_lt ha) 3) (le_of_lt hV),
        ← Real.rpow_natCast alpha 3, ← Real.rpow_mul (le_of_lt ha)]
      norm_num
      ring
    · rw [hverb_eq R_free N_i (alpha ^ 3 * V_a) n_obs hN (by positivity),
        hverb_eq R_free N_i V_a n_obs hN hV,
        Real.mul_rpow (pow_nonneg (le_of_lt ha) 3) (le_of_lt hV),
        ← Real.rpow_natCast alpha 3, ← Real.rpow_mul (le_of_lt ha)]
      have h34 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 4) = (3 : ℝ) / 4 := by norm_num
      rw [h34]
      ring
  · -- (5) Intensive ASU-replication invariance vs k^(11/12) blow-up
    intro R_free N_i V_a n_obs k hRf hN hV hn hk
    constructor
    · unfold coordErrRepaired
      rw [Real.mul_rpow (le_of_lt hk) (le_of_lt hN),
        Real.mul_rpow (le_of_lt hk) (le_of_lt hV),
        Real.mul_rpow (le_of_lt hk) (le_of_lt hn)]
      have hk_cancel : k ^ ((1 : ℝ) / 2) * k ^ ((1 : ℝ) / 3) = k ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hk]; congr 1; norm_num
      have hk56 : k ^ ((5 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
      have hn56 : n_obs ^ ((5 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      calc
        222 / 100 * R_free * (k ^ ((1 : ℝ) / 2) * N_i ^ ((1 : ℝ) / 2)) *
            (k ^ ((1 : ℝ) / 3) * V_a ^ ((1 : ℝ) / 3)) /
            (k ^ ((5 : ℝ) / 6) * n_obs ^ ((5 : ℝ) / 6))
            = (k ^ ((1 : ℝ) / 2) * k ^ ((1 : ℝ) / 3)) *
              (222 / 100 * R_free * N_i ^ ((1 : ℝ) / 2) * V_a ^ ((1 : ℝ) / 3)) /
              (k ^ ((5 : ℝ) / 6) * n_obs ^ ((5 : ℝ) / 6)) := by ring
        _ = k ^ ((5 : ℝ) / 6) *
              (222 / 100 * R_free * N_i ^ ((1 : ℝ) / 2) * V_a ^ ((1 : ℝ) / 3)) /
              (k ^ ((5 : ℝ) / 6) * n_obs ^ ((5 : ℝ) / 6)) := by rw [hk_cancel]
        _ = 222 / 100 * R_free * N_i ^ ((1 : ℝ) / 2) * V_a ^ ((1 : ℝ) / 3) /
              n_obs ^ ((5 : ℝ) / 6) := by field_simp [hk56, hn56]
    · rw [hverb_eq R_free (k * N_i) (k * V_a) (k * n_obs) (mul_pos hk hN) (mul_pos hk hV),
        hverb_eq R_free N_i V_a n_obs hN hV,
        Real.mul_rpow (le_of_lt hk) (le_of_lt hN),
        Real.mul_rpow (le_of_lt hk) (le_of_lt hV),
        Real.mul_rpow (le_of_lt hk) (le_of_lt hn)]
      have hk_comb : k ^ ((3 : ℝ) / 2) * k ^ ((1 : ℝ) / 4) / k ^ ((5 : ℝ) / 6) =
          k ^ ((11 : ℝ) / 12) := by
        rw [← Real.rpow_add hk, ← Real.rpow_sub hk]
        congr 1; norm_num
      have hk56 : k ^ ((5 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
      have hn56 : n_obs ^ ((5 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      rw [← hk_comb]
      field_simp [hk56, hn56]
  · -- (6) Exact ratio & concrete Table 1 4DJW / 4GIH witnesses
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro R_free N_i V_a n_obs hRf hN hV hn
      rw [hverb_eq R_free N_i V_a n_obs hN hV]
      unfold coordErrRepaired
      have hN12 : N_i ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
      have hV13 : V_a ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
      have hn56 : n_obs ^ ((5 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      have hV112 : V_a ^ ((1 : ℝ) / 12) ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
      have hN_pow : N_i ^ ((3 : ℝ) / 2) = N_i * N_i ^ ((1 : ℝ) / 2) := by
        have h32 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
        rw [h32, Real.rpow_add hN, Real.rpow_one]
      have hV_pow : V_a ^ ((1 : ℝ) / 3) = V_a ^ ((1 : ℝ) / 4) * V_a ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_add hV]; congr 1; norm_num
      rw [hN_pow, hV_pow]
      field_simp [hRf.ne', hN12, hV13, hn56, hV112]
    · -- 4DJW repaired < 1/4 (raise to 6th power)
      have hpos : 0 ≤ coordErrRepaired witness4DJW.R_free witness4DJW.N_i witness4DJW.V_a witness4DJW.n_obs := by
        simp only [coordErrRepaired, witness4DJW]; positivity
      apply rpow_pos_lt_of_pow_lt (n := 6) (by norm_num) hpos (by norm_num)
      simp only [coordErrRepaired, witness4DJW]
      rw [div_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (7079 ^ ((1 : ℝ) / 2)) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7079),
        ← Real.rpow_natCast (254108 ^ ((1 : ℝ) / 3)) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 254108),
        ← Real.rpow_natCast (80761 ^ ((5 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 80761)]
      norm_num
    · -- 4DJW verbatim > 400 (raise to 12th power)
      rw [hverb_eq witness4DJW.R_free witness4DJW.N_i witness4DJW.V_a witness4DJW.n_obs
        (by simp [witness4DJW]) (by simp [witness4DJW])]
      have hpos : 0 ≤ ((222 : ℝ) / 100) * witness4DJW.R_free * witness4DJW.N_i ^ ((3 : ℝ) / 2) *
          witness4DJW.V_a ^ ((1 : ℝ) / 4) / witness4DJW.n_obs ^ ((5 : ℝ) / 6) := by
        simp only [witness4DJW]; positivity
      apply rpow_pos_lt_of_pow_lt (n := 12) (by norm_num) (by norm_num) hpos
      simp only [witness4DJW]
      rw [div_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (7079 ^ ((3 : ℝ) / 2)) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7079),
        ← Real.rpow_natCast (254108 ^ ((1 : ℝ) / 4)) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 254108),
        ← Real.rpow_natCast (80761 ^ ((5 : ℝ) / 6)) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 80761)]
      norm_num
    · -- 4GIH repaired < 3/10 (raise to 6th power)
      have hpos : 0 ≤ coordErrRepaired witness4GIH.R_free witness4GIH.N_i witness4GIH.V_a witness4GIH.n_obs := by
        simp only [coordErrRepaired, witness4GIH]; positivity
      apply rpow_pos_lt_of_pow_lt (n := 6) (by norm_num) hpos (by norm_num)
      simp only [coordErrRepaired, witness4GIH]
      rw [div_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (2477 ^ ((1 : ℝ) / 2)) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2477),
        ← Real.rpow_natCast (71184 ^ ((1 : ℝ) / 3)) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 71184),
        ← Real.rpow_natCast (19107 ^ ((5 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 19107)]
      norm_num
    · -- 4GIH verbatim > 250 (raise to 12th power)
      rw [hverb_eq witness4GIH.R_free witness4GIH.N_i witness4GIH.V_a witness4GIH.n_obs
        (by simp [witness4GIH]) (by simp [witness4GIH])]
      have hpos : 0 ≤ ((222 : ℝ) / 100) * witness4GIH.R_free * witness4GIH.N_i ^ ((3 : ℝ) / 2) *
          witness4GIH.V_a ^ ((1 : ℝ) / 4) / witness4GIH.n_obs ^ ((5 : ℝ) / 6) := by
        simp only [witness4GIH]; positivity
      apply rpow_pos_lt_of_pow_lt (n := 12) (by norm_num) (by norm_num) hpos
      simp only [witness4GIH]
      rw [div_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (2477 ^ ((3 : ℝ) / 2)) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2477),
        ← Real.rpow_natCast (71184 ^ ((1 : ℝ) / 4)) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 71184),
        ← Real.rpow_natCast (19107 ^ ((5 : ℝ) / 6)) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 19107)]
      norm_num

/-! ### Suite 2: Binding Thermodynamics, Cycle Closure & Verbatim Erratum 4 (Eq. 2) -/

/-- **Theorem 2 (`Binding Thermodynamics, Cycle Closure & Verbatim Erratum 4`)**:
    1. Exact conversion `DeltaG = -(k_B T ln 10) * pActivity` and inversion `K_d = C^Theta exp(DeltaG / (k_B T))`.
    2. Strict monotonicity of `DeltaG` in `K_d` and strict antitonicity of `pActivity` in `K_d`.
    3. Exact `C^Theta`-invariance of `DeltaDeltaG = k_B T ln(K_{d,b} / K_{d,a}) = -(k_B T ln 10) * Delta pK_d`.
    4. Exact 4-leg alchemical thermodynamic cycle closure AND arbitrary `k`-cycle perturbation-map
       sum closure `cycleClosureSum hk G = 0`.
    5. **Verbatim Erratum 4**: At `298.15 K`, `RT ln 10 ∈ (1.36, 1.37)` yields `0.44 log units < 0.61 < 0.64 kcal/mol`
       while matching Sec. S15/Checklist's `5.0 / (RT ln 10) ∈ (3.65, 3.70)` and `3.0 / (RT ln 10) ∈ (2.19, 2.21)`;
       even at `310 K`, `0.44 * RT ln 10 < 0.63 < 0.64`; and achieving `0.44 * RT ln 10 = 0.64` requires `T > 315 K`. -/
theorem solution_binding_thermodynamics_cycle_and_erratum4 :
    -- (1) Exact pActivity <-> DeltaG identity & inversion
    (∀ kBT C0 Kd : ℝ, 0 < kBT → 0 < C0 → 0 < Kd →
      bindingFreeEnergy kBT C0 Kd = -(kBT * Real.log 10) * pActivity C0 Kd ∧
      C0 * Real.exp (bindingFreeEnergy kBT C0 Kd / kBT) = Kd) ∧
    -- (2) Strict monotonicity / antitonicity
    (∀ kBT C0 Kda Kdb : ℝ, 0 < kBT → 0 < C0 → 0 < Kda → Kda < Kdb →
      bindingFreeEnergy kBT C0 Kda < bindingFreeEnergy kBT C0 Kdb ∧
      pActivity C0 Kdb < pActivity C0 Kda) ∧
    -- (3) Exact C^Theta invariance of DeltaDeltaG
    (∀ kBT C1 C2 Kda Kdb : ℝ, 0 < kBT → 0 < C1 → 0 < C2 → 0 < Kda → 0 < Kdb →
      relBindingFreeEnergy kBT C1 Kda Kdb = kBT * Real.log (Kdb / Kda) ∧
      relBindingFreeEnergy kBT C1 Kda Kdb = relBindingFreeEnergy kBT C2 Kda Kdb ∧
      relBindingFreeEnergy kBT C1 Kda Kdb =
        -(kBT * Real.log 10) * (pActivity C1 Kdb - pActivity C1 Kda)) ∧
    -- (4) Exact 4-leg alchemical cycle closure & arbitrary k-cycle perturbation-map closure
    ((∀ G_P G_A G_B G_PA G_PB : ℝ,
      (G_PB - G_P - G_B) - (G_PA - G_P - G_A) = (G_PB - G_PA) - (G_B - G_A)) ∧
     (∀ (k : ℕ) (hk : 0 < k) (G : Fin k → ℝ), cycleClosureSum hk G = 0)) ∧
    -- (5) Verbatim Erratum 4: S13 (0.44 log -> 0.64 kcal/mol) vs S15/Checklist (298.15 K)
    (let rtln10_298 := gasConstKcal * ((29815 : ℝ) / 100) * Real.log 10
     let rtln10_310 := gasConstKcal * (310 : ℝ) * Real.log 10
     (136 : ℝ) / 100 < rtln10_298 ∧ rtln10_298 < (137 : ℝ) / 100 ∧
     ((44 : ℝ) / 100) * rtln10_298 < (61 : ℝ) / 100 ∧
     ((44 : ℝ) / 100) * rtln10_310 < (63 : ℝ) / 100 ∧
     (365 : ℝ) / 100 < 5 / rtln10_298 ∧ 5 / rtln10_298 < (370 : ℝ) / 100 ∧
     (219 : ℝ) / 100 < 3 / rtln10_298 ∧ 3 / rtln10_298 < (221 : ℝ) / 100 ∧
     (∀ T : ℝ, ((44 : ℝ) / 100) * (gasConstKcal * T * Real.log 10) = (64 : ℝ) / 100 → 315 < T)) := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro kBT C0 Kd hkBT hC0 hKd
    constructor
    · unfold bindingFreeEnergy pActivity
      field_simp [hlog10_pos.ne']
    · unfold bindingFreeEnergy
      rw [mul_div_cancel_left₀ _ hkBT.ne', Real.exp_log (div_pos hKd hC0)]
      field_simp [hC0.ne']
  · intro kBT C0 Kda Kdb hkBT hC0 hKda hab
    have hlog_lt : Real.log (Kda / C0) < Real.log (Kdb / C0) :=
      Real.log_lt_log (div_pos hKda hC0) (div_lt_div_of_pos_right hab hC0)
    constructor
    · unfold bindingFreeEnergy
      exact mul_lt_mul_of_pos_left hlog_lt hkBT
    · unfold pActivity
      have hdiv : Real.log (Kda / C0) / Real.log 10 < Real.log (Kdb / C0) / Real.log 10 :=
        div_lt_div_of_pos_right hlog_lt hlog10_pos
      linarith
  · intro kBT C1 C2 Kda Kdb hkBT hC1 hC2 hKda hKdb
    have hddG : ∀ C : ℝ, 0 < C →
        relBindingFreeEnergy kBT C Kda Kdb = kBT * Real.log (Kdb / Kda) := by
      intro C hC
      unfold relBindingFreeEnergy bindingFreeEnergy
      rw [← mul_sub, ← Real.log_div (div_pos hKdb hC).ne' (div_pos hKda hC).ne']
      congr 2
      field_simp [hC.ne', hKda.ne']
    refine ⟨hddG C1 hC1, ?_, ?_⟩
    · rw [hddG C1 hC1, hddG C2 hC2]
    · unfold relBindingFreeEnergy bindingFreeEnergy pActivity
      field_simp [hlog10_pos.ne']
      ring
  · refine ⟨fun _ _ _ _ _ => by ring, ?_⟩
    intro k hk G
    unfold cycleClosureSum
    rw [Finset.sum_sub_distrib]
    have hbij : Function.Bijective (fun i : Fin k => (⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      have hval : (a.val + 1) % k = (b.val + 1) % k := congrArg Fin.val hab
      have hmod : a.val + 1 ≡ b.val + 1 [MOD k] := hval
      have hsub : a.val ≡ b.val [MOD k] := Nat.ModEq.add_right_cancel' 1 hmod
      exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hsub)
    have hsum_eq : ∑ i : Fin k, G ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ = ∑ i : Fin k, G i :=
      Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
    rw [hsum_eq, sub_self]
  · obtain ⟨hl10_lo, hl10_hi⟩ := log_ten_bounds
    dsimp only
    have hR : gasConstKcal = (198720425864083 : ℝ) / 100000000000000000 := rfl
    have h298_lo : (136 : ℝ) / 100 < gasConstKcal * ((29815 : ℝ) / 100) * Real.log 10 := by
      rw [hR]; nlinarith
    have h298_hi_tight : gasConstKcal * ((29815 : ℝ) / 100) * Real.log 10 < (1369 : ℝ) / 1000 := by
      rw [hR]; nlinarith
    have h298_hi : gasConstKcal * ((29815 : ℝ) / 100) * Real.log 10 < (137 : ℝ) / 100 := by
      linarith
    have h310_hi : gasConstKcal * (310 : ℝ) * Real.log 10 < (143 : ℝ) / 100 := by
      rw [hR]; nlinarith
    refine ⟨h298_lo, h298_hi, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · intro T hT
      have hprod_hi : gasConstKcal * Real.log 10 < (46 : ℝ) / 10000 := by
        rw [hR]; nlinarith
      have hprod_pos : 0 < gasConstKcal * Real.log 10 := by rw [hR]; positivity
      have hT_eq : T * (gasConstKcal * Real.log 10) = (16 : ℝ) / 11 := by linarith
      nlinarith

/-! ### Suite 3: Cheng-Prusoff Equation (Eq. 3, `FD5`-`FD6`) & Kinetic Regime Discrepancies -/

/-- **Theorem 3 (`Cheng-Prusoff Invariance & Kinetic Discrepancies`)**:
    1. At `[S] = K_m`, `K_i = (1/2) IC_50` and `DeltaG(K_i) - DeltaG(IC_50) = -k_B T ln 2 < 0`.
    2. Under matched competitive assay conditions (`[S]_a/K_{m,a} = [S]_b/K_{m,b}`), `FD6` holds
       with **exact equality**: `DeltaDeltaG(K_{i,a}, K_{i,b}) = k_B T ln(IC_{50,b} / IC_{50,a})`.
    3. Under mismatched substrate ratios (`alpha_a != alpha_b`), the exact error is
       `k_B T ln((1 + alpha_a)/(1 + alpha_b)) != 0`.
    4. Exact mixed / noncompetitive / uncompetitive Cheng-Prusoff kinetics:
       noncompetitive (`gamma = 1`) has zero `[S]/K_m` shift (`IC_50 = K_i`);
       mixed (`gamma > 0, alpha > 0`) satisfies `mixedIC50 < competitiveIC50`;
       different modes (`gamma_a != gamma_b`) in the same assay (`alpha > 0`) produce nonzero
       exact discrepancy `k_B T ln((gamma_a * (gamma_b + alpha)) / (gamma_b * (gamma_a + alpha)))`.
    5. Tight-binding Morrison regime (`E_T > 0`): apparent `IC_50` ratio is strictly compressed
       between `1` and `K_{i,b} / K_{i,a}` whenever `0 < K_{i,a} < K_{i,b}`. -/
theorem solution_cheng_prusoff_invariance_and_kinetic_discrepancy :
    -- (1) [S] = K_m halving and -k_B T ln 2 offset
    (∀ kBT C0 IC50 Km : ℝ, 0 < kBT → 0 < C0 → 0 < IC50 → 0 < Km →
      chengPrusoffKi IC50 Km Km = IC50 / 2 ∧
      bindingFreeEnergy kBT C0 (chengPrusoffKi IC50 Km Km) - bindingFreeEnergy kBT C0 IC50 =
        -kBT * Real.log 2 ∧
      -kBT * Real.log 2 < 0) ∧
    -- (2) Exact DeltaDeltaG invariance under matched competitive assays
    (∀ kBT C0 IC50a IC50b Sa Kma Sb Kmb : ℝ,
      0 < kBT → 0 < C0 → 0 < IC50a → 0 < IC50b → 0 ≤ Sa → 0 < Kma → 0 ≤ Sb → 0 < Kmb →
      Sa / Kma = Sb / Kmb →
      relBindingFreeEnergy kBT C0 (chengPrusoffKi IC50a Sa Kma) (chengPrusoffKi IC50b Sb Kmb) =
        ddGFromIC50 kBT IC50a IC50b) ∧
    -- (3) Exact discrepancy under mismatched substrate ratios
    (∀ kBT C0 IC50a IC50b Sa Kma Sb Kmb : ℝ,
      0 < kBT → 0 < C0 → 0 < IC50a → 0 < IC50b → 0 ≤ Sa → 0 < Kma → 0 ≤ Sb → 0 < Kmb →
      relBindingFreeEnergy kBT C0 (chengPrusoffKi IC50a Sa Kma) (chengPrusoffKi IC50b Sb Kmb) -
        ddGFromIC50 kBT IC50a IC50b =
        kBT * Real.log ((1 + Sa / Kma) / (1 + Sb / Kmb)) ∧
      (Sa / Kma ≠ Sb / Kmb →
        relBindingFreeEnergy kBT C0 (chengPrusoffKi IC50a Sa Kma) (chengPrusoffKi IC50b Sb Kmb) ≠
          ddGFromIC50 kBT IC50a IC50b)) ∧
    -- (4) Mixed / noncompetitive / uncompetitive kinetics & mode-of-action mismatch error
    ((∀ Ki alpha : ℝ, 0 < Ki → 0 ≤ alpha → mixedIC50 Ki 1 alpha = Ki) ∧
     (∀ Ki gamma alpha : ℝ, 0 < Ki → 0 < gamma → 0 < alpha →
       mixedIC50 Ki gamma alpha < competitiveIC50 Ki alpha 1) ∧
     (∀ kBT Kia Kib ga gb alpha : ℝ,
       0 < kBT → 0 < Kia → 0 < Kib → 0 < ga → 0 < gb → 0 < alpha →
       kBT * Real.log (Kib / Kia) -
         ddGFromIC50 kBT (mixedIC50 Kia ga alpha) (mixedIC50 Kib gb alpha) =
         kBT * Real.log ((ga * (gb + alpha)) / (gb * (ga + alpha))) ∧
       (ga ≠ gb →
         kBT * Real.log (Kib / Kia) ≠
           ddGFromIC50 kBT (mixedIC50 Kia ga alpha) (mixedIC50 Kib gb alpha)))) ∧
    -- (5) Tight-binding Morrison compression toward 1
    (∀ Kia Kib alpha ET : ℝ, 0 < Kia → Kia < Kib → 0 ≤ alpha → 0 < ET →
      1 < morrisonIC50 Kib alpha ET / morrisonIC50 Kia alpha ET ∧
      morrisonIC50 Kib alpha ET / morrisonIC50 Kia alpha ET < Kib / Kia) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro kBT C0 IC50 Km hkBT hC0 hIC hKm
    have hhalf : chengPrusoffKi IC50 Km Km = IC50 / 2 := by
      unfold chengPrusoffKi
      rw [div_self hKm.ne']
      ring
    refine ⟨hhalf, ?_, ?_⟩
    · rw [hhalf]
      unfold bindingFreeEnergy
      rw [← mul_sub, ← Real.log_div (div_pos (half_pos hIC) hC0).ne' (div_pos hIC hC0).ne']
      have hrat : (IC50 / 2 / C0) / (IC50 / C0) = (2 : ℝ)⁻¹ := by
        field_simp [hC0.ne', hIC.ne']
      rw [hrat, Real.log_inv]
      ring
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
  · intro kBT C0 IC50a IC50b Sa Kma Sb Kmb hkBT hC0 hIa hIb hSa hKma hSb hKmb hmatch
    have hdena : 0 < 1 + Sa / Kma := by positivity
    have hdenb : 0 < 1 + Sb / Kmb := by positivity
    unfold relBindingFreeEnergy bindingFreeEnergy chengPrusoffKi ddGFromIC50
    rw [← mul_sub,
      ← Real.log_div (div_pos (div_pos hIb hdenb) hC0).ne' (div_pos (div_pos hIa hdena) hC0).ne']
    congr 2
    rw [hmatch]
    field_simp [hC0.ne', hIa.ne', hdenb.ne']
  · intro kBT C0 IC50a IC50b Sa Kma Sb Kmb hkBT hC0 hIa hIb hSa hKma hSb hKmb
    have hdena : 0 < 1 + Sa / Kma := by positivity
    have hdenb : 0 < 1 + Sb / Kmb := by positivity
    have hdiff :
        relBindingFreeEnergy kBT C0 (chengPrusoffKi IC50a Sa Kma) (chengPrusoffKi IC50b Sb Kmb) -
          ddGFromIC50 kBT IC50a IC50b =
          kBT * Real.log ((1 + Sa / Kma) / (1 + Sb / Kmb)) := by
      unfold relBindingFreeEnergy bindingFreeEnergy chengPrusoffKi ddGFromIC50
      rw [← mul_sub, ← mul_sub,
        ← Real.log_div (div_pos (div_pos hIb hdenb) hC0).ne' (div_pos (div_pos hIa hdena) hC0).ne',
        ← Real.log_div (div_pos (div_pos (div_pos hIb hdenb) hC0) (div_pos (div_pos hIa hdena) hC0)).ne'
          (div_pos hIb hIa).ne']
      congr 2
      field_simp [hC0.ne', hIa.ne', hIb.ne', hdena.ne', hdenb.ne']
    refine ⟨hdiff, ?_⟩
    intro hne heq
    rw [heq, sub_self] at hdiff
    have hlog0 : Real.log ((1 + Sa / Kma) / (1 + Sb / Kmb)) = 0 := by
      have := hdiff.symm
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hkBT.ne'
      · exact h
    have hrat1 : (1 + Sa / Kma) / (1 + Sb / Kmb) = 1 := by
      have hexp := congrArg Real.exp hlog0
      rwa [Real.exp_log (div_pos hdena hdenb), Real.exp_zero] at hexp
    have hsum_eq : 1 + Sa / Kma = 1 + Sb / Kmb := (div_eq_one_iff_eq hdenb.ne').mp hrat1
    exact hne (by linarith)
  · refine ⟨?_, ?_, ?_⟩
    · intro Ki alpha _ halpha
      unfold mixedIC50
      have hpos : (1 : ℝ) + alpha ≠ 0 := by linarith
      field_simp [hpos]
    · intro Ki gamma alpha hKi hgamma halpha
      unfold mixedIC50 competitiveIC50
      rw [div_one, div_lt_iff₀ (by linarith)]
      have : 0 < Ki * (1 + alpha) * alpha := by positivity
      nlinarith
    · intro kBT Kia Kib ga gb alpha hkBT hKia hKib hga hgb halpha
      have h1a : 0 < 1 + alpha := by linarith
      have hga_a : 0 < ga + alpha := by linarith
      have hgb_a : 0 < gb + alpha := by linarith
      have hma : 0 < mixedIC50 Kia ga alpha := by unfold mixedIC50; positivity
      have hmb : 0 < mixedIC50 Kib gb alpha := by unfold mixedIC50; positivity
      have hdiff :
          kBT * Real.log (Kib / Kia) -
            ddGFromIC50 kBT (mixedIC50 Kia ga alpha) (mixedIC50 Kib gb alpha) =
            kBT * Real.log ((ga * (gb + alpha)) / (gb * (ga + alpha))) := by
        unfold ddGFromIC50
        rw [← mul_sub, ← Real.log_div (div_pos hKib hKia).ne' (div_pos hmb hma).ne']
        congr 2
        unfold mixedIC50
        field_simp [hKia.ne', hKib.ne', hga.ne', hgb.ne', h1a.ne', hga_a.ne', hgb_a.ne']
      refine ⟨hdiff, ?_⟩
      intro hne heq
      rw [heq, sub_self] at hdiff
      have hlog0 : Real.log ((ga * (gb + alpha)) / (gb * (ga + alpha))) = 0 := by
        rcases mul_eq_zero.mp hdiff.symm with h | h
        · exact absurd h hkBT.ne'
        · exact h
      have hrat1 : (ga * (gb + alpha)) / (gb * (ga + alpha)) = 1 := by
        have hexp := congrArg Real.exp hlog0
        rwa [Real.exp_log (div_pos (mul_pos hga hgb_a) (mul_pos hgb hga_a)), Real.exp_zero] at hexp
      have heq_cross : ga * (gb + alpha) = gb * (ga + alpha) :=
        (div_eq_one_iff_eq (mul_pos hgb hga_a).ne').mp hrat1
      have : (ga - gb) * alpha = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hne (by linarith)
      · exact halpha.ne' h
  · intro Kia Kib alpha ET hKia hlt halpha hET
    have hKib : 0 < Kib := lt_trans hKia hlt
    have hma : 0 < morrisonIC50 Kia alpha ET := by unfold morrisonIC50; positivity
    constructor
    · rw [one_lt_div hma]
      unfold morrisonIC50
      nlinarith
    · rw [div_lt_div_iff₀ hma hKia]
      unfold morrisonIC50
      nlinarith

/-! ### Suite 4: Correlation Ceiling `R^2_max` (Eq. 4, `FD7`) & Verbatim Erratum 2 -/

/-- **Theorem 4 (`Correlation Ceiling R^2_max, Cauchy-Schwarz Proof & Verbatim Erratum 2`)**:
    1. Finite-sample variance decomposition & universal Cauchy-Schwarz ceiling: for any `n > 0`
       and `y = x + e` with `Cov(x, e) = 0` and any predictor `yhat` with `Cov(yhat, e) = 0`,
       `Var(y) = Var(x) + Var(e)`, `R^2(x, y) = 1 - Var(e)/Var(y)`, and
       `R^2(yhat, y) = R^2(yhat, x) * (1 - Var(e)/Var(y)) <= 1 - Var(e)/Var(y)`.
    2. Trivial mean predictor (`S15`, `P60`): `RMSE(mean(y), y) = sqrt(Var(y))` and `Cov = 0`.
    3. Monotonicity of `R^2_max` in `sigmaAff` and antitonicity in `sigmaErr`, plus exact
       uniform-distribution identity `rMaxSqVerbatim sigmaErr (uniformSD DR) = 1 - 12 sigmaErr^2 / DR^2`.
    4. Exact difference error propagation (`M18`): `Var(e2 - e1) = Var(e1) + Var(e2) - 2 Cov(e1, e2)`,
       reducing to `Var(e1) + Var(e2)` when uncorrelated (and `sqrt(2) * sigma` for equal noise).
    5. **Verbatim Erratum 2**: Unclamped Eq. (4) goes strictly negative whenever `sigmaErr > sigmaAff > 0`
       (impossible for `r^2 >= 0` and below the mean predictor's `0`), underestimates the true-SD
       ceiling `1/(1 + u)` by `u^2/(1 + u) > 0`, and evaluates to `-6.68 < -6` on Table 1's `BACE_P2`
       and `< -0.70` on Table 1's `Thrombin`. -/
theorem solution_correlation_ceiling_cauchy_schwarz_and_erratum2 :
    -- (1) Finite-sample variance decomposition & universal Cauchy-Schwarz ceiling
    (∀ (n : ℕ), 0 < n → ∀ (x e yhat : Fin n → ℝ),
      let y : Fin n → ℝ := fun i => x i + e i
      sampleCov x e = 0 → sampleCov yhat e = 0 →
      0 < sampleVar x → 0 < sampleVar yhat →
      sampleVar y = sampleVar x + sampleVar e ∧
      0 < sampleVar y ∧
      pearsonRSq x y = 1 - sampleVar e / sampleVar y ∧
      pearsonRSq yhat y = pearsonRSq yhat x * (1 - sampleVar e / sampleVar y) ∧
      pearsonRSq yhat y ≤ 1 - sampleVar e / sampleVar y) ∧
    -- (2) Trivial mean predictor (S15, P60)
    (∀ (n : ℕ), 0 < n → ∀ (y : Fin n → ℝ),
      let ybar : Fin n → ℝ := fun _ => sampleMean y
      rmse ybar y = Real.sqrt (sampleVar y) ∧ sampleCov ybar y = 0) ∧
    -- (3) Monotonicity of Eq. (4) & uniform-distribution formula
    ((∀ e1 e2 a1 a2 : ℝ, 0 < e1 → e1 < e2 → 0 < a1 → a1 < a2 →
      rMaxSqVerbatim e1 a1 < rMaxSqVerbatim e1 a2 ∧
      rMaxSqVerbatim e2 a1 < rMaxSqVerbatim e1 a1) ∧
     (∀ sigmaErr DR : ℝ, DR ≠ 0 →
      rMaxSqVerbatim sigmaErr (uniformSD DR) = 1 - 12 * sigmaErr ^ 2 / DR ^ 2)) ∧
    -- (4) Exact difference error propagation (M18, S13)
    (∀ (n : ℕ), 0 < n → ∀ (e1 e2 : Fin n → ℝ),
      sampleVar (fun i => e2 i - e1 i) = sampleVar e1 + sampleVar e2 - 2 * sampleCov e1 e2 ∧
      (sampleCov e1 e2 = 0 →
        Real.sqrt (sampleVar (fun i => e2 i - e1 i)) =
          diffErrorIndependent (Real.sqrt (sampleVar e1)) (Real.sqrt (sampleVar e2)))) ∧
    -- (5) Verbatim Erratum 2: negative-ceiling breakdown, true-SD gap, Table 1 witnesses
    ((∀ sigmaErr sigmaAff : ℝ, 0 < sigmaAff → sigmaAff < sigmaErr →
      rMaxSqVerbatim sigmaErr sigmaAff < 0 ∧ rMaxSqClamped sigmaErr sigmaAff = 0) ∧
     (∀ (n : ℕ) (x y : Fin n → ℝ), 0 ≤ pearsonRSq x y) ∧
     (∀ sigmaErr sigmaTrue : ℝ, 0 < sigmaErr → 0 < sigmaTrue →
      let u := (sigmaErr / sigmaTrue) ^ 2
      rMaxSqFromTrueSD sigmaErr sigmaTrue - rMaxSqVerbatim sigmaErr sigmaTrue = u ^ 2 / (1 + u) ∧
      0 < u ^ 2 / (1 + u)) ∧
     rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD witnessBACEP2.dynamicRange) = -(167 : ℝ) / 25 ∧
     rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD witnessThrombin.dynamicRange) < -(7 : ℝ) / 10) := by
  -- Helper: centered sum of (x + e) splits additively
  have hmean_add : ∀ {n : ℕ} (a b : Fin n → ℝ),
      sampleMean (fun i => a i + b i) = sampleMean a + sampleMean b := by
    intro n a b
    unfold sampleMean
    rw [Finset.sum_add_distrib, add_div]
  have hmean_sub : ∀ {n : ℕ} (a b : Fin n → ℝ),
      sampleMean (fun i => a i - b i) = sampleMean a - sampleMean b := by
    intro n a b
    unfold sampleMean
    rw [Finset.sum_sub_distrib, sub_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Variance decomposition & Cauchy-Schwarz ceiling
    intro n _ x e yhat
    dsimp only
    intro hcov_xe hcov_ye hVx hVyhat
    have hcov_add : ∀ z : Fin n → ℝ,
        sampleCov z (fun i => x i + e i) = sampleCov z x + sampleCov z e := by
      intro z
      unfold sampleCov sumCenteredProd
      rw [hmean_add]
      have hterm : ∀ i : Fin n,
          (z i - sampleMean z) * (x i + e i - (sampleMean x + sampleMean e)) =
            (z i - sampleMean z) * (x i - sampleMean x) +
              (z i - sampleMean z) * (e i - sampleMean e) := fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, add_div]
    have hcov_comm : ∀ a b : Fin n → ℝ, sampleCov a b = sampleCov b a := by
      intro a b
      unfold sampleCov sumCenteredProd
      congr 1
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hVy : sampleVar (fun i => x i + e i) = sampleVar x + sampleVar e := by
      change sampleCov (fun i => x i + e i) (fun i => x i + e i) = sampleVar x + sampleVar e
      rw [hcov_add, hcov_comm (fun i => x i + e i) x, hcov_add,
        hcov_comm (fun i => x i + e i) e, hcov_add, hcov_comm e x, hcov_xe]
      change sampleVar x + 0 + (0 + sampleVar e) = sampleVar x + sampleVar e
      ring
    have hVe_nn : 0 ≤ sampleVar e := sampleVar_nonneg e
    have hVy_pos : 0 < sampleVar (fun i => x i + e i) := by linarith
    have hratio : sampleVar x / sampleVar (fun i => x i + e i) =
        1 - sampleVar e / sampleVar (fun i => x i + e i) := by
      rw [hVy]
      have hne : sampleVar x + sampleVar e ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hcov_xy : sampleCov x (fun i => x i + e i) = sampleVar x := by
      rw [hcov_add, hcov_xe, add_zero]; rfl
    have hcov_yhaty : sampleCov yhat (fun i => x i + e i) = sampleCov yhat x := by
      rw [hcov_add, hcov_ye, add_zero]
    have hR2_xy : pearsonRSq x (fun i => x i + e i) =
        1 - sampleVar e / sampleVar (fun i => x i + e i) := by
      unfold pearsonRSq
      rw [hcov_xy, ← hratio]
      field_simp [hVx.ne', hVy_pos.ne']
    have hR2_prod : pearsonRSq yhat (fun i => x i + e i) =
        pearsonRSq yhat x * (1 - sampleVar e / sampleVar (fun i => x i + e i)) := by
      unfold pearsonRSq
      rw [hcov_yhaty, ← hratio]
      field_simp [hVx.ne', hVyhat.ne', hVy_pos.ne']
    have hR2_cs : pearsonRSq yhat x ≤ 1 := by
      unfold pearsonRSq sampleCov sampleVar sumCenteredProd
      have hcs := cauchy_schwarz_fin (fun i => yhat i - sampleMean yhat) (fun i => x i - sampleMean x)
      have hden_pos : 0 < ((∑ i : Fin n, (yhat i - sampleMean yhat) * (yhat i - sampleMean yhat)) / (n : ℝ)) *
          ((∑ i : Fin n, (x i - sampleMean x) * (x i - sampleMean x)) / (n : ℝ)) :=
        mul_pos hVyhat hVx
      rw [div_le_one hden_pos]
      have hsq : ∀ u : Fin n → ℝ,
          ∑ i : Fin n, u i * u i = ∑ i : Fin n, u i ^ 2 := fun u =>
        Finset.sum_congr rfl (fun i _ => (sq (u i)).symm)
      rw [hsq, hsq]
      rw [div_pow, div_mul_div_comm, ← sq (n : ℝ)]
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    have hceil_nn : 0 ≤ 1 - sampleVar e / sampleVar (fun i => x i + e i) := by
      rw [← hratio]; exact div_nonneg (le_of_lt hVx) (le_of_lt hVy_pos)
    refine ⟨hVy, hVy_pos, hR2_xy, hR2_prod, ?_⟩
    rw [hR2_prod]
    nlinarith
  · -- (2) Trivial mean predictor
    intro n hn y
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hmean_const : sampleMean (fun _ : Fin n => sampleMean y) = sampleMean y := by
      unfold sampleMean
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR]
    constructor
    · unfold rmse sampleVar sumCenteredProd
      congr 2
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    · unfold sampleCov sumCenteredProd
      rw [hmean_const]
      simp
  · -- (3) Monotonicity & uniform formula
    refine ⟨?_, ?_⟩
    · intro e1 e2 a1 a2 he1 he12 ha1 ha12
      have ha2 : 0 < a2 := lt_trans ha1 ha12
      constructor
      · unfold rMaxSqVerbatim
        have hlt : e1 / a2 < e1 / a1 := div_lt_div_of_pos_left he1 ha1 ha12
        have hsq : (e1 / a2) ^ 2 < (e1 / a1) ^ 2 := by nlinarith [div_pos he1 ha2]
        linarith
      · unfold rMaxSqVerbatim
        have hlt : e1 / a1 < e2 / a1 := div_lt_div_of_pos_right he12 ha1
        have hsq : (e1 / a1) ^ 2 < (e2 / a1) ^ 2 := by nlinarith [div_pos he1 ha1]
        linarith
    · intro sigmaErr DR hDR
      unfold rMaxSqVerbatim uniformSD
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      ring
  · -- (4) Difference error propagation (M18)
    intro n _ e1 e2
    have hvar_sub : sampleVar (fun i => e2 i - e1 i) =
        sampleVar e1 + sampleVar e2 - 2 * sampleCov e1 e2 := by
      unfold sampleVar sampleCov sumCenteredProd
      rw [hmean_sub]
      have hterm : ∀ i : Fin n,
          (e2 i - e1 i - (sampleMean e2 - sampleMean e1)) *
            (e2 i - e1 i - (sampleMean e2 - sampleMean e1)) =
          (e1 i - sampleMean e1) * (e1 i - sampleMean e1) +
            (e2 i - sampleMean e2) * (e2 i - sampleMean e2) -
            2 * ((e1 i - sampleMean e1) * (e2 i - sampleMean e2)) := fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    refine ⟨hvar_sub, ?_⟩
    intro hcov0
    rw [hvar_sub, hcov0, mul_zero, sub_zero]
    unfold diffErrorIndependent
    rw [Real.sq_sqrt (sampleVar_nonneg e1), Real.sq_sqrt (sampleVar_nonneg e2)]
  · -- (5) Verbatim Erratum 2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sigmaErr sigmaAff ha hlt
      have h1 : 1 < sigmaErr / sigmaAff := (one_lt_div ha).mpr hlt
      have hneg : rMaxSqVerbatim sigmaErr sigmaAff < 0 := by
        unfold rMaxSqVerbatim
        nlinarith
      exact ⟨hneg, max_eq_left (le_of_lt hneg)⟩
    · intro n x y
      unfold pearsonRSq
      exact div_nonneg (sq_nonneg _) (mul_nonneg (sampleVar_nonneg x) (sampleVar_nonneg y))
    · intro sigmaErr sigmaTrue he ht
      dsimp only
      have hden : 0 < sigmaTrue ^ 2 + sigmaErr ^ 2 := by positivity
      have hu_pos : 0 < (sigmaErr / sigmaTrue) ^ 2 := by positivity
      have h1u : 0 < 1 + (sigmaErr / sigmaTrue) ^ 2 := by linarith
      constructor
      · unfold rMaxSqFromTrueSD rMaxSqVerbatim
        field_simp [ht.ne', hden.ne', h1u.ne']
        ring
      · positivity
    · unfold rMaxSqVerbatim uniformSD witnessBACEP2
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    · unfold rMaxSqVerbatim uniformSD witnessThrombin
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num

/-! ### Suite 5: Alchemical Hamiltonian (Eq. 5, `FD8`), TI, Gibbs-Bogoliubov, Zwanzig & Erratum 3 -/

/-- **Theorem 5 (`Alchemical Coupling, TI, Gibbs-Bogoliubov Concavity, Zwanzig & Verbatim Erratum 3`)**:
    1. Endpoint recovery `H(0) = H_0`, `H(1) = H_1`, strict positivity of `Z(lambda)` and `p_lambda`,
       normalization `sum_i p_lambda(i) = 1`, and nonnegativity `Var_lambda(A) >= 0`.
    2. Exact Thermodynamic Integration (TI) derivative `dF/dlambda = <H_1 - H_0>_lambda`.
    3. Exact fluctuation-dissipation second derivative `d<DeltaH>_lambda/dlambda = -beta Var_lambda(DeltaH)`.
    4. Exact global concavity of `F(lambda)` on `ℝ`: `F((1-t) l1 + t l2) >= (1-t) F(l1) + t F(l2)`.
    5. Exact Zwanzig (1954) FEP identity `zwanzigDeltaF = F(1) - F(0)`, two-sided Gibbs-Bogoliubov
       inequality `<DeltaH>_1 <= F(1) - F(0) <= <DeltaH>_0`, and strict Jensen bias on
       `witnessAlchemical2State`.
    6. **Verbatim Erratum 3 (Eq. 5 vector-`lambda` mismatch)**: for `m >= 2` components with
       `lamVec j1 != lamVec j2` and `H0 != H1`, `verbatimVecHamiltonian` has unequal coordinates
       (not a well-defined scalar energy), whereas `decomposedHamiltonian` is scalar-valued with
       exact partial derivative `U1 k - U0 k`. -/
theorem solution_alchemical_hamiltonian_ti_bogoliubov_zwanzig_and_erratum3 :
    -- (1) Endpoints, positivity, normalization, variance nonnegativity
    (∀ (N : ℕ) (sys : AlchemicalSystem N) (lam : ℝ) (A : Fin N → ℝ),
      linearHamiltonian sys 0 = sys.H0 ∧
      linearHamiltonian sys 1 = sys.H1 ∧
      0 < partitionZ sys lam ∧
      (∀ i : Fin N, 0 < boltzmannProb sys lam i) ∧
      (∑ i : Fin N, boltzmannProb sys lam i = 1) ∧
      0 ≤ ensembleVar sys lam A) ∧
    -- (2) Exact Thermodynamic Integration first derivative
    (∀ (N : ℕ) (sys : AlchemicalSystem N) (lam : ℝ),
      HasDerivAt (freeEnergyF sys) (ensembleMean sys lam (deltaH sys)) lam) ∧
    -- (3) Exact second derivative: d<DeltaH>_lam / dlam = -beta * Var_lam(DeltaH)
    (∀ (N : ℕ) (sys : AlchemicalSystem N) (lam : ℝ),
      HasDerivAt (fun l => ensembleMean sys l (deltaH sys))
        (-sys.beta * ensembleVar sys lam (deltaH sys)) lam) ∧
    -- (4) Exact global concavity of F(lambda)
    (∀ (N : ℕ) (sys : AlchemicalSystem N) (l1 l2 t : ℝ),
      0 ≤ t → t ≤ 1 →
      (1 - t) * freeEnergyF sys l1 + t * freeEnergyF sys l2 ≤
        freeEnergyF sys ((1 - t) * l1 + t * l2)) ∧
    -- (5) Exact Zwanzig FEP identity, two-sided Gibbs-Bogoliubov bounds & strict Jensen witness
    ((∀ (N : ℕ) (sys : AlchemicalSystem N),
      zwanzigDeltaF sys = freeEnergyF sys 1 - freeEnergyF sys 0 ∧
      ensembleMean sys 1 (deltaH sys) ≤ freeEnergyF sys 1 - freeEnergyF sys 0 ∧
      freeEnergyF sys 1 - freeEnergyF sys 0 ≤ ensembleMean sys 0 (deltaH sys)) ∧
     freeEnergyF witnessAlchemical2State 1 - freeEnergyF witnessAlchemical2State 0 <
       ensembleMean witnessAlchemical2State 0 (deltaH witnessAlchemical2State)) ∧
    -- (6) Verbatim Erratum 3: vector-lambda mismatch vs decomposed scalar repair
    ((∀ (m : ℕ) (H0 H1 : ℝ) (lamVec : Fin m → ℝ) (j1 j2 : Fin m),
      H0 ≠ H1 → lamVec j1 ≠ lamVec j2 →
      verbatimVecHamiltonian H0 H1 lamVec j1 ≠ verbatimVecHamiltonian H0 H1 lamVec j2) ∧
     (∀ (m : ℕ) (Henv : ℝ) (U0 U1 lamVec : Fin m → ℝ) (k : Fin m) (t : ℝ),
      HasDerivAt (fun s => decomposedHamiltonian Henv U0 U1 (Function.update lamVec k s))
        (U1 k - U0 k) t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Basic properties
    intro N sys lam A
    refine ⟨?_, ?_, partitionZ_pos sys lam, boltzmannProb_pos sys lam,
      boltzmannProb_sum_one sys lam, ?_⟩
    · funext i; unfold linearHamiltonian; ring
    · funext i; unfold linearHamiltonian; ring
    · unfold ensembleVar ensembleMean
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (boltzmannProb_pos sys lam i)) (sq_nonneg _))
  · -- (2) Exact TI derivative dF/dlam = <DeltaH>_lam
    intro N sys lam
    have hZ := hasDerivAt_partitionZ sys lam
    have hZpos := partitionZ_pos sys lam
    have hlog := hZ.log hZpos.ne'
    have hF := hlog.const_mul (-(1 / sys.beta))
    have hval :
        -(1 / sys.beta) *
          ((-sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i) /
            partitionZ sys lam) =
        ensembleMean sys lam (deltaH sys) := by
      unfold ensembleMean boltzmannProb
      have hsum_div :
          ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) / partitionZ sys lam * deltaH sys i =
          (∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i) /
            partitionZ sys lam := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsum_div]
      have hbeta : sys.beta ≠ 0 := sys.hbeta.ne'
      field_simp [hbeta, hZpos.ne']
    rw [hval] at hF
    exact hF
  · -- (3) Exact second derivative d<DeltaH>_lam / dlam = -beta * Var_lam(DeltaH)
    intro N sys lam
    let S : ℝ → ℝ := fun l =>
      ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys l i) * deltaH sys i
    have hS : HasDerivAt S
        (-sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2)
        lam := by
      have hterm : ∀ i : Fin N,
          HasDerivAt (fun l => Real.exp (-sys.beta * linearHamiltonian sys l i) * deltaH sys i)
            (-sys.beta * (Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2)) lam := by
        intro i
        have hexp := ((Real.hasDerivAt_exp (-sys.beta * linearHamiltonian sys lam i)).comp lam
          ((hasDerivAt_linearHamiltonian sys lam i).const_mul (-sys.beta))).mul_const (deltaH sys i)
        have hval : Real.exp (-sys.beta * linearHamiltonian sys lam i) * (-sys.beta * deltaH sys i) * deltaH sys i =
            -sys.beta * (Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2) := by ring
        rwa [hval] at hexp
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
      have hval : ∑ i : Fin N, -sys.beta * (Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2) =
          -sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2 := by
        rw [Finset.mul_sum]
      rw [hval] at hsum
      exact hsum
    have hZ := hasDerivAt_partitionZ sys lam
    have hZpos := partitionZ_pos sys lam
    have hdiv := hS.fun_div hZ hZpos.ne'
    have hfun_eq : (fun l => ensembleMean sys l (deltaH sys)) = fun l => S l / partitionZ sys l := by
      funext l
      unfold ensembleMean boltzmannProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hvar_expand : ensembleVar sys lam (deltaH sys) =
        ensembleMean sys lam (fun i => (deltaH sys i) ^ 2) - (ensembleMean sys lam (deltaH sys)) ^ 2 := by
      unfold ensembleVar ensembleMean
      have hterm : ∀ i : Fin N,
          boltzmannProb sys lam i * (deltaH sys i - ∑ j : Fin N, boltzmannProb sys lam j * deltaH sys j) ^ 2 =
          boltzmannProb sys lam i * (deltaH sys i) ^ 2 -
            2 * (∑ j : Fin N, boltzmannProb sys lam j * deltaH sys j) *
              (boltzmannProb sys lam i * deltaH sys i) +
            boltzmannProb sys lam i * (∑ j : Fin N, boltzmannProb sys lam j * deltaH sys j) ^ 2 :=
        fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        boltzmannProb_sum_one sys lam]
      ring
    have hm1 : ensembleMean sys lam (deltaH sys) = S lam / partitionZ sys lam := by
      unfold ensembleMean boltzmannProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hm2 : ensembleMean sys lam (fun i => (deltaH sys i) ^ 2) =
        (∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2) /
          partitionZ sys lam := by
      unfold ensembleMean boltzmannProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hval :
        ((-sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * (deltaH sys i) ^ 2) *
            partitionZ sys lam -
          S lam * (-sys.beta * ∑ i : Fin N, Real.exp (-sys.beta * linearHamiltonian sys lam i) * deltaH sys i)) /
          partitionZ sys lam ^ 2 =
        -sys.beta * ensembleVar sys lam (deltaH sys) := by
      rw [hvar_expand, hm1, hm2]
      dsimp only [S]
      field_simp [hZpos.ne']
      ring
    rw [hfun_eq]
    rwa [hval] at hdiv
  · -- (4) Global concavity of F(lambda) via weighted AM-GM
    intro N sys l1 l2 t ht0 ht1
    have hZ1 := partitionZ_pos sys l1
    have hZ2 := partitionZ_pos sys l2
    have hZt := partitionZ_pos sys ((1 - t) * l1 + t * l2)
    have hterm_le : ∀ i : Fin N,
        Real.exp (-sys.beta * linearHamiltonian sys ((1 - t) * l1 + t * l2) i) /
          (partitionZ sys l1 ^ (1 - t) * partitionZ sys l2 ^ t) ≤
        (1 - t) * boltzmannProb sys l1 i + t * boltzmannProb sys l2 i := by
      intro i
      have hH_aff : linearHamiltonian sys ((1 - t) * l1 + t * l2) i =
          (1 - t) * linearHamiltonian sys l1 i + t * linearHamiltonian sys l2 i := by
        unfold linearHamiltonian; ring
      have hlhs :
          Real.exp (-sys.beta * linearHamiltonian sys ((1 - t) * l1 + t * l2) i) /
            (partitionZ sys l1 ^ (1 - t) * partitionZ sys l2 ^ t) =
          (boltzmannProb sys l1 i) ^ (1 - t) * (boltzmannProb sys l2 i) ^ t := by
        unfold boltzmannProb
        rw [Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt hZ1),
          Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt hZ2),
          div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hH_aff]
        congr 2
        ring
      rw [hlhs]
      exact weighted_am_gm (boltzmannProb_pos sys l1 i) (boltzmannProb_pos sys l2 i) ht0 ht1
    have hsum_le : partitionZ sys ((1 - t) * l1 + t * l2) /
        (partitionZ sys l1 ^ (1 - t) * partitionZ sys l2 ^ t) ≤ 1 := by
      unfold partitionZ
      rw [Finset.sum_div]
      calc
        ∑ i : Fin N,
            Real.exp (-sys.beta * linearHamiltonian sys ((1 - t) * l1 + t * l2) i) /
              (partitionZ sys l1 ^ (1 - t) * partitionZ sys l2 ^ t)
            ≤ ∑ i : Fin N, ((1 - t) * boltzmannProb sys l1 i + t * boltzmannProb sys l2 i) :=
          Finset.sum_le_sum (fun i _ => hterm_le i)
        _ = (1 - t) * (∑ i : Fin N, boltzmannProb sys l1 i) +
              t * (∑ i : Fin N, boltzmannProb sys l2 i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by
          rw [boltzmannProb_sum_one sys l1, boltzmannProb_sum_one sys l2]; ring
    have hZ_le : partitionZ sys ((1 - t) * l1 + t * l2) ≤
        partitionZ sys l1 ^ (1 - t) * partitionZ sys l2 ^ t := by
      have hden : 0 < partitionZ sys l1 ^ (1 - t) * partitionZ sys l2 ^ t := by positivity
      exact (div_le_one hden).mp hsum_le
    have hlog_le := Real.log_le_log hZt hZ_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hZ1 _).ne' (Real.rpow_pos_of_pos hZ2 _).ne',
      Real.log_rpow hZ1, Real.log_rpow hZ2] at hlog_le
    unfold freeEnergyF
    have hinv : 0 < 1 / sys.beta := one_div_pos.mpr sys.hbeta
    nlinarith
  · -- (5) Zwanzig identity, Gibbs-Bogoliubov two-sided inequality & strict Jensen witness
    refine ⟨?_, ?_⟩
    · intro N sys
      have hZ0 := partitionZ_pos sys 0
      have hZ1 := partitionZ_pos sys 1
      have hzw_inner : ensembleMean sys 0 (fun i => Real.exp (-sys.beta * deltaH sys i)) =
          partitionZ sys 1 / partitionZ sys 0 := by
        unfold ensembleMean boltzmannProb partitionZ
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        unfold linearHamiltonian deltaH
        ring
      have hzw : zwanzigDeltaF sys = freeEnergyF sys 1 - freeEnergyF sys 0 := by
        unfold zwanzigDeltaF freeEnergyF
        rw [hzw_inner, Real.log_div hZ1.ne' hZ0.ne']
        ring
      -- Upper Gibbs-Bogoliubov: F(1) - F(0) <= <DeltaH>_0
      have hupper : freeEnergyF sys 1 - freeEnergyF sys 0 ≤ ensembleMean sys 0 (deltaH sys) := by
        set mu0 := ensembleMean sys 0 (deltaH sys)
        have hstep : ∀ i : Fin N,
            boltzmannProb sys 0 i * (1 - sys.beta * (deltaH sys i - mu0)) ≤
              boltzmannProb sys 0 i * Real.exp (-sys.beta * (deltaH sys i - mu0)) := by
          intro i
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (boltzmannProb_pos sys 0 i))
          linarith [Real.add_one_le_exp (-sys.beta * (deltaH sys i - mu0))]
        have hsum : 1 ≤ ∑ i : Fin N, boltzmannProb sys 0 i * Real.exp (-sys.beta * (deltaH sys i - mu0)) := by
          calc
            (1 : ℝ) = ∑ i : Fin N, boltzmannProb sys 0 i * (1 - sys.beta * (deltaH sys i - mu0)) := by
              have hterm : ∀ i : Fin N,
                  boltzmannProb sys 0 i * (1 - sys.beta * (deltaH sys i - mu0)) =
                  boltzmannProb sys 0 i - sys.beta * (boltzmannProb sys 0 i * deltaH sys i) +
                    sys.beta * mu0 * boltzmannProb sys 0 i := fun i => by ring
              simp_rw [hterm]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                boltzmannProb_sum_one sys 0]
              have hmu : ∑ i : Fin N, boltzmannProb sys 0 i * deltaH sys i = mu0 := rfl
              rw [hmu]; ring
            _ ≤ _ := Finset.sum_le_sum (fun i _ => hstep i)
        have hfact : ∑ i : Fin N, boltzmannProb sys 0 i * Real.exp (-sys.beta * (deltaH sys i - mu0)) =
            Real.exp (sys.beta * mu0) * (partitionZ sys 1 / partitionZ sys 0) := by
          rw [← hzw_inner]
          unfold ensembleMean
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have : Real.exp (-sys.beta * (deltaH sys i - mu0)) =
              Real.exp (sys.beta * mu0) * Real.exp (-sys.beta * deltaH sys i) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        rw [hfact] at hsum
        have hlog := Real.log_le_log (by norm_num) hsum
        rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' (div_pos hZ1 hZ0).ne',
          Real.log_exp, Real.log_div hZ1.ne' hZ0.ne'] at hlog
        unfold freeEnergyF
        have hinv : 0 < 1 / sys.beta := one_div_pos.mpr sys.hbeta
        have : -(Real.log (partitionZ sys 1) - Real.log (partitionZ sys 0)) ≤ sys.beta * mu0 := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hinv)
        have hcancel : (1 / sys.beta) * (sys.beta * mu0) = mu0 := by field_simp [sys.hbeta.ne']
        linarith
      -- Lower Gibbs-Bogoliubov: <DeltaH>_1 <= F(1) - F(0)
      have hlower : ensembleMean sys 1 (deltaH sys) ≤ freeEnergyF sys 1 - freeEnergyF sys 0 := by
        set mu1 := ensembleMean sys 1 (deltaH sys)
        have hstep : ∀ i : Fin N,
            boltzmannProb sys 1 i * (1 + sys.beta * (deltaH sys i - mu1)) ≤
              boltzmannProb sys 1 i * Real.exp (sys.beta * (deltaH sys i - mu1)) := by
          intro i
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (boltzmannProb_pos sys 1 i))
          linarith [Real.add_one_le_exp (sys.beta * (deltaH sys i - mu1))]
        have hsum : 1 ≤ ∑ i : Fin N, boltzmannProb sys 1 i * Real.exp (sys.beta * (deltaH sys i - mu1)) := by
          calc
            (1 : ℝ) = ∑ i : Fin N, boltzmannProb sys 1 i * (1 + sys.beta * (deltaH sys i - mu1)) := by
              have hterm : ∀ i : Fin N,
                  boltzmannProb sys 1 i * (1 + sys.beta * (deltaH sys i - mu1)) =
                  boltzmannProb sys 1 i + sys.beta * (boltzmannProb sys 1 i * deltaH sys i) -
                    sys.beta * mu1 * boltzmannProb sys 1 i := fun i => by ring
              simp_rw [hterm]
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                boltzmannProb_sum_one sys 1]
              have hmu : ∑ i : Fin N, boltzmannProb sys 1 i * deltaH sys i = mu1 := rfl
              rw [hmu]; ring
            _ ≤ _ := Finset.sum_le_sum (fun i _ => hstep i)
        have hfact : ∑ i : Fin N, boltzmannProb sys 1 i * Real.exp (sys.beta * (deltaH sys i - mu1)) =
            Real.exp (-sys.beta * mu1) * (partitionZ sys 0 / partitionZ sys 1) := by
          unfold boltzmannProb partitionZ
          rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
          congr 2
          unfold linearHamiltonian deltaH
          ring
        rw [hfact] at hsum
        have hlog := Real.log_le_log (by norm_num) hsum
        rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' (div_pos hZ0 hZ1).ne',
          Real.log_exp, Real.log_div hZ0.ne' hZ1.ne'] at hlog
        unfold freeEnergyF
        have hinv : 0 < 1 / sys.beta := one_div_pos.mpr sys.hbeta
        have : sys.beta * mu1 ≤ Real.log (partitionZ sys 0) - Real.log (partitionZ sys 1) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hinv)
        have hcancel : (1 / sys.beta) * (sys.beta * mu1) = mu1 := by field_simp [sys.hbeta.ne']
        linarith
      exact ⟨hzw, hlower, hupper⟩
    · -- Strict Jensen bias on witnessAlchemical2State: H0 = (0, 2), H1 = (3, 1), beta = 1
      -- F(1) - F(0) = -ln((e^-3 + e^-1)/(1 + e^-2)) = -ln(e^-1) = 1!
      -- While <DeltaH>_0 = (1 * 3 + e^-2 * (-1)) / (1 + e^-2) = (3 - e^-2)/(1 + e^-2) > 1 (since 3 - e^-2 > 1 + e^-2 <=> 2 > 2 e^-2 <=> e^2 > 1)!
      have hZ0 : partitionZ witnessAlchemical2State 0 = 1 + Real.exp (-2) := by
        unfold partitionZ linearHamiltonian witnessAlchemical2State
        rw [Fin.sum_univ_two]
        simp
      have hZ1 : partitionZ witnessAlchemical2State 1 = Real.exp (-3) + Real.exp (-1) := by
        unfold partitionZ linearHamiltonian witnessAlchemical2State
        rw [Fin.sum_univ_two]
        simp
      have hratio : (Real.exp (-3) + Real.exp (-1)) / (1 + Real.exp (-2)) = Real.exp (-1) := by
        have he3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by
          rw [← Real.exp_add]; norm_num
        rw [he3]
        have hden : (1 : ℝ) + Real.exp (-2) ≠ 0 := by positivity
        field_simp [hden]
        ring
      have hFdiff : freeEnergyF witnessAlchemical2State 1 - freeEnergyF witnessAlchemical2State 0 = 1 := by
        unfold freeEnergyF
        rw [hZ0, hZ1]
        have hp0 : 0 < 1 + Real.exp (-2) := by positivity
        have hp1 : 0 < Real.exp (-3) + Real.exp (-1) := by positivity
        have hbeta1 : witnessAlchemical2State.beta = 1 := rfl
        rw [hbeta1]
        have hsub : -(1 / (1 : ℝ)) * Real.log (Real.exp (-3) + Real.exp (-1)) -
            -(1 / (1 : ℝ)) * Real.log (1 + Real.exp (-2)) =
            -Real.log ((Real.exp (-3) + Real.exp (-1)) / (1 + Real.exp (-2))) := by
          rw [Real.log_div hp1.ne' hp0.ne']
          ring
        rw [hsub, hratio, Real.log_exp]
        ring
      have hmu0 : ensembleMean witnessAlchemical2State 0 (deltaH witnessAlchemical2State) =
          (3 - Real.exp (-2)) / (1 + Real.exp (-2)) := by
        unfold ensembleMean boltzmannProb deltaH linearHamiltonian
        rw [hZ0, Fin.sum_univ_two]
        simp [witnessAlchemical2State]
        ring
      rw [hFdiff, hmu0, one_lt_div (by positivity)]
      have he2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
  · -- (6) Verbatim Erratum 3
    refine ⟨?_, ?_⟩
    · intro m H0 H1 lamVec j1 j2 hH hlam heq
      unfold verbatimVecHamiltonian at heq
      have hfact : (lamVec j1 - lamVec j2) * (H1 - H0) = 0 := by linarith
      rcases mul_eq_zero.mp hfact with h | h
      · exact hlam (by linarith)
      · exact hH (by linarith)
    · intro m Henv U0 U1 lamVec k t
      have hdecomp :
          (fun s => decomposedHamiltonian Henv U0 U1 (Function.update lamVec k s)) =
          fun s =>
            (Henv + ∑ j ∈ Finset.univ.erase k, ((1 - lamVec j) * U0 j + lamVec j * U1 j)) +
              ((1 - s) * U0 k + s * U1 k) := by
        funext s
        unfold decomposedHamiltonian
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        have hsum : ∑ j ∈ Finset.univ.erase k,
            ((1 - Function.update lamVec k s j) * U0 j + Function.update lamVec k s j * U1 j) =
            ∑ j ∈ Finset.univ.erase k, ((1 - lamVec j) * U0 j + lamVec j * U1 j) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          rw [Function.update_of_ne hne]
        rw [hsum]
        ring
      rw [hdecomp]
      have hd1 := hasDerivAt_const t
        (Henv + ∑ j ∈ Finset.univ.erase k, ((1 - lamVec j) * U0 j + lamVec j * U1 j))
      have hd2 : HasDerivAt (fun s : ℝ => (1 - s) * U0 k + s * U1 k) (U1 k - U0 k) t := by
        have ha : HasDerivAt (fun s : ℝ => (1 - s) * U0 k) ((0 - 1) * U0 k) t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (U0 k)
        have hb : HasDerivAt (fun s : ℝ => s * U1 k) (1 * U1 k) t :=
          (hasDerivAt_id t).mul_const (U1 k)
        have htot := ha.fun_add hb
        have hval : (0 - 1) * U0 k + 1 * U1 k = U1 k - U0 k := by ring
        rwa [hval] at htot
      have htot := hd1.fun_add hd2
      have hval : 0 + (U1 k - U0 k) = U1 k - U0 k := by ring
      rwa [hval] at htot

/-! ### Suite 6: Benchmark Metrics, `2^{N-1}` Sign-Flip Quotient & Paired Bootstrap (Figs. 8 & 13) -/

/-- **Theorem 6 (`Accuracy vs. Correlation Metrics, Sign-Flip Invariance & Paired Variance`)**:
    1. Cauchy-Schwarz MUE–RMSE sandwich: `0 <= MUE <= RMSE <= sqrt(N) * MUE`.
    2. Exact `2^N` sign-flip invariance of `MUE` and `RMSE` under any edge orientation `s_i ∈ {-1, 1}`.
    3. Exact global-negation invariance (`s_i = -1` for all `i`) of Pearson `R^2` and Kendall `tau`,
       justifying the `2^{N-1}` equivalence classes of Sec. S32 & Fig. 13 (`2^{10-1} = 512`).
    4. Explicit 4-edge no-tie `DeltaDeltaG` witness (`x = (4,5,6,7)`, `y = (6,4,7,5)`):
       reversing edges 0 and 1 preserves `MUE = 3/2` and `RMSE = sqrt(5/2)` identically while
       jumping `R^2` from `0` to `14161/15250 > 9/10` and Kendall `tau` from `0` to `1/3`!
    5. Exact paired-difference variance reduction (Fig. 8C-E): `Var(A - B) = Var(A) + Var(B) - 2 Cov(A, B)`,
       strictly less than `Var(A) + Var(B)` whenever `Cov(A, B) > 0`. -/
theorem solution_benchmark_metrics_sign_flip_invariance_and_bounds :
    -- (1) Cauchy-Schwarz MUE-RMSE sandwich
    (∀ (n : ℕ), 0 < n → ∀ (pred exp : Fin n → ℝ),
      0 ≤ mue pred exp ∧
      mue pred exp ≤ rmse pred exp ∧
      rmse pred exp ≤ Real.sqrt (n : ℝ) * mue pred exp) ∧
    -- (2) Exact 2^N sign-flip invariance of MUE and RMSE
    (∀ (n : ℕ) (s pred exp : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      mue (applySignFlip s pred) (applySignFlip s exp) = mue pred exp ∧
      rmse (applySignFlip s pred) (applySignFlip s exp) = rmse pred exp) ∧
    -- (3) Exact global-negation invariance of Pearson R^2 and Kendall tau (2^{N-1} quotient)
    (∀ (n : ℕ) (x y : Fin n → ℝ),
      let neg : Fin n → ℝ := fun _ => -1
      pearsonRSq (applySignFlip neg x) (applySignFlip neg y) = pearsonRSq x y ∧
      kendallTau (applySignFlip neg x) (applySignFlip neg y) = kendallTau x y) ∧
    -- (4) Concrete 4-edge no-tie sign-flip witness (Fig. 13)
    (mue witnessSignFlipY witnessSignFlipX = (3 : ℝ) / 2 ∧
     mue (applySignFlip witnessSignFlipS witnessSignFlipY)
         (applySignFlip witnessSignFlipS witnessSignFlipX) = (3 : ℝ) / 2 ∧
     rmse witnessSignFlipY witnessSignFlipX = Real.sqrt ((5 : ℝ) / 2) ∧
     rmse (applySignFlip witnessSignFlipS witnessSignFlipY)
          (applySignFlip witnessSignFlipS witnessSignFlipX) = Real.sqrt ((5 : ℝ) / 2) ∧
     pearsonRSq witnessSignFlipX witnessSignFlipY = 0 ∧
     kendallTau witnessSignFlipX witnessSignFlipY = 0 ∧
     pearsonRSq (applySignFlip witnessSignFlipS witnessSignFlipX)
                (applySignFlip witnessSignFlipS witnessSignFlipY) = (14161 : ℝ) / 15250 ∧
     (9 : ℝ) / 10 < pearsonRSq (applySignFlip witnessSignFlipS witnessSignFlipX)
                               (applySignFlip witnessSignFlipS witnessSignFlipY) ∧
     kendallTau (applySignFlip witnessSignFlipS witnessSignFlipX)
                (applySignFlip witnessSignFlipS witnessSignFlipY) = (1 : ℝ) / 3) ∧
    -- (5) Paired-difference variance reduction (Fig. 8C-E)
    (∀ (n : ℕ) (a b : Fin n → ℝ),
      sampleVar (fun i => a i - b i) = sampleVar a + sampleVar b - 2 * sampleCov a b ∧
      (0 < sampleCov a b → sampleVar (fun i => a i - b i) < sampleVar a + sampleVar b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) MUE <= RMSE <= sqrt(N) * MUE
    intro n hn pred exp
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmue_nn : 0 ≤ mue pred exp := by
      unfold mue
      exact div_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (le_of_lt hnR)
    have hsum_nn : 0 ≤ ∑ i : Fin n, |pred i - exp i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hsq_nn : 0 ≤ (∑ i : Fin n, (pred i - exp i) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (le_of_lt hnR)
    refine ⟨hmue_nn, ?_, ?_⟩
    · -- MUE <= RMSE by Cauchy-Schwarz on (1, |pred i - exp i|)
      rw [← Real.sqrt_sq hmue_nn]
      apply Real.sqrt_le_sqrt
      unfold mue
      have hcs := cauchy_schwarz_fin (fun _ : Fin n => (1 : ℝ)) (fun i => |pred i - exp i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hnR) hnR]
      nlinarith
    · -- RMSE <= sqrt(n) * MUE via sum a_i^2 <= (sum a_i)^2 for a_i >= 0
      have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) * mue pred exp :=
        mul_nonneg (Real.sqrt_nonneg _) hmue_nn
      rw [← Real.sqrt_sq hrhs_nn]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (le_of_lt hnR)]
      unfold mue
      have hsum_sq : ∑ i : Fin n, (pred i - exp i) ^ 2 ≤
          (∑ i : Fin n, |pred i - exp i|) ^ 2 := by
        have hsq_eq : ∑ i : Fin n, (pred i - exp i) ^ 2 = ∑ i : Fin n, |pred i - exp i| ^ 2 :=
          Finset.sum_congr rfl (fun i _ => (sq_abs _).symm)
        rw [hsq_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ hnR (sq_pos_of_pos hnR)]
      nlinarith
  · -- (2) Exact 2^N sign-flip invariance of MUE and RMSE
    intro n s pred exp hs
    have habs_s : ∀ i, |s i| = 1 := fun i => by
      rcases hs i with h | h <;> simp [h]
    have hsq_s : ∀ i, s i ^ 2 = 1 := fun i => by
      rcases hs i with h | h <;> simp [h]
    constructor
    · unfold mue applySignFlip
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : s i * pred i - s i * exp i = s i * (pred i - exp i) := by ring
      rw [this, abs_mul, habs_s i, one_mul]
    · unfold rmse applySignFlip
      congr 2
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : (s i * pred i - s i * exp i) ^ 2 = s i ^ 2 * (pred i - exp i) ^ 2 := by ring
      rw [this, hsq_s i, one_mul]
  · -- (3) Global-negation invariance of Pearson R^2 and Kendall tau
    intro n x y
    dsimp only
    have hmean_neg : ∀ z : Fin n → ℝ,
        sampleMean (applySignFlip (fun _ => -1) z) = -sampleMean z := by
      intro z
      unfold sampleMean applySignFlip
      simp only [neg_one_mul, Finset.sum_neg_distrib, neg_div]
    have hscp_neg : ∀ a b : Fin n → ℝ,
        sumCenteredProd (applySignFlip (fun _ => -1) a) (applySignFlip (fun _ => -1) b) =
          sumCenteredProd a b := by
      intro a b
      unfold sumCenteredProd
      rw [hmean_neg, hmean_neg]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold applySignFlip
      ring
    constructor
    · unfold pearsonRSq sampleCov sampleVar
      rw [hscp_neg x y, hscp_neg x x, hscp_neg y y]
    · unfold kendallTau
      congr 1
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs with hlt
      · unfold pairSign applySignFlip
        have hprod : ((-1) * x j - (-1) * x i) * ((-1) * y j - (-1) * y i) =
            (x j - x i) * (y j - y i) := by ring
        rw [hprod]
      · rfl
  · -- (4) Concrete 4-edge no-tie witness
    have hX0 : witnessSignFlipX 0 = 4 := rfl
    have hX1 : witnessSignFlipX 1 = 5 := rfl
    have hX2 : witnessSignFlipX 2 = 6 := rfl
    have hX3 : witnessSignFlipX 3 = 7 := rfl
    have hY0 : witnessSignFlipY 0 = 6 := rfl
    have hY1 : witnessSignFlipY 1 = 4 := rfl
    have hY2 : witnessSignFlipY 2 = 7 := rfl
    have hY3 : witnessSignFlipY 3 = 5 := rfl
    have hS0 : witnessSignFlipS 0 = -1 := rfl
    have hS1 : witnessSignFlipS 1 = -1 := rfl
    have hS2 : witnessSignFlipS 2 = 1 := rfl
    have hS3 : witnessSignFlipS 3 = 1 := rfl
    have hmue_orig : mue witnessSignFlipY witnessSignFlipX = (3 : ℝ) / 2 := by
      unfold mue
      rw [Fin.sum_univ_four]
      simp only [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]
      norm_num
    have hrmse_orig : rmse witnessSignFlipY witnessSignFlipX = Real.sqrt ((5 : ℝ) / 2) := by
      unfold rmse
      rw [Fin.sum_univ_four]
      simp only [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]
      congr 1; norm_num
    have hs_valid : ∀ i : Fin 4, witnessSignFlipS i = 1 ∨ witnessSignFlipS i = -1 := by
      intro i
      fin_cases i
      · right; exact hS0
      · right; exact hS1
      · left; exact hS2
      · left; exact hS3
    have hmue_flip : mue (applySignFlip witnessSignFlipS witnessSignFlipY)
        (applySignFlip witnessSignFlipS witnessSignFlipX) = (3 : ℝ) / 2 := by
      have : mue (applySignFlip witnessSignFlipS witnessSignFlipY)
          (applySignFlip witnessSignFlipS witnessSignFlipX) =
          mue witnessSignFlipY witnessSignFlipX := by
        unfold mue applySignFlip
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have habs : |witnessSignFlipS i| = 1 := by
          rcases hs_valid i with h | h <;> simp [h]
        have : witnessSignFlipS i * witnessSignFlipY i - witnessSignFlipS i * witnessSignFlipX i =
            witnessSignFlipS i * (witnessSignFlipY i - witnessSignFlipX i) := by ring
        rw [this, abs_mul, habs, one_mul]
      rw [this, hmue_orig]
    have hrmse_flip : rmse (applySignFlip witnessSignFlipS witnessSignFlipY)
        (applySignFlip witnessSignFlipS witnessSignFlipX) = Real.sqrt ((5 : ℝ) / 2) := by
      have : rmse (applySignFlip witnessSignFlipS witnessSignFlipY)
          (applySignFlip witnessSignFlipS witnessSignFlipX) =
          rmse witnessSignFlipY witnessSignFlipX := by
        unfold rmse applySignFlip
        congr 2
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsq : witnessSignFlipS i ^ 2 = 1 := by
          rcases hs_valid i with h | h <;> simp [h]
        have : (witnessSignFlipS i * witnessSignFlipY i - witnessSignFlipS i * witnessSignFlipX i) ^ 2 =
            witnessSignFlipS i ^ 2 * (witnessSignFlipY i - witnessSignFlipX i) ^ 2 := by ring
        rw [this, hsq, one_mul]
      rw [this, hrmse_orig]
    have hR2_orig : pearsonRSq witnessSignFlipX witnessSignFlipY = 0 := by
      unfold pearsonRSq sampleCov sampleVar sumCenteredProd sampleMean
      simp only [Fin.sum_univ_four, hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]
      norm_num
    have htau_orig : kendallTau witnessSignFlipX witnessSignFlipY = 0 := by
      unfold kendallTau pairSign
      simp only [Fin.sum_univ_four, hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]
      norm_num
    have hR2_flip : pearsonRSq (applySignFlip witnessSignFlipS witnessSignFlipX)
        (applySignFlip witnessSignFlipS witnessSignFlipY) = (14161 : ℝ) / 15250 := by
      unfold pearsonRSq sampleCov sampleVar sumCenteredProd sampleMean applySignFlip
      simp only [Fin.sum_univ_four, hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3, hS0, hS1, hS2, hS3]
      norm_num
    have htau_flip : kendallTau (applySignFlip witnessSignFlipS witnessSignFlipX)
        (applySignFlip witnessSignFlipS witnessSignFlipY) = (1 : ℝ) / 3 := by
      unfold kendallTau pairSign applySignFlip
      simp only [Fin.sum_univ_four, hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3, hS0, hS1, hS2, hS3]
      norm_num
    refine ⟨hmue_orig, hmue_flip, hrmse_orig, hrmse_flip, hR2_orig, htau_orig,
      hR2_flip, by rw [hR2_flip]; norm_num, htau_flip⟩
  · -- (5) Paired-difference variance reduction
    intro n a b
    have hmean_sub : sampleMean (fun i => a i - b i) = sampleMean a - sampleMean b := by
      unfold sampleMean
      rw [Finset.sum_sub_distrib, sub_div]
    have hvar : sampleVar (fun i => a i - b i) = sampleVar a + sampleVar b - 2 * sampleCov a b := by
      unfold sampleVar sampleCov sumCenteredProd
      rw [hmean_sub]
      have hterm : ∀ i : Fin n,
          (a i - b i - (sampleMean a - sampleMean b)) *
            (a i - b i - (sampleMean a - sampleMean b)) =
          (a i - sampleMean a) * (a i - sampleMean a) +
            (b i - sampleMean b) * (b i - sampleMean b) -
            2 * ((a i - sampleMean a) * (b i - sampleMean b)) := fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    exact ⟨hvar, fun hcov => by linarith⟩

/-! ### Suite 7: Concrete OpenFF / Hahn et al. (2022) Benchmark & Table 1 Witnesses -/

/-- **Theorem 7 (`OpenFF Benchmark Thresholds, 10-Fold Dynamic Range & Table 1 Witnesses`)**:
    1. Optimal benchmark (`R^2_max = 0.9`, `sigma_err = 0.64`): `sigma_opt ∈ (2.02, 2.03)`,
       uniform `DR_opt = sigma_opt * sqrt(12) ∈ (7.00, 7.02)` kcal/mol, exact `R^2_max = 9/10`.
    2. Recommended (`DR = 5.0 kcal/mol`) & minimum (`DR = 3.0 kcal/mol`) benchmarks:
       `uniformSD 5 ∈ (1.44, 1.45)` with exact `R^2_max = 803392/1000000` (`∈ (0.80, 0.81)`),
       and `uniformSD 3 ∈ (0.86, 0.87)` with exact `R^2_max = 40848/90000` (`∈ (0.45, 0.46)`).
    3. Drug-discovery 10-fold affinity dynamic range (`1.36 < DeltaDeltaG < 1.37 kcal/mol` at `298.15 K`)
       and `0.5 kcal/mol` experimental noise contrast:
       - `DR = 1.4 kcal/mol` gives `rMaxSqVerbatim 0.5 (uniformSD 1.4) = -26/49 < -1/2 < 0` (`clamped = 0`);
       - `sigma_aff = 1.4 kcal/mol` gives `rMaxSqVerbatim 0.5 1.4 = 171/196 > 0.87`.
    4. Table 1 quality classification (`BACE`, `c-MET`, `SYK` active vs. `BACE_P2`, `Galectin`,
       `Jnk1`, `Thrombin` deprecated), including `Jnk1`'s explicit coordinate-error failure
       `sqrt(3) * 0.77 > 1.3 > 0.7 A`. -/
theorem solution_openff_benchmark_witnesses_and_table1_thresholds :
    -- (1) Optimal benchmark: R^2_max = 0.9 at sigma_err = 0.64
    (let sigOpt := ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10)
     let drOpt := sigOpt * Real.sqrt 12
     (202 : ℝ) / 100 < sigOpt ∧ sigOpt < (203 : ℝ) / 100 ∧
     (700 : ℝ) / 100 < drOpt ∧ drOpt < (702 : ℝ) / 100 ∧
     rMaxSqVerbatim ((64 : ℝ) / 100) sigOpt = (9 : ℝ) / 10) ∧
    -- (2) Recommended (DR = 5) and Minimum (DR = 3) benchmarks
    ((144 : ℝ) / 100 < uniformSD 5 ∧ uniformSD 5 < (145 : ℝ) / 100 ∧
     rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD 5) = (803392 : ℝ) / 1000000 ∧
     (86 : ℝ) / 100 < uniformSD 3 ∧ uniformSD 3 < (87 : ℝ) / 100 ∧
     rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD 3) = (40848 : ℝ) / 90000) ∧
    -- (3) 10-fold affinity span & 0.5 kcal/mol noise vs 1.4 kcal/mol DR vs 1.4 kcal/mol SD
    ((136 : ℝ) / 100 < relBindingFreeEnergy (gasConstKcal * ((29815 : ℝ) / 100)) 1 1 10 ∧
     relBindingFreeEnergy (gasConstKcal * ((29815 : ℝ) / 100)) 1 1 10 < (137 : ℝ) / 100 ∧
     rMaxSqVerbatim ((1 : ℝ) / 2) (uniformSD ((14 : ℝ) / 10)) = -(26 : ℝ) / 49 ∧
     rMaxSqClamped ((1 : ℝ) / 2) (uniformSD ((14 : ℝ) / 10)) = 0 ∧
     rMaxSqVerbatim ((1 : ℝ) / 2) ((14 : ℝ) / 10) = (171 : ℝ) / 196 ∧
     (87 : ℝ) / 100 < rMaxSqVerbatim ((1 : ℝ) / 2) ((14 : ℝ) / 10)) ∧
    -- (4) Table 1 quality classification (active vs deprecated targets)
    (meetsMinimalCriteria witnessBACE ∧ ¬ meetsIdealCriteria witnessBACE ∧
     rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD witnessBACE.dynamicRange) = (6928 : ℝ) / 10000 ∧
     meetsMinimalCriteria witnessCMet ∧ ¬ meetsIdealCriteria witnessCMet ∧
     (87 : ℝ) / 100 < rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD witnessCMet.dynamicRange) ∧
     meetsIdealCriteria witnessSYK ∧
     (85 : ℝ) / 100 < rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD witnessSYK.dynamicRange) ∧
     ¬ meetsMinimalCriteria witnessBACEP2 ∧
     ¬ meetsMinimalCriteria witnessGalectin ∧
     ¬ meetsMinimalCriteria witnessJnk1 ∧
     (13 : ℝ) / 10 < Real.sqrt 3 * witnessJnk1.dpi ∧
     ¬ meetsMinimalCriteria witnessThrombin) := by
  have hsqrt3_lo : (173 : ℝ) / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_hi : Real.sqrt 3 < (174 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt12_lo : (3464 : ℝ) / 1000 < Real.sqrt 12 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt12_hi : Real.sqrt 12 < (3465 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Optimal benchmark
    dsimp only
    have hsq : (((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10)) ^ 2 = (4096 : ℝ) / 1000 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)]
      norm_num
    have hsig_pos : 0 ≤ ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) := by positivity
    have hsig_lo : (202 : ℝ) / 100 < ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) :=
      rpow_pos_lt_of_pow_lt (n := 2) (by norm_num) (by norm_num) hsig_pos (by rw [hsq]; norm_num)
    have hsig_hi : ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) < (203 : ℝ) / 100 :=
      rpow_pos_lt_of_pow_lt (n := 2) (by norm_num) hsig_pos (by norm_num) (by rw [hsq]; norm_num)
    have hdr_sq : (((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) * Real.sqrt 12) ^ 2 =
        (49152 : ℝ) / 1000 := by
      rw [mul_pow, hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hdr_pos : 0 ≤ ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) * Real.sqrt 12 := by positivity
    have hdr_lo : (700 : ℝ) / 100 < ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) * Real.sqrt 12 :=
      rpow_pos_lt_of_pow_lt (n := 2) (by norm_num) (by norm_num) hdr_pos (by rw [hdr_sq]; norm_num)
    have hdr_hi : ((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10) * Real.sqrt 12 < (702 : ℝ) / 100 :=
      rpow_pos_lt_of_pow_lt (n := 2) (by norm_num) hdr_pos (by norm_num) (by rw [hdr_sq]; norm_num)
    have hrmax : rMaxSqVerbatim ((64 : ℝ) / 100) (((64 : ℝ) / 100) / Real.sqrt ((1 : ℝ) / 10)) =
        (9 : ℝ) / 10 := by
      unfold rMaxSqVerbatim
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num : ((64 : ℝ) / 100) ≠ 0),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)]
      norm_num
    exact ⟨hsig_lo, hsig_hi, hdr_lo, hdr_hi, hrmax⟩
  · -- (2) DR = 5 and DR = 3 benchmarks
    have hs5_lo : (144 : ℝ) / 100 < uniformSD 5 := by
      unfold uniformSD
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hs5_hi : uniformSD 5 < (145 : ℝ) / 100 := by
      unfold uniformSD
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hr5 : rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD 5) = (803392 : ℝ) / 1000000 := by
      unfold rMaxSqVerbatim uniformSD
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hs3_lo : (86 : ℝ) / 100 < uniformSD 3 := by
      unfold uniformSD
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hs3_hi : uniformSD 3 < (87 : ℝ) / 100 := by
      unfold uniformSD
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hr3 : rMaxSqVerbatim ((64 : ℝ) / 100) (uniformSD 3) = (40848 : ℝ) / 90000 := by
      unfold rMaxSqVerbatim uniformSD
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    exact ⟨hs5_lo, hs5_hi, hr5, hs3_lo, hs3_hi, hr3⟩
  · -- (3) 10-fold dynamic range & 0.5 vs 1.4 kcal/mol contrast
    obtain ⟨hl10_lo, hl10_hi⟩ := log_ten_bounds
    have h10fold : relBindingFreeEnergy (gasConstKcal * ((29815 : ℝ) / 100)) 1 1 10 =
        gasConstKcal * ((29815 : ℝ) / 100) * Real.log 10 := by
      unfold relBindingFreeEnergy bindingFreeEnergy
      simp
    have hR : gasConstKcal = (198720425864083 : ℝ) / 100000000000000000 := rfl
    have h10_lo : (136 : ℝ) / 100 < relBindingFreeEnergy (gasConstKcal * ((29815 : ℝ) / 100)) 1 1 10 := by
      rw [h10fold, hR]; nlinarith
    have h10_hi : relBindingFreeEnergy (gasConstKcal * ((29815 : ℝ) / 100)) 1 1 10 < (137 : ℝ) / 100 := by
      rw [h10fold, hR]; nlinarith
    have hdr14 : rMaxSqVerbatim ((1 : ℝ) / 2) (uniformSD ((14 : ℝ) / 10)) = -(26 : ℝ) / 49 := by
      unfold rMaxSqVerbatim uniformSD
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hdr14_cl : rMaxSqClamped ((1 : ℝ) / 2) (uniformSD ((14 : ℝ) / 10)) = 0 := by
      unfold rMaxSqClamped
      rw [hdr14]
      norm_num
    have hsd14 : rMaxSqVerbatim ((1 : ℝ) / 2) ((14 : ℝ) / 10) = (171 : ℝ) / 196 := by
      unfold rMaxSqVerbatim; norm_num
    exact ⟨h10_lo, h10_hi, hdr14, hdr14_cl, hsd14, by rw [hsd14]; norm_num⟩
  · -- (4) Table 1 quality classification
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by norm_num [witnessBACE], by norm_num [witnessBACE], ?_⟩
      unfold witnessBACE; linarith
    · intro h; exact absurd h.2.1 (by norm_num [witnessBACE])
    · unfold rMaxSqVerbatim uniformSD witnessBACE
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    · refine ⟨by norm_num [witnessCMet], by norm_num [witnessCMet], ?_⟩
      unfold witnessCMet; linarith
    · intro h; exact absurd h.1 (by norm_num [witnessCMet])
    · unfold rMaxSqVerbatim uniformSD witnessCMet
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    · refine ⟨by norm_num [witnessSYK], by norm_num [witnessSYK], ?_⟩
      unfold witnessSYK; linarith
    · unfold rMaxSqVerbatim uniformSD witnessSYK
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    · intro h; exact absurd h.1 (by norm_num [witnessBACEP2])
    · intro h; exact absurd h.1 (by norm_num [witnessGalectin])
    · intro h
      have hdpi := h.2.2
      unfold witnessJnk1 at hdpi
      linarith
    · unfold witnessJnk1; linarith
    · intro h; exact absurd h.1 (by norm_num [witnessThrombin])

end

end BioProblems.ProteinLigandBenchmarkStats
