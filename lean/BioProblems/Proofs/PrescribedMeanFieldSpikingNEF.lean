import BioProblems.Statements.PrescribedMeanFieldSpikingNEF

/-!
# Proofs for Obtaining Arbitrary Prescribed Mean Field Dynamics for Recurrently Coupled Networks of Type-I Spiking Neurons with Analytically Determined Weights

Complete machine-checked Lean 4 proofs for Wilten Nicola, Bryan Tripp, and Matthew Scott (2016),
*Frontiers in Computational Neuroscience* 10:15
(DOI:10.3389/fncom.2016.00015, PMC4770054, PMID:26973503).
-/

namespace BioProblems.PrescribedMeanFieldSpikingNEF

/-! ## Section 1: Elementary Calculus, Improper Exponential, and Cauchy Integral Helpers -/

private lemma integrableOn_Ioc_of_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (h : MeasureTheory.IntegrableOn f (Set.Ioo a b) MeasureTheory.volume) :
    MeasureTheory.IntegrableOn f (Set.Ioc a b) MeasureTheory.volume :=
  h.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm

private lemma hasDerivAt_exp_neg_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(c * t))) (-c * Real.exp (-(c * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(c * t)) (-c) x := by
    simpa using ((hasDerivAt_id' x).const_mul c).fun_neg
  have h2 := (Real.hasDerivAt_exp (-(c * x))).comp x h1
  exact h2.congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(c * t))) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun t : ℝ => -c * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id
  refine (Real.tendsto_exp_atBot.comp h).congr (fun t => ?_)
  dsimp only [Function.comp_apply]
  congr 1; ring

private lemma tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => t * Real.exp (-(c * t))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => (c * t) ^ 1 * Real.exp (-(c * t)))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Filter.tendsto_id.const_mul_atTop hc)
  have h2 := h1.const_mul c⁻¹
  simp only [mul_zero] at h2
  refine h2.congr (fun t => ?_)
  have hcne : c ≠ 0 := ne_of_gt hc
  rw [pow_one]
  field_simp [hcne]

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) = 1 / c := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hF : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-(c * t))) (Real.exp (-(c * x))) x := by
    intro x _
    exact ((hasDerivAt_exp_neg_mul c x).const_mul (-(1 / c))).congr_deriv (by field_simp [hcne])
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(c * t)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    ring_nf
  have htend : Filter.Tendsto (fun t : ℝ => -(1 / c) * Real.exp (-(c * t)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hc).const_mul (-(1 / c))
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint htend
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact hval

private lemma integral_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(c * t))) = 1 / c ^ 2 := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hF : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -((c * t + 1) / c ^ 2) * Real.exp (-(c * t)))
        (x * Real.exp (-(c * x))) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ => -((c * t + 1) / c ^ 2)) (-(c / c ^ 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => c * t + 1) c x := by
        simpa using ((hasDerivAt_id' x).const_mul c).add_const (1 : ℝ)
      exact (hlin.div_const (c ^ 2)).fun_neg
    exact (hd1.fun_mul (hasDerivAt_exp_neg_mul c x)).congr_deriv (by field_simp [hcne]; ring)
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-(c * t)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => (2 / c) * Real.exp (-(c / 2) * t)) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul (2 / c)
    refine hdom.mono' ((by fun_prop : Continuous (fun t : ℝ => t * Real.exp (-(c * t)))).aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (Real.exp_pos _))]
    have hexp_le : (c / 2) * t ≤ Real.exp ((c / 2) * t) := by
      linarith [Real.add_one_le_exp ((c / 2) * t)]
    have hsplit : Real.exp (-(c * t)) = Real.exp (-(c / 2) * t) * Real.exp (-((c / 2) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hprod : t * Real.exp (-((c / 2) * t)) ≤ 2 / c := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp ((c / 2) * t) := Real.exp_pos _
      rw [mul_inv_le_iff₀ hpos]
      have hmul : c / 2 * (2 / c) = 1 := by field_simp [hcne]
      have h2c : 0 < 2 / c := div_pos (by norm_num) hc
      have := mul_le_mul_of_nonneg_left hexp_le (le_of_lt h2c)
      nlinarith [hmul]
    calc t * (Real.exp (-(c / 2) * t) * Real.exp (-((c / 2) * t)))
        = (t * Real.exp (-((c / 2) * t))) * Real.exp (-(c / 2) * t) := by ring
      _ ≤ (2 / c) * Real.exp (-(c / 2) * t) :=
          mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos _))
  have htend : Filter.Tendsto
      (fun t : ℝ => -((c * t + 1) / c ^ 2) * Real.exp (-(c * t))) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_mul_exp_neg_mul_atTop hc).const_mul (-(1 / c))
    have h2 := (tendsto_exp_neg_mul_atTop hc).const_mul (-(1 / c ^ 2))
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun t => ?_)
    field_simp [hcne]; ring
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint htend
  simp only [mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact hval

private lemma integral_univ_inv_sq_add {I : ℝ} (hI : 0 < I) :
    (∫ v : ℝ, (v ^ 2 + I)⁻¹) = Real.pi / Real.sqrt I := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have hsIne : Real.sqrt I ≠ 0 := ne_of_gt hsI
  have hIne : I ≠ 0 := ne_of_gt hI
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => (I * (1 + u ^ 2))⁻¹) (Real.sqrt I)⁻¹
  have habs : |(Real.sqrt I)⁻¹⁻¹| = Real.sqrt I := by
    rw [inv_inv, abs_of_pos hsI]
  rw [habs, smul_eq_mul] at hcomp
  have hfun : (fun v : ℝ => (I * (1 + ((Real.sqrt I)⁻¹ * v) ^ 2))⁻¹) =
      (fun v : ℝ => (v ^ 2 + I)⁻¹) := by
    funext v
    congr 1
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hI)]
    field_simp [hIne]
    ring
  rw [hfun] at hcomp
  rw [hcomp]
  have hconst : (∫ u : ℝ, (I * (1 + u ^ 2))⁻¹) = I⁻¹ * ∫ u : ℝ, (1 + u ^ 2)⁻¹ := by
    simp_rw [mul_inv]
    exact MeasureTheory.integral_const_mul I⁻¹ _
  rw [hconst, integral_univ_inv_one_add_sq]
  have hsq : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt (le_of_lt hI)
  field_simp [hsIne, hIne]
  nlinarith [hsq]

/-! ## Section 2: Trigonometric Power & Orthogonality Toolkit -/

private lemma integral_sin_pow_succ_succ (n : ℕ) {b : ℝ}
    (hb : Real.sin b ^ (n + 1) * Real.cos b = 0) :
    ((n : ℝ) + 2) * (∫ th in (0 : ℝ)..b, Real.sin th ^ (n + 2)) =
      ((n : ℝ) + 1) * (∫ th in (0 : ℝ)..b, Real.sin th ^ n) := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun th : ℝ => -(Real.sin th ^ (n + 1) * Real.cos th))
        (((n : ℝ) + 2) * Real.sin x ^ (n + 2) - ((n : ℝ) + 1) * Real.sin x ^ n) x := by
    intro x _
    have h1 : HasDerivAt (fun th : ℝ => Real.sin th ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x) x := by
      simpa using (Real.hasDerivAt_sin x).fun_pow (n + 1)
    have h2 := (h1.fun_mul (Real.hasDerivAt_cos x)).fun_neg
    refine h2.congr_deriv ?_
    have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    push_cast
    calc -(((n : ℝ) + 1) * Real.sin x ^ n * Real.cos x * Real.cos x +
            Real.sin x ^ (n + 1) * -Real.sin x)
        = Real.sin x ^ (n + 1) * Real.sin x -
            ((n : ℝ) + 1) * Real.sin x ^ n * Real.cos x ^ 2 := by ring
      _ = Real.sin x ^ (n + 2) - ((n : ℝ) + 1) * Real.sin x ^ n * (1 - Real.sin x ^ 2) := by
          rw [hcs, ← pow_succ]
      _ = ((n : ℝ) + 2) * (Real.sin x ^ n * Real.sin x ^ 2) - ((n : ℝ) + 1) * Real.sin x ^ n := by
          rw [pow_add]; ring
      _ = ((n : ℝ) + 2) * Real.sin x ^ (n + 2) - ((n : ℝ) + 1) * Real.sin x ^ n := by
          rw [pow_add]
  have hint : IntervalIntegrable
      (fun th : ℝ => ((n : ℝ) + 2) * Real.sin th ^ (n + 2) - ((n : ℝ) + 1) * Real.sin th ^ n)
      MeasureTheory.volume 0 b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  simp only [hb, Real.sin_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_self, neg_zero] at heq
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heq
  linarith

private lemma integral_sin_even_half_pi :
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 0) = Real.pi / 2 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 2) = Real.pi / 4 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 4) = 3 * Real.pi / 16 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 6) = 5 * Real.pi / 32 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 8) = 35 * Real.pi / 256 := by
  have hb : ∀ n : ℕ, Real.sin (Real.pi / 2) ^ (n + 1) * Real.cos (Real.pi / 2) = 0 := fun n => by
    rw [Real.cos_pi_div_two, mul_zero]
  have h0 : (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 0) = Real.pi / 2 := by simp
  have h2 : (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 2) = Real.pi / 4 := by
    have h := integral_sin_pow_succ_succ 0 (hb 0)
    simp only [Nat.cast_zero, zero_add] at h
    linarith
  have h4 : (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 4) = 3 * Real.pi / 16 := by
    have h := integral_sin_pow_succ_succ 2 (hb 2)
    simp only [Nat.cast_ofNat] at h
    linarith
  have h6 : (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 6) = 5 * Real.pi / 32 := by
    have h := integral_sin_pow_succ_succ 4 (hb 4)
    simp only [Nat.cast_ofNat] at h
    linarith
  have h8 : (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 8) = 35 * Real.pi / 256 := by
    have h := integral_sin_pow_succ_succ 6 (hb 6)
    simp only [Nat.cast_ofNat] at h
    linarith
  exact ⟨h0, h2, h4, h6, h8⟩

private lemma integral_sin_even_cos_sq_half_pi :
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 0 * Real.cos th ^ 2) = Real.pi / 4 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 2 * Real.cos th ^ 2) = Real.pi / 16 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 4 * Real.cos th ^ 2) = Real.pi / 32 ∧
    (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ 6 * Real.cos th ^ 2) = 5 * Real.pi / 256 := by
  have hsplit : ∀ k : ℕ,
      (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ (2 * k) * Real.cos th ^ 2) =
      (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ (2 * k)) -
      (∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ (2 * k + 2)) := by
    intro k
    have hfun : (fun th : ℝ => Real.sin th ^ (2 * k) * Real.cos th ^ 2) =
        (fun th : ℝ => Real.sin th ^ (2 * k) - Real.sin th ^ (2 * k + 2)) := by
      funext th
      have hcs : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      rw [hcs, pow_add]; ring
    rw [hfun]
    exact intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rcases integral_sin_even_half_pi with ⟨h0, h2, h4, h6, h8⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := hsplit 0; simp only [mul_zero, zero_add] at hs; linarith
  · have hs := hsplit 1; simp only [mul_one, show (2 : ℕ) + 2 = 4 by rfl] at hs; linarith
  · have hs := hsplit 2; simp only [show 2 * (2 : ℕ) = 4 by rfl, show (4 : ℕ) + 2 = 6 by rfl] at hs; linarith
  · have hs := hsplit 3; simp only [show 2 * (3 : ℕ) = 6 by rfl, show (6 : ℕ) + 2 = 8 by rfl] at hs; linarith

private lemma integral_sin_pow_mul_cos_zero (q : ℕ) {b : ℝ} (hb : Real.sin b = 0) :
    (∫ th in (0 : ℝ)..b, Real.sin th ^ q * Real.cos th) = 0 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun th : ℝ => Real.sin th ^ (q + 1) / ((q : ℝ) + 1))
        (Real.sin x ^ q * Real.cos x) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_sin x).fun_pow (q + 1)).div_const ((q : ℝ) + 1)
    refine h1.congr_deriv ?_
    have hne : (q : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hint : IntervalIntegrable (fun th : ℝ => Real.sin th ^ q * Real.cos th)
      MeasureTheory.volume 0 b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, hb, Real.sin_zero,
    zero_pow (Nat.succ_ne_zero q), zero_div, sub_self]

private lemma integral_cos_pow_mul_sin_two_pi (p : ℕ) :
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ p * Real.sin th) = 0 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun th : ℝ => -(Real.cos th ^ (p + 1) / ((p : ℝ) + 1)))
        (Real.cos x ^ p * Real.sin x) x := by
    intro x _
    have h1 := (((Real.hasDerivAt_cos x).fun_pow (p + 1)).div_const ((p : ℝ) + 1)).fun_neg
    refine h1.congr_deriv ?_
    have hne : (p : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hint : IntervalIntegrable (fun th : ℝ => Real.cos th ^ p * Real.sin th)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, Real.cos_two_pi, Real.cos_zero,
    sub_self]

private lemma integral_cos_pow_mul_sin_pi (p : ℕ) :
    (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ p * Real.sin th) =
      (1 - (-1 : ℝ) ^ (p + 1)) / ((p : ℝ) + 1) := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun th : ℝ => -(Real.cos th ^ (p + 1) / ((p : ℝ) + 1)))
        (Real.cos x ^ p * Real.sin x) x := by
    intro x _
    have h1 := (((Real.hasDerivAt_cos x).fun_pow (p + 1)).div_const ((p : ℝ) + 1)).fun_neg
    refine h1.congr_deriv ?_
    have hne : (p : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hint : IntervalIntegrable (fun th : ℝ => Real.cos th ^ p * Real.sin th)
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, Real.cos_pi, Real.cos_zero, one_pow]
  ring

private lemma integral_sin_even_two_pi :
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 0) = 2 * Real.pi ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 2) = Real.pi ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 4) = 3 * Real.pi / 4 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 6) = 5 * Real.pi / 8 := by
  have hb : ∀ n : ℕ, Real.sin (2 * Real.pi) ^ (n + 1) * Real.cos (2 * Real.pi) = 0 := fun n => by
    rw [Real.sin_two_pi, zero_pow (Nat.succ_ne_zero n), zero_mul]
  have h0 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 0) = 2 * Real.pi := by simp
  have h2 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 2) = Real.pi := by
    have h := integral_sin_pow_succ_succ 0 (hb 0)
    simp only [Nat.cast_zero, zero_add] at h
    linarith
  have h4 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 4) = 3 * Real.pi / 4 := by
    have h := integral_sin_pow_succ_succ 2 (hb 2)
    simp only [Nat.cast_ofNat] at h
    linarith
  have h6 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 6) = 5 * Real.pi / 8 := by
    have h := integral_sin_pow_succ_succ 4 (hb 4)
    simp only [Nat.cast_ofNat] at h
    linarith
  exact ⟨h0, h2, h4, h6⟩

private lemma integral_sin_even_pi :
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 0) = Real.pi ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2) = Real.pi / 2 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 4) = 3 * Real.pi / 8 := by
  have hb : ∀ n : ℕ, Real.sin Real.pi ^ (n + 1) * Real.cos Real.pi = 0 := fun n => by
    rw [Real.sin_pi, zero_pow (Nat.succ_ne_zero n), zero_mul]
  have h0 : (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 0) = Real.pi := by simp
  have h2 : (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2) = Real.pi / 2 := by
    have h := integral_sin_pow_succ_succ 0 (hb 0)
    simp only [Nat.cast_zero, zero_add] at h
    linarith
  have h4 : (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 4) = 3 * Real.pi / 8 := by
    have h := integral_sin_pow_succ_succ 2 (hb 2)
    simp only [Nat.cast_ofNat] at h
    linarith
  exact ⟨h0, h2, h4⟩

private lemma integral_cos_mul_sin_two_pi_table :
    (∫ _th in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = 2 * Real.pi ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2) = Real.pi ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 2) = Real.pi ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th * Real.sin th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2 * Real.sin th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th * Real.sin th ^ 2) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 3) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 4) = 3 * Real.pi / 4 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2 * Real.sin th ^ 2) = Real.pi / 4 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 4) = 3 * Real.pi / 4 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3 * Real.sin th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th * Real.sin th ^ 3) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 6) = 5 * Real.pi / 8 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 4 * Real.sin th ^ 2) = Real.pi / 8 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 5) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 4 * Real.sin th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3 * Real.sin th ^ 2) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2 * Real.sin th ^ 3) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 5 * Real.sin th) = 0 ∧
    (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3 * Real.sin th ^ 3) = 0 := by
  rcases integral_sin_even_two_pi with ⟨_hs0, hs2, hs4, hs6⟩
  have h1 : (∫ th in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = 2 * Real.pi := by simp
  have hc1 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th) = 0 := by
    have h := integral_sin_pow_mul_cos_zero 0 Real.sin_two_pi
    simp only [pow_zero, one_mul] at h; exact h
  have hs1 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th) = 0 := by
    have h := integral_cos_pow_mul_sin_two_pi 0
    simp only [pow_zero, one_mul] at h; exact h
  have hc2 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2) = Real.pi := by
    have hf : (fun th : ℝ => Real.cos th ^ 2) = (fun th : ℝ => 1 - Real.sin th ^ 2) := by
      funext th; linarith [Real.sin_sq_add_cos_sq th]
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), h1, hs2]; ring
  have hcs : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th * Real.sin th) = 0 := by
    have h := integral_cos_pow_mul_sin_two_pi 1
    simp only [pow_one] at h; exact h
  have hc3 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3) = 0 := by
    have hf : (fun th : ℝ => Real.cos th ^ 3) =
        (fun th : ℝ => Real.sin th ^ 0 * Real.cos th - Real.sin th ^ 2 * Real.cos th) := by
      funext th
      have hsq : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 3 = Real.cos th ^ 2 * Real.cos th := by ring
        _ = (1 - Real.sin th ^ 2) * Real.cos th := by rw [hsq]
        _ = Real.sin th ^ 0 * Real.cos th - Real.sin th ^ 2 * Real.cos th := by simp; ring
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_sin_pow_mul_cos_zero 0 Real.sin_two_pi,
      integral_sin_pow_mul_cos_zero 2 Real.sin_two_pi, sub_self]
  have hc2s : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2 * Real.sin th) = 0 :=
    integral_cos_pow_mul_sin_two_pi 2
  have hcs2 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th * Real.sin th ^ 2) = 0 := by
    have h := integral_sin_pow_mul_cos_zero 2 Real.sin_two_pi
    simpa [mul_comm] using h
  have hs3 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin th ^ 3) = 0 := by
    have hf : (fun th : ℝ => Real.sin th ^ 3) =
        (fun th : ℝ => Real.cos th ^ 0 * Real.sin th - Real.cos th ^ 2 * Real.sin th) := by
      funext th
      have hsq : Real.sin th ^ 2 = 1 - Real.cos th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.sin th ^ 3 = Real.sin th ^ 2 * Real.sin th := by ring
        _ = (1 - Real.cos th ^ 2) * Real.sin th := by rw [hsq]
        _ = Real.cos th ^ 0 * Real.sin th - Real.cos th ^ 2 * Real.sin th := by simp; ring
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_pow_mul_sin_two_pi 0, integral_cos_pow_mul_sin_two_pi 2, sub_self]
  have hc4 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 4) = 3 * Real.pi / 4 := by
    have hf : (fun th : ℝ => Real.cos th ^ 4) =
        (fun th : ℝ => (1 - 2 * Real.sin th ^ 2) + Real.sin th ^ 4) := by
      funext th
      have hsq : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 4 = (Real.cos th ^ 2) ^ 2 := by ring
        _ = (1 - Real.sin th ^ 2) ^ 2 := by rw [hsq]
        _ = (1 - 2 * Real.sin th ^ 2) + Real.sin th ^ 4 := by ring
    rw [hf, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, h1, hs2, hs4]; ring
  have hc2s2 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2 * Real.sin th ^ 2) = Real.pi / 4 := by
    have hf : (fun th : ℝ => Real.cos th ^ 2 * Real.sin th ^ 2) =
        (fun th : ℝ => Real.sin th ^ 2 - Real.sin th ^ 4) := by
      funext th; have := Real.sin_sq_add_cos_sq th; nlinarith
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), hs2, hs4]; ring
  have hc3s : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3 * Real.sin th) = 0 :=
    integral_cos_pow_mul_sin_two_pi 3
  have hcs3 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th * Real.sin th ^ 3) = 0 := by
    have h := integral_sin_pow_mul_cos_zero 3 Real.sin_two_pi
    simpa [mul_comm] using h
  have hc6 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 6) = 5 * Real.pi / 8 := by
    have hf : (fun th : ℝ => Real.cos th ^ 6) =
        (fun th : ℝ => (1 - 3 * Real.sin th ^ 2) + (3 * Real.sin th ^ 4 - Real.sin th ^ 6)) := by
      funext th
      have hsq : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 6 = (Real.cos th ^ 2) ^ 3 := by ring
        _ = (1 - Real.sin th ^ 2) ^ 3 := by rw [hsq]
        _ = (1 - 3 * Real.sin th ^ 2) + (3 * Real.sin th ^ 4 - Real.sin th ^ 6) := by ring
    rw [hf, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h1, hs2, hs4, hs6]; ring
  have hc4s2 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 4 * Real.sin th ^ 2) = Real.pi / 8 := by
    have hf : (fun th : ℝ => Real.cos th ^ 4 * Real.sin th ^ 2) =
        (fun th : ℝ => (Real.sin th ^ 2 - 2 * Real.sin th ^ 4) + Real.sin th ^ 6) := by
      funext th
      have hsq : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 4 * Real.sin th ^ 2 = (Real.cos th ^ 2) ^ 2 * Real.sin th ^ 2 := by ring
        _ = (1 - Real.sin th ^ 2) ^ 2 * Real.sin th ^ 2 := by rw [hsq]
        _ = (Real.sin th ^ 2 - 2 * Real.sin th ^ 4) + Real.sin th ^ 6 := by ring
    rw [hf, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hs2, hs4, hs6]; ring
  have hc5 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 5) = 0 := by
    have hf : (fun th : ℝ => Real.cos th ^ 5) =
        (fun th : ℝ => (Real.sin th ^ 0 * Real.cos th - 2 * (Real.sin th ^ 2 * Real.cos th)) +
          Real.sin th ^ 4 * Real.cos th) := by
      funext th
      have hsq : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 5 = (Real.cos th ^ 2) ^ 2 * Real.cos th := by ring
        _ = (1 - Real.sin th ^ 2) ^ 2 * Real.cos th := by rw [hsq]
        _ = (Real.sin th ^ 0 * Real.cos th - 2 * (Real.sin th ^ 2 * Real.cos th)) +
            Real.sin th ^ 4 * Real.cos th := by ring
    rw [hf, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_sin_pow_mul_cos_zero 0 Real.sin_two_pi,
      integral_sin_pow_mul_cos_zero 2 Real.sin_two_pi,
      integral_sin_pow_mul_cos_zero 4 Real.sin_two_pi]; ring
  have hc4s : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 4 * Real.sin th) = 0 :=
    integral_cos_pow_mul_sin_two_pi 4
  have hc3s2 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3 * Real.sin th ^ 2) = 0 := by
    have hf : (fun th : ℝ => Real.cos th ^ 3 * Real.sin th ^ 2) =
        (fun th : ℝ => Real.sin th ^ 2 * Real.cos th - Real.sin th ^ 4 * Real.cos th) := by
      funext th
      have hsq : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 3 * Real.sin th ^ 2 = Real.cos th ^ 2 * Real.sin th ^ 2 * Real.cos th := by ring
        _ = (1 - Real.sin th ^ 2) * Real.sin th ^ 2 * Real.cos th := by rw [hsq]
        _ = Real.sin th ^ 2 * Real.cos th - Real.sin th ^ 4 * Real.cos th := by ring
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_sin_pow_mul_cos_zero 2 Real.sin_two_pi,
      integral_sin_pow_mul_cos_zero 4 Real.sin_two_pi, sub_self]
  have hc2s3 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 2 * Real.sin th ^ 3) = 0 := by
    have hf : (fun th : ℝ => Real.cos th ^ 2 * Real.sin th ^ 3) =
        (fun th : ℝ => Real.cos th ^ 2 * Real.sin th - Real.cos th ^ 4 * Real.sin th) := by
      funext th
      have hsq : Real.sin th ^ 2 = 1 - Real.cos th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 2 * Real.sin th ^ 3 = Real.cos th ^ 2 * Real.sin th ^ 2 * Real.sin th := by ring
        _ = Real.cos th ^ 2 * (1 - Real.cos th ^ 2) * Real.sin th := by rw [hsq]
        _ = Real.cos th ^ 2 * Real.sin th - Real.cos th ^ 4 * Real.sin th := by ring
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_pow_mul_sin_two_pi 2, integral_cos_pow_mul_sin_two_pi 4, sub_self]
  have hc5s : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 5 * Real.sin th) = 0 :=
    integral_cos_pow_mul_sin_two_pi 5
  have hc3s3 : (∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos th ^ 3 * Real.sin th ^ 3) = 0 := by
    have hf : (fun th : ℝ => Real.cos th ^ 3 * Real.sin th ^ 3) =
        (fun th : ℝ => Real.cos th ^ 3 * Real.sin th - Real.cos th ^ 5 * Real.sin th) := by
      funext th
      have hsq : Real.sin th ^ 2 = 1 - Real.cos th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
      calc Real.cos th ^ 3 * Real.sin th ^ 3 = Real.cos th ^ 3 * Real.sin th ^ 2 * Real.sin th := by ring
        _ = Real.cos th ^ 3 * (1 - Real.cos th ^ 2) * Real.sin th := by rw [hsq]
        _ = Real.cos th ^ 3 * Real.sin th - Real.cos th ^ 5 * Real.sin th := by ring
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_pow_mul_sin_two_pi 3, integral_cos_pow_mul_sin_two_pi 5, sub_self]
  exact ⟨h1, hc1, hs1, hc2, hs2, hcs, hc3, hc2s, hcs2, hs3, hc4, hc2s2, hs4, hc3s, hcs3,
    hc6, hc4s2, hc5, hc4s, hc3s2, hc2s3, hc5s, hc3s3⟩

/-! ## Section 3: Master Abel-Beta & Fubini Inversion Lemmas -/

private lemma abel_beta_pow {u x : ℝ} (hux : u < x) (k : ℕ) :
    (∫ a in u..x, (a - u) ^ k * (Real.sqrt (x - a) / Real.sqrt (a - u))) =
      2 * (x - u) ^ (k + 1) *
        ∫ th in (0 : ℝ)..(Real.pi / 2), Real.sin th ^ (2 * k) * Real.cos th ^ 2 := by
  have hdx : 0 < x - u := sub_pos.mpr hux
  let phi : ℝ → ℝ := fun th => u + (x - u) * Real.sin th ^ 2
  let phi' : ℝ → ℝ := fun th => 2 * (x - u) * Real.sin th * Real.cos th
  have hderiv : ∀ th ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt phi (phi' th) (Set.Ioo 0 (Real.pi / 2)) th := by
    intro th _
    have h1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin th * Real.cos th) th := by
      simpa [mul_assoc] using (Real.hasDerivAt_sin th).fun_pow 2
    exact (((h1.const_mul (x - u)).const_add u).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn phi (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro t1 ht1 t2 ht2 hEq
    have hsq : Real.sin t1 ^ 2 = Real.sin t2 ^ 2 := by
      dsimp only [phi] at hEq
      have := add_left_cancel hEq
      exact mul_left_cancel₀ (ne_of_gt hdx) this
    have hs1 : 0 < Real.sin t1 :=
      Real.sin_pos_of_pos_of_lt_pi ht1.1 (by linarith [ht1.2, Real.pi_pos])
    have hs2 : 0 < Real.sin t2 :=
      Real.sin_pos_of_pos_of_lt_pi ht2.1 (by linarith [ht2.2, Real.pi_pos])
    have hsin : Real.sin t1 = Real.sin t2 := by nlinarith
    exact Real.injOn_sin ⟨by linarith [ht1.1, Real.pi_pos], le_of_lt ht1.2⟩
      ⟨by linarith [ht2.1, Real.pi_pos], le_of_lt ht2.2⟩ hsin
  have himg : phi '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo u x := by
    ext a
    constructor
    · rintro ⟨th, ⟨hth0, hth1⟩, rfl⟩
      have hsin_pos : 0 < Real.sin th :=
        Real.sin_pos_of_pos_of_lt_pi hth0 (by linarith [Real.pi_pos])
      have hcos_pos : 0 < Real.cos th :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hth1⟩
      have hsin_sq_lt : Real.sin th ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq th]
      exact ⟨by dsimp only [phi]; nlinarith [sq_pos_of_pos hsin_pos],
             by dsimp only [phi]; nlinarith⟩
    · rintro ⟨hau, hax⟩
      let r := Real.sqrt ((a - u) / (x - u))
      have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hau) hdx)
      have hr1 : r < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
        exact (div_lt_one hdx).mpr (by linarith)
      refine ⟨Real.arcsin r, ⟨Real.arcsin_pos.mpr hr0, ?_⟩, ?_⟩
      · have hle : Real.arcsin r ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two r
        refine lt_of_le_of_ne hle (fun heq => ?_)
        have hsr : Real.sin (Real.arcsin r) = r := Real.sin_arcsin (by linarith) (le_of_lt hr1)
        rw [heq, Real.sin_pi_div_two] at hsr
        linarith
      · dsimp only [phi]
        rw [Real.sin_arcsin (by linarith) (le_of_lt hr1),
          Real.sq_sqrt (le_of_lt (div_pos (sub_pos.mpr hau) hdx))]
        field_simp [ne_of_gt hdx]
        ring
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv hinj (fun a => (a - u) ^ k * (Real.sqrt (x - a) / Real.sqrt (a - u)))
  rw [himg] at hchg
  rw [intervalIntegral.integral_of_le (le_of_lt hux), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    hchg]
  have hcongr : ∫ th in Set.Ioo (0 : ℝ) (Real.pi / 2),
      |phi' th| • ((phi th - u) ^ k * (Real.sqrt (x - phi th) / Real.sqrt (phi th - u))) =
      ∫ th in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (2 * (x - u) ^ (k + 1)) * (Real.sin th ^ (2 * k) * Real.cos th ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun th hth => ?_)
    have hsin_pos : 0 < Real.sin th :=
      Real.sin_pos_of_pos_of_lt_pi hth.1 (by linarith [hth.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos th :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hth.1, Real.pi_pos], hth.2⟩
    have hphi_sub : phi th - u = (x - u) * Real.sin th ^ 2 := by dsimp only [phi]; ring
    have hx_sub : x - phi th = (x - u) * Real.cos th ^ 2 := by
      dsimp only [phi]; nlinarith [Real.sin_sq_add_cos_sq th]
    have habs : |phi' th| = 2 * (x - u) * Real.sin th * Real.cos th :=
      abs_of_pos (by dsimp only [phi']; positivity)
    rw [smul_eq_mul, habs, hphi_sub, hx_sub,
      Real.sqrt_mul (le_of_lt hdx), Real.sqrt_mul (le_of_lt hdx),
      Real.sqrt_sq (le_of_lt hcos_pos), Real.sqrt_sq (le_of_lt hsin_pos),
      mul_pow, ← pow_mul]
    have hsqne : Real.sqrt (x - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdx)
    have hsinne : Real.sin th ≠ 0 := ne_of_gt hsin_pos
    rw [pow_succ]
    field_simp [hsqne, hsinne]
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt Real.pi_div_two_pos),
    intervalIntegral.integral_const_mul]

private lemma abel_beta_0 {u x : ℝ} (hux : u < x) :
    (∫ a in u..x, Real.sqrt (x - a) / Real.sqrt (a - u)) = (Real.pi / 2) * (x - u) := by
  have h := abel_beta_pow hux 0
  rw [show 2 * (0 : ℕ) = 0 by rfl, integral_sin_even_cos_sq_half_pi.1] at h
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  rw [h]; ring

private lemma abel_beta_1 {u x : ℝ} (hux : u < x) :
    (∫ a in u..x, Real.sqrt (a - u) * Real.sqrt (x - a)) = (Real.pi / 8) * (x - u) ^ 2 := by
  have h := abel_beta_pow hux 1
  rw [show 2 * (1 : ℕ) = 2 by rfl, integral_sin_even_cos_sq_half_pi.2.1] at h
  have hcongr : (∫ a in u..x, Real.sqrt (a - u) * Real.sqrt (x - a)) =
      ∫ a in u..x, (a - u) ^ 1 * (Real.sqrt (x - a) / Real.sqrt (a - u)) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hux),
      intervalIntegral.integral_of_le (le_of_lt hux),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
    have hpos : 0 < a - u := sub_pos.mpr ha.1
    have hsq : Real.sqrt (a - u) ^ 2 = a - u := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (a - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [pow_one]
    field_simp [hne]
    rw [hsq]
  rw [hcongr, h]; ring

private lemma abel_beta_2 {u x : ℝ} (hux : u < x) :
    (∫ a in u..x, (Real.sqrt (a - u)) ^ 3 * Real.sqrt (x - a)) = (Real.pi / 16) * (x - u) ^ 3 := by
  have h := abel_beta_pow hux 2
  rw [show 2 * (2 : ℕ) = 4 by rfl, integral_sin_even_cos_sq_half_pi.2.2.1] at h
  have hcongr : (∫ a in u..x, (Real.sqrt (a - u)) ^ 3 * Real.sqrt (x - a)) =
      ∫ a in u..x, (a - u) ^ 2 * (Real.sqrt (x - a) / Real.sqrt (a - u)) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hux),
      intervalIntegral.integral_of_le (le_of_lt hux),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
    have hpos : 0 < a - u := sub_pos.mpr ha.1
    have hsq : Real.sqrt (a - u) ^ 2 = a - u := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (a - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hne]
    rw [show Real.sqrt (a - u) ^ 4 = (Real.sqrt (a - u) ^ 2) ^ 2 by ring, hsq]
  rw [hcongr, h]; ring

private lemma abel_beta_3 {u x : ℝ} (hux : u < x) :
    (∫ a in u..x, (a - u) ^ 2 * Real.sqrt (a - u) * Real.sqrt (x - a)) =
      (5 * Real.pi / 128) * (x - u) ^ 4 := by
  have h := abel_beta_pow hux 3
  rw [show 2 * (3 : ℕ) = 6 by rfl, integral_sin_even_cos_sq_half_pi.2.2.2] at h
  have hcongr : (∫ a in u..x, (a - u) ^ 2 * Real.sqrt (a - u) * Real.sqrt (x - a)) =
      ∫ a in u..x, (a - u) ^ 3 * (Real.sqrt (x - a) / Real.sqrt (a - u)) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hux),
      intervalIntegral.integral_of_le (le_of_lt hux),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
    have hpos : 0 < a - u := sub_pos.mpr ha.1
    have hsq : Real.sqrt (a - u) ^ 2 = a - u := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (a - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hne]
    rw [hsq]
  rw [hcongr, h]; ring

private lemma abel_inv_sqrt_integrable {u x : ℝ} (hux : u < x) :
    MeasureTheory.IntegrableOn (fun a : ℝ => Real.sqrt (x - a) / Real.sqrt (a - u))
      (Set.Ioo u x) MeasureTheory.volume := by
  have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 (x - u) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp : IntervalIntegrable (fun a : ℝ => (a - u) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume u x := by
    have := hrpow.comp_sub_right u
    simpa [sub_self] using this
  have hdom : MeasureTheory.IntegrableOn
      (fun a : ℝ => Real.sqrt (x - u) * (a - u) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo u x) MeasureTheory.volume := by
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hux)).mp hcomp
    exact (hIoc.mono_set Set.Ioo_subset_Ioc_self).const_mul (Real.sqrt (x - u))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun a : ℝ => Real.sqrt (x - a) / Real.sqrt (a - u))
      (MeasureTheory.volume.restrict (Set.Ioo u x)) :=
    ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.div
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with a ha
  have hpos : 0 < a - u := sub_pos.mpr ha.1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hinv : (Real.sqrt (a - u))⁻¹ = (a - u) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hpos)]
  rw [div_eq_mul_inv, hinv]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ha.1]))
    (Real.rpow_nonneg (le_of_lt hpos) _)

private lemma tctTypeIPlus_inv_sqrt {x : ℝ} (hx : -1 < x) :
    tctTypeIPlus (fun a => 1 / Real.sqrt (1 + a)) x = (Real.pi / 2) * (1 + x) := by
  unfold tctTypeIPlus
  have hfun : (fun a : ℝ => 1 / Real.sqrt (1 + a) * Real.sqrt (x - a)) =
      (fun a : ℝ => Real.sqrt (x - a) / Real.sqrt (a - (-1))) := by
    funext a; rw [show a - (-1 : ℝ) = 1 + a by ring]; ring
  rw [hfun, abel_beta_0 hx]; ring

private lemma tctTypeIPlus_sqrt {x : ℝ} (hx : -1 < x) :
    tctTypeIPlus (fun a => Real.sqrt (1 + a)) x = (Real.pi / 8) * (1 + x) ^ 2 := by
  unfold tctTypeIPlus
  have hfun : (fun a : ℝ => Real.sqrt (1 + a) * Real.sqrt (x - a)) =
      (fun a : ℝ => Real.sqrt (a - (-1)) * Real.sqrt (x - a)) := by
    funext a; congr 2; ring
  rw [hfun, abel_beta_1 hx]; ring

private lemma tctTypeIPlus_sqrt_cube {x : ℝ} (hx : -1 < x) :
    tctTypeIPlus (fun a => (Real.sqrt (1 + a)) ^ 3) x = (Real.pi / 16) * (1 + x) ^ 3 := by
  unfold tctTypeIPlus
  have hfun : (fun a : ℝ => (Real.sqrt (1 + a)) ^ 3 * Real.sqrt (x - a)) =
      (fun a : ℝ => (Real.sqrt (a - (-1))) ^ 3 * Real.sqrt (x - a)) := by
    funext a; congr 3; ring
  rw [hfun, abel_beta_2 hx]; ring

private lemma tctTypeIPlus_sq_sqrt {x : ℝ} (hx : -1 < x) :
    tctTypeIPlus (fun a => (1 + a) ^ 2 * Real.sqrt (1 + a)) x =
      (5 * Real.pi / 128) * (1 + x) ^ 4 := by
  unfold tctTypeIPlus
  have hfun : (fun a : ℝ => (1 + a) ^ 2 * Real.sqrt (1 + a) * Real.sqrt (x - a)) =
      (fun a : ℝ => (a - (-1)) ^ 2 * Real.sqrt (a - (-1)) * Real.sqrt (x - a)) := by
    funext a; congr 2 <;> congr 1 <;> ring
  rw [hfun, abel_beta_3 hx]; ring

private lemma taylor_second_integral {g g' g'' : ℝ → ℝ}
    (hg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' u) u)
    (hg'' : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (∫ u in (-1 : ℝ)..x, g'' u * (x - u)) = g x - g (-1) - (x + 1) * g' (-1) := by
  have hsub : Set.uIcc (-1 : ℝ) x ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx1]
    intro u hu; exact ⟨hu.1, le_trans hu.2 hx2⟩
  have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) x,
      HasDerivAt (fun t : ℝ => (x - t) * g' t + g t) (g'' u * (x - u)) u := by
    intro u hu
    have huIcc := hsub hu
    have hd1 : HasDerivAt (fun t : ℝ => x - t) (-1) u := by
      simpa using (hasDerivAt_const u x).fun_sub (hasDerivAt_id' u)
    exact ((hd1.fun_mul (hg' u huIcc)).fun_add (hg u huIcc)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ => g'' u * (x - u)) MeasureTheory.volume (-1) x := by
    have hcont : ContinuousOn (fun u : ℝ => g'' u * (x - u)) (Set.uIcc (-1 : ℝ) x) :=
      (hg''.mono hsub).mul (continuous_const.sub continuous_id).continuousOn
    exact hcont.intervalIntegrable
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hval]; ring

private lemma rational_kernel_typeII_int {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    (∫ a in (-1 : ℝ)..z, (2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (z - a)) =
      1 / 2 + z / (1 + z ^ 2) := by
  let f : ℝ → ℝ := fun a => 1 / 2 + a / (1 + a ^ 2)
  let f' : ℝ → ℝ := fun a => (1 - a ^ 2) / (1 + a ^ 2) ^ 2
  let f'' : ℝ → ℝ := fun a => 2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3
  have hpos : ∀ a : ℝ, (1 : ℝ) + a ^ 2 ≠ 0 := fun a => by positivity
  have hf1 : ∀ a ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' a) a := by
    intro a _
    have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_pow 2 a)
    exact (((hasDerivAt_id' a).fun_div hden (hpos a)).const_add (1 / 2 : ℝ)).congr_deriv
      (by dsimp only [f']; field_simp [hpos a]; ring)
  have hf2 : ∀ a ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f' (f'' a) a := by
    intro a _
    have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * a) a := by
      simpa using ((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_pow 2 a)).congr_deriv (by ring)
    have hden1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_pow 2 a)
    have hden2 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (4 * a * (1 + a ^ 2)) a :=
      (hden1.fun_pow 2).congr_deriv (by ring)
    exact (hnum.fun_div hden2 (pow_ne_zero 2 (hpos a))).congr_deriv
      (by dsimp only [f'']; field_simp [hpos a]; ring)
  have hf''_cont_all : Continuous f'' := by
    have hne : ∀ a : ℝ, (a ^ 2 + 1) ^ 3 ≠ 0 := fun a => pow_ne_zero 3 (by positivity)
    fun_prop (disch := exact hne)
  have hf''_cont : ContinuousOn f'' (Set.Icc (-1 : ℝ) 1) := hf''_cont_all.continuousOn
  have hval := taylor_second_integral hf1 hf2 hf''_cont hz1 hz2
  dsimp only [f, f', f''] at hval
  norm_num at hval
  exact hval

private lemma linear_kernel_typeII_int (z : ℝ) :
    (∫ a in (-1 : ℝ)..z, (z - a)) = (1 + z) ^ 2 / 2 := by
  have hF : ∀ a ∈ Set.uIcc (-1 : ℝ) z,
      HasDerivAt (fun t : ℝ => -((z - t) ^ 2) / 2) (z - a) a := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ => z - t) (-1) a := by
      simpa using (hasDerivAt_const a z).fun_sub (hasDerivAt_id' a)
    exact (((h1.fun_pow 2).fun_neg).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  ring

private lemma abel_fubini_conv_and_integrable {g g' g'' : ℝ → ℝ}
    (hg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' u) u)
    (hg'' : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    IntervalIntegrable
      (fun a : ℝ => (∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) *
        Real.sqrt (x - a)) MeasureTheory.volume (-1) x ∧
    tctTypeIPlus (fun a => ∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) x =
      (1 / 2 : ℝ) * (g x - g (-1) - (x + 1) * g' (-1)) := by
  set S : Set ℝ := Set.Ioo (-1 : ℝ) x
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict S
  have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu => ⟨le_of_lt hu.1, le_of_lt (lt_trans hu.2 hx2)⟩
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, |g'' u| ≤ M := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hg'' with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right M 0,
      fun u hu => le_trans (by simpa [Real.norm_eq_abs] using hM u hu) (le_max_left M 0)⟩
  rcases hbdd with ⟨M, _hM0, hMbdd⟩
  let F : ℝ → ℝ → ℝ := fun a u =>
    if u < a then g'' u * (Real.sqrt (x - a) / (Real.pi * Real.sqrt (a - u))) else 0
  have hinner : ∀ a ∈ S,
      (∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) * Real.sqrt (x - a) =
        ∫ u : ℝ, F a u ∂μ := by
    intro a ha
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => g'' u / (Real.pi * Real.sqrt (a - u))) a (a := (0 : ℝ)) (b := a + 1)
    have hsub1 : a - (a + 1) = -1 := by ring
    have hsub2 : a - 0 = a := by ring
    rw [hsub1, hsub2] at hcomp
    have hcomp' : (∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) =
        ∫ u in (-1 : ℝ)..a, g'' u / (Real.pi * Real.sqrt (a - u)) := by
      have harg : (fun t : ℝ => g'' (a - t) / (Real.pi * Real.sqrt (a - (a - t)))) =
          (fun t : ℝ => g'' (a - t) / (Real.pi * Real.sqrt t)) := by
        funext t; congr 3; ring
      rw [← harg]; exact hcomp
    rw [hcomp', ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le (le_of_lt ha.1), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hIoo_eq : Set.Ioo (-1 : ℝ) a = S ∩ Set.Iio a := by
      ext u; simp only [S, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 ha.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [hIoo_eq, Set.inter_comm, ← MeasureTheory.Measure.restrict_restrict measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
    by_cases hua : u < a
    · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hua), F, if_pos hua]; ring
    · simp only [Set.indicator_of_notMem (show u ∉ Set.Iio a from hua), F, if_neg hua]
  let K : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then Real.sqrt (x - p.1) / Real.sqrt (p.1 - p.2) else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).measurable.div
      (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).measurable
  have hK_nonneg : ∀ p : ℝ × ℝ, 0 ≤ K p := fun p => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact le_refl 0
  have hK_fin : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K p) ∂(μ.prod μ)) < ⊤ := by
    rw [MeasureTheory.lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
    have hinner_le : ∀ u : ℝ, u ∈ S →
        (∫⁻ a : ℝ, ENNReal.ofReal (K (a, u)) ∂μ) ≤ ENNReal.ofReal ((Real.pi / 2) * (x + 1)) := by
      intro u hu
      have hux : u < x := hu.2
      have hset : S ∩ Set.Ioi u = Set.Ioo u x := by
        ext a; simp only [S, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans hu.1 h1, h2⟩, h1⟩⟩
      have hlin_eq : (∫⁻ a : ℝ, ENNReal.ofReal (K (a, u)) ∂μ) =
          ∫⁻ a in Set.Ioo u x, ENNReal.ofReal (Real.sqrt (x - a) / Real.sqrt (a - u)) := by
        have h1 : (fun a : ℝ => ENNReal.ofReal (K (a, u))) =
            Set.indicator (Set.Ioi u)
              (fun a => ENNReal.ofReal (Real.sqrt (x - a) / Real.sqrt (a - u))) := by
          funext a
          by_cases hua : u < a
          · simp [K, hua, Set.mem_Ioi.mpr hua]
          · simp [K, hua, show a ∉ Set.Ioi u from hua]
        rw [h1, MeasureTheory.lintegral_indicator measurableSet_Ioi,
          MeasureTheory.Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, hset]
      rw [hlin_eq]
      have hint_u := abel_inv_sqrt_integrable hux
      have hnonneg_u : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo u x)]
          (fun a : ℝ => Real.sqrt (x - a) / Real.sqrt (a - u)) :=
        Filter.Eventually.of_forall (fun a => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u hnonneg_u,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hux), abel_beta_0 hux]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos, hu.1])
    have hle_tot : (∫⁻ u : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (K (a, u)) ∂μ ∂μ) ≤
        ∫⁻ _u : ℝ, ENNReal.ofReal ((Real.pi / 2) * (x + 1)) ∂μ := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
      exact hinner_le u hu
    refine lt_of_le_of_lt hle_tot ?_
    rw [MeasureTheory.lintegral_const]
    have hmeas_fin : μ Set.univ < ⊤ := by
      simp only [μ, MeasureTheory.Measure.restrict_apply_univ, S, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmeas_fin
  have hK_int : MeasureTheory.Integrable K (μ.prod μ) :=
    ⟨hK_meas.aestronglyMeasurable,
      (MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hK_nonneg)).mpr hK_fin⟩
  have hF_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hg''_ae : AEMeasurable (fun p : ℝ × ℝ => g'' p.2) (μ.prod μ) :=
      ((hg''.mono hS_sub).aemeasurable measurableSet_Ioo).comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd
    have hk_ae : AEMeasurable
        (fun p : ℝ × ℝ => Real.sqrt (x - p.1) / (Real.pi * Real.sqrt (p.1 - p.2))) (μ.prod μ) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).measurable.div
        (measurable_const.mul
          (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).measurable)).aemeasurable
    have hF_eq : Function.uncurry F =
        Set.indicator {p : ℝ × ℝ | p.2 < p.1}
          (fun p => g'' p.2 * (Real.sqrt (x - p.1) / (Real.pi * Real.sqrt (p.1 - p.2)))) := by
      funext p
      dsimp only [Function.uncurry, F]
      by_cases hlt : p.2 < p.1
      · simp [hlt]
      · simp [hlt]
    rw [hF_eq]
    exact ((hg''_ae.mul hk_ae).indicator (measurableSet_lt measurable_snd measurable_fst)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (hK_int.const_mul (M / Real.pi)).mono' hF_meas ?_
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ S := by
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ S ×ˢ S := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact MeasureTheory.ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [h1] with p hp using hp.2
    filter_upwards [hprod_ae] with p hp
    dsimp only [Function.uncurry, F, K]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
        abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hbd : |g'' p.2| ≤ M := hMbdd p.2 (hS_sub hp)
      have hnonneg_q : 0 ≤ Real.sqrt (x - p.1) / (Real.pi * Real.sqrt (p.1 - p.2)) :=
        div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg _))
      calc |g'' p.2| * (Real.sqrt (x - p.1) / (Real.pi * Real.sqrt (p.1 - p.2)))
          ≤ M * (Real.sqrt (x - p.1) / (Real.pi * Real.sqrt (p.1 - p.2))) :=
            mul_le_mul_of_nonneg_right hbd hnonneg_q
        _ = M / Real.pi * (Real.sqrt (x - p.1) / Real.sqrt (p.1 - p.2)) := by ring
    · simp only [norm_zero, mul_zero, le_refl]
  constructor
  · have hleft : MeasureTheory.IntegrableOn (fun a : ℝ => ∫ u : ℝ, F a u ∂μ) S MeasureTheory.volume :=
      hF_int.integral_prod_left
    have hIoo : MeasureTheory.IntegrableOn
        (fun a : ℝ => (∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) *
          Real.sqrt (x - a)) S MeasureTheory.volume :=
      hleft.congr_fun (fun a ha => (hinner a ha).symm) measurableSet_Ioo
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)).mpr
      (integrableOn_Ioc_of_Ioo hIoo)
  · unfold tctTypeIPlus
    rw [intervalIntegral.integral_of_le (le_of_lt hx1), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
      MeasureTheory.integral_integral_swap hF_int]
    have houter : (∫ u : ℝ, ∫ a : ℝ, F a u ∂μ ∂μ) =
        ∫ u in S, (1 / 2 : ℝ) * (g'' u * (x - u)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      have hset : S ∩ Set.Ioi u = Set.Ioo u x := by
        ext a; simp only [S, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans hu.1 h1, h2⟩, h1⟩⟩
      have hfun : (fun a : ℝ => F a u) =
          Set.indicator (Set.Ioi u)
            (fun a => (g'' u / Real.pi) * (Real.sqrt (x - a) / Real.sqrt (a - u))) := by
        funext a
        by_cases hua : u < a
        · simp only [F, if_pos hua, Set.indicator_of_mem (Set.mem_Ioi.mpr hua)]; ring
        · simp only [F, if_neg hua, Set.indicator_of_notMem (show a ∉ Set.Ioi u from hua)]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioi,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, hset,
        MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hu.2), abel_beta_0 hu.2]
      have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpine]
    rw [houter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hx1), intervalIntegral.integral_const_mul,
      taylor_second_integral hg hg' hg'' (le_of_lt hx1) (le_of_lt hx2)]

private lemma tctTypeIPlus_exact_eval {g g' g'' : ℝ → ℝ}
    (hg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' u) u)
    (hg'' : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    tctTypeIPlus (typeIDecoderPlusExact g g' g'') x =
      (1 / 2 : ℝ) * (((g (-1) + g 1) / 2 + g' (-1)) * (1 + x) +
        (g x - g (-1) - (x + 1) * g' (-1))) := by
  set c0 : ℝ := (1 / Real.pi) * ((g (-1) + g 1) / 2 + g' (-1))
  have hterm1_int : IntervalIntegrable
      (fun a : ℝ => c0 / Real.sqrt (1 + a) * Real.sqrt (x - a)) MeasureTheory.volume (-1) x := by
    have h := integrableOn_Ioc_of_Ioo ((abel_inv_sqrt_integrable hx1).const_mul c0)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)).mpr ?_
    refine h.congr_fun (fun a _ => ?_) measurableSet_Ioc
    dsimp only; rw [show a - (-1 : ℝ) = 1 + a by ring]; ring
  rcases abel_fubini_conv_and_integrable hg hg' hg'' hx1 hx2 with ⟨hterm2_int, hterm2_val⟩
  unfold tctTypeIPlus typeIDecoderPlusExact
  have hsplit : (fun a : ℝ =>
      (c0 / Real.sqrt (1 + a) + ∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) *
        Real.sqrt (x - a)) =
      (fun a : ℝ => c0 / Real.sqrt (1 + a) * Real.sqrt (x - a) +
        (∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) * Real.sqrt (x - a)) := by
    funext a; ring
  rw [show (fun a : ℝ => ((1 / Real.pi) * ((g (-1) + g 1) / 2 + g' (-1)) / Real.sqrt (1 + a) +
        ∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) * Real.sqrt (x - a)) =
      (fun a : ℝ => c0 / Real.sqrt (1 + a) * Real.sqrt (x - a) +
        (∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)) * Real.sqrt (x - a))
      from hsplit]
  rw [intervalIntegral.integral_add hterm1_int hterm2_int]
  have hterm1_val : (∫ a in (-1 : ℝ)..x, c0 / Real.sqrt (1 + a) * Real.sqrt (x - a)) =
      (1 / 2 : ℝ) * (((g (-1) + g 1) / 2 + g' (-1)) * (1 + x)) := by
    have hf : (fun a : ℝ => c0 / Real.sqrt (1 + a) * Real.sqrt (x - a)) =
        (fun a : ℝ => c0 * (1 / Real.sqrt (1 + a) * Real.sqrt (x - a))) := by
      funext a; ring
    rw [hf, intervalIntegral.integral_const_mul]
    change c0 * tctTypeIPlus (fun a => 1 / Real.sqrt (1 + a)) x = _
    rw [tctTypeIPlus_inv_sqrt hx1]
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    dsimp only [c0]; field_simp [hpine]
  rw [hterm1_val]
  unfold tctTypeIPlus at hterm2_val
  rw [hterm2_val]; ring

/-! ## Theorem 1: NEF Convex Optimality, QIF/Theta Transform & Eq. (20) Filter Audit -/

theorem solution_nef_optimality_qif_theta_and_synaptic_filter :
    StatementNEFOptimalityQIFThetaAndSynapticFilter := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: NEF regularized least-squares convex optimality & uniqueness (Eqs. 2-5)
    intro N G Gamma Phi lam hlam hGsym hGpsd hNE phi
    have hdiff : nefQuadCost G Gamma lam phi - nefQuadCost G Gamma lam Phi =
        (∑ i : Fin N, ∑ j : Fin N, (phi i - Phi i) * G i j * (phi j - Phi j)) +
          lam * (∑ i : Fin N, (phi i - Phi i) ^ 2) := by
      unfold nefQuadCost
      set Spp := ∑ i : Fin N, ∑ j : Fin N, phi i * G i j * phi j
      set SpP := ∑ i : Fin N, ∑ j : Fin N, phi i * G i j * Phi j
      set SPp := ∑ i : Fin N, ∑ j : Fin N, Phi i * G i j * phi j
      set SPP := ∑ i : Fin N, ∑ j : Fin N, Phi i * G i j * Phi j
      have hcross : SPp = SpP := by
        dsimp only [SPp, SpP]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hGsym j i]; ring
      have hquad :
          (∑ i : Fin N, ∑ j : Fin N, (phi i - Phi i) * G i j * (phi j - Phi j)) =
          Spp - 2 * SpP + SPP := by
        have hexp :
            (∑ i : Fin N, ∑ j : Fin N, (phi i - Phi i) * G i j * (phi j - Phi j)) =
            Spp - SpP - SPp + SPP := by
          dsimp only [Spp, SpP, SPp, SPP]
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
        linarith
      have hreg : (∑ i : Fin N, (phi i - Phi i) ^ 2) =
          (∑ i : Fin N, (phi i) ^ 2) - 2 * (∑ i : Fin N, phi i * Phi i) +
          (∑ i : Fin N, (Phi i) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hGamma_phi : (∑ i : Fin N, phi i * Gamma i) =
          SpP + lam * (∑ i : Fin N, phi i * Phi i) := by
        dsimp only [SpP]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← hNE i, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun j _ => by ring)
        · ring
      have hGamma_Phi : (∑ i : Fin N, Phi i * Gamma i) =
          SPP + lam * (∑ i : Fin N, (Phi i) ^ 2) := by
        dsimp only [SPP]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← hNE i, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun j _ => by ring)
        · ring
      rw [hquad, hreg, hGamma_phi, hGamma_Phi]
      ring
    have hpsd := hGpsd (fun i => phi i - Phi i)
    have hsq_nn : 0 ≤ ∑ i : Fin N, (phi i - Phi i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    refine ⟨hdiff, by linarith, by nlinarith, ?_⟩
    constructor
    · intro heq
      have hsum0 : ∑ i : Fin N, (phi i - Phi i) ^ 2 = 0 := by nlinarith
      funext i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (phi j - Phi j))).mp
        hsum0 i (Finset.mem_univ i)
      have := sq_eq_zero_iff.mp hi0
      linarith
    · intro heq; rw [heq]
  · -- Part 2: Exact QIF <-> Theta diffeomorphism (Eqs. 17-18)
    intro theta I t hcos hth
    have hhalf : HasDerivAt (fun s => theta s / 2)
        ((1 - Real.cos (theta t) + (1 + Real.cos (theta t)) * I) / 2) t :=
      hth.div_const 2
    have htan := (Real.hasDerivAt_tan hcos).comp t hhalf
    refine htan.congr_deriv ?_
    have h1m : 1 - Real.cos (theta t) = 2 * Real.sin (theta t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (theta t / 2)
      rw [show 2 * (theta t / 2) = theta t by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (theta t / 2)]
    have h1p : 1 + Real.cos (theta t) = 2 * Real.cos (theta t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (theta t / 2)
      rw [show 2 * (theta t / 2) = theta t by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (theta t / 2)]
    rw [h1m, h1p, Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  · -- Part 3: Theta firing period & rate (Eqs. 8, 11)
    intro I hI
    have hint := integral_univ_inv_sq_add hI
    refine ⟨hint, ?_⟩
    rw [hint]; unfold thetaFiringRate
    rw [inv_div]
  · -- Part 4: Type-I scale-invariant tuning curve factorization (Eqs. 14-15, 27)
    intro s r a x hs hr ha _hax
    have h1a : 0 < 1 - a := sub_pos.mpr ha
    have h1ane : 1 - a ≠ 0 := ne_of_gt h1a
    unfold typeIAlpha typeIBeta
    refine ⟨?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> (field_simp [h1ane]; ring)
    · have hval : s * r ^ 2 / (1 - a) * s + -(a * r ^ 2) / (1 - a) = r ^ 2 := by
        rcases hs with rfl | rfl <;> (field_simp [h1ane]; ring)
      rw [hval, Real.sqrt_sq hr]
    · have hval : s * r ^ 2 / (1 - a) * x + -(a * r ^ 2) / (1 - a) =
          (r ^ 2 / (1 - a)) * (s * x - a) := by
        field_simp [h1ane]; ring
      rw [hval, Real.sqrt_mul (div_nonneg (sq_nonneg r) (le_of_lt h1a)),
        Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr]
  · -- Part 5: Synaptic filter ODE & Eq. (20) missing 1/tau_s audit
    intro tauS htau
    have htaune : tauS ≠ 0 := ne_of_gt htau
    have hinv : 0 < 1 / tauS := div_pos one_pos htau
    have hIntPrint : (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 tauS t) = tauS := by
      unfold synapticKernelPrintedEq20
      have hf : (fun t : ℝ => Real.exp (-(t / tauS))) =
          (fun t : ℝ => Real.exp (-((1 / tauS) * t))) := by
        funext t; congr 1; ring
      rw [hf, integral_Ioi_exp_neg_mul hinv]
      field_simp [htaune]
    have hIntExact : (∫ t in Set.Ioi (0 : ℝ), synapticKernelExact tauS t) = 1 := by
      unfold synapticKernelExact
      rw [MeasureTheory.integral_const_mul]
      change (1 / tauS) * (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 tauS t) = 1
      rw [hIntPrint]; field_simp [htaune]
    refine ⟨?_, ?_, hIntExact, hIntPrint, fun hne => by rw [hIntPrint]; exact hne⟩
    · intro t
      unfold synapticKernelExact
      have harg : (fun u : ℝ => (1 / tauS) * Real.exp (-(u / tauS))) =
          (fun u : ℝ => (1 / tauS) * Real.exp (-((1 / tauS) * u))) := by
        funext u; congr 2; ring
      rw [harg]
      refine ((hasDerivAt_exp_neg_mul (1 / tauS) t).const_mul (1 / tauS)).congr_deriv ?_
      rw [show -((1 / tauS) * t) = -(t / tauS) by ring]
      field_simp [htaune]
    · unfold synapticKernelExact; simp
  · -- Part 6: Concrete tau_s = 50 ms = 1/20 s witness
    have hP : (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 (1 / 20) t) = 1 / 20 := by
      unfold synapticKernelPrintedEq20
      have hf : (fun t : ℝ => Real.exp (-(t / (1 / 20 : ℝ)))) =
          (fun t : ℝ => Real.exp (-((20 : ℝ) * t))) := by
        funext t; congr 1; ring
      rw [hf, integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 20)]
    refine ⟨?_, hP⟩
    unfold synapticKernelExact
    rw [MeasureTheory.integral_const_mul]
    change (1 / (1 / 20 : ℝ)) * (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 (1 / 20) t) = 1
    rw [hP]; norm_num

/-! ## Theorem 2: Single-Variable TCT Inversion (Type-I & Type-II) & Errata Audit -/

theorem solution_single_var_tct_inversion_and_type_i_type_ii_errata :
    StatementSingleVarTCTInversionAndTypeITypeIIErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact Abel-Beta kernel Eq. (A15)
    intro u x hux
    rw [abel_beta_0 hux]
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpine]
  · -- Part 2: Exact Type-I inversion (corrected Eqs. 38-39) & printed factor-of-2 erratum
    intro g g' g'' hg hg' hg'' x hx1 hx2
    have hplus := tctTypeIPlus_exact_eval hg hg' hg'' hx1 hx2
    let h : ℝ → ℝ := fun u => g (-u)
    let h' : ℝ → ℝ := fun u => -g' (-u)
    let h'' : ℝ → ℝ := fun u => g'' (-u)
    have hh : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' u) u := by
      intro u hu
      have hneg : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact ((hg (-u) hneg).comp u (hasDerivAt_neg u)).congr_deriv (by dsimp only [h']; ring)
    have hh' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h' (h'' u) u := by
      intro u hu
      have hneg : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (((hg' (-u) hneg).comp u (hasDerivAt_neg u)).fun_neg).congr_deriv
        (by dsimp only [h'']; ring)
    have hh'' : ContinuousOn h'' (Set.Icc (-1 : ℝ) 1) :=
      hg''.comp continuous_neg.continuousOn (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    have hminus_eq : typeIDecoderMinusExact g g' g'' = typeIDecoderPlusExact h h' h'' := by
      funext a
      unfold typeIDecoderMinusExact typeIDecoderPlusExact
      dsimp only [h, h', h'']
      have harg : (fun t : ℝ => g'' (-(a - t)) / (Real.pi * Real.sqrt t)) =
          (fun t : ℝ => g'' (t - a) / (Real.pi * Real.sqrt t)) := by
        funext t; congr 2; ring
      rw [harg]
      simp only [neg_neg]
      ring
    have hminus : tctTypeIMinus (typeIDecoderMinusExact g g' g'') x =
        (1 / 2 : ℝ) * (((g (-1) + g 1) / 2 - g' 1) * (1 - x) +
          (g x - g 1 - (x - 1) * g' 1)) := by
      change tctTypeIPlus (typeIDecoderMinusExact g g' g'') (-x) = _
      rw [hminus_eq, tctTypeIPlus_exact_eval hh hh' hh'' (by linarith) (by linarith)]
      dsimp only [h, h']; simp only [neg_neg]; ring
    have hexact : tctTypeI (typeIDecoderPlusExact g g' g'')
        (typeIDecoderMinusExact g g' g'') x = g x := by
      unfold tctTypeI; rw [hplus, hminus]; ring
    refine ⟨hexact, ?_⟩
    have hp_scale : typeIDecoderPlusPrintedEq38 g g' g'' =
        fun a => 2 * typeIDecoderPlusExact g g' g'' a := by
      funext a
      unfold typeIDecoderPlusPrintedEq38 typeIDecoderPlusExact
      have hfun : (fun t : ℝ => g'' (a - t) * (2 / (Real.pi * Real.sqrt t))) =
          (fun t : ℝ => 2 * (g'' (a - t) / (Real.pi * Real.sqrt t))) := by
        funext t; ring
      rw [hfun, intervalIntegral.integral_const_mul]; ring
    have hm_scale : typeIDecoderMinusPrintedEq39 g g' g'' =
        fun a => 2 * typeIDecoderMinusExact g g' g'' a := by
      funext a
      unfold typeIDecoderMinusPrintedEq39 typeIDecoderMinusExact
      have hfun : (fun t : ℝ => g'' (t - a) * (2 / (Real.pi * Real.sqrt t))) =
          (fun t : ℝ => 2 * (g'' (t - a) / (Real.pi * Real.sqrt t))) := by
        funext t; ring
      rw [hfun, intervalIntegral.integral_const_mul]; ring
    unfold tctTypeI tctTypeIPlus tctTypeIMinus
    rw [hp_scale, hm_scale]
    have hpull1 : (∫ a in (-1 : ℝ)..x, 2 * typeIDecoderPlusExact g g' g'' a * Real.sqrt (x - a)) =
        2 * tctTypeIPlus (typeIDecoderPlusExact g g' g'') x := by
      unfold tctTypeIPlus
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext a; ring
    have hpull2 : (∫ a in (-1 : ℝ)..(-x),
        2 * typeIDecoderMinusExact g g' g'' a * Real.sqrt (-x - a)) =
        2 * tctTypeIMinus (typeIDecoderMinusExact g g' g'') x := by
      unfold tctTypeIMinus
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext a; ring
    rw [hpull1, hpull2]
    unfold tctTypeI at hexact
    linarith
  · -- Part 3: Printed Eq. (A17) sign erratum witness on g(x) = x^3
    intro x hx1 hx2
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by
      intro u _; simpa using hasDerivAt_pow 3 u
    have hg' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * u) u := by
      intro u _; exact ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by ring)
    have hg'' : ContinuousOn (fun u : ℝ => 6 * u) (Set.Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous _).continuousOn
    have hLp : tctTypeIPlus
        (typeIDecoderPlusPrintedEq38 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u)) x =
        x ^ 3 + 1 := by
      have hp_scale : typeIDecoderPlusPrintedEq38 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u) =
          fun a => 2 * typeIDecoderPlusExact (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u) a := by
        funext a; unfold typeIDecoderPlusPrintedEq38 typeIDecoderPlusExact
        have hfun : (fun t : ℝ => 6 * (a - t) * (2 / (Real.pi * Real.sqrt t))) =
            (fun t : ℝ => 2 * (6 * (a - t) / (Real.pi * Real.sqrt t))) := by funext t; ring
        rw [hfun, intervalIntegral.integral_const_mul]; ring
      unfold tctTypeIPlus; rw [hp_scale]
      have hpull : (∫ a in (-1 : ℝ)..x,
          2 * typeIDecoderPlusExact (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u) a *
            Real.sqrt (x - a)) =
          2 * tctTypeIPlus (typeIDecoderPlusExact (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u)) x := by
        unfold tctTypeIPlus; rw [← intervalIntegral.integral_const_mul]; congr 1; funext a; ring
      rw [hpull, tctTypeIPlus_exact_eval hg hg' hg'' hx1 hx2]; ring
    have hPmA17_eval : ∀ a : ℝ, -1 < a →
        typeIDecoderMinusPrintedEqA17 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u) a =
          -(6 / Real.pi) / Real.sqrt (1 + a) +
            (24 / Real.pi) * Real.sqrt (1 + a) -
            (32 / Real.pi) * (Real.sqrt (1 + a)) ^ 3 := by
      intro a ha
      have ha1 : 0 < a + 1 := by linarith
      unfold typeIDecoderMinusPrintedEqA17
      have hint_mhalf : (∫ t in (0 : ℝ)..(a + 1), t ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt (1 + a) := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
          Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0)]
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          show a + 1 = 1 + a by ring]
        ring
      have hint_phalf : (∫ t in (0 : ℝ)..(a + 1), t ^ (1 / 2 : ℝ)) =
          (2 / 3 : ℝ) * (Real.sqrt (1 + a)) ^ 3 := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
          Real.zero_rpow (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0)]
        have h32' : (a + 1) ^ ((1 / 2 : ℝ) + 1) = (Real.sqrt (1 + a)) ^ 3 := by
          rw [Real.rpow_add ha1, Real.rpow_one, ← Real.sqrt_eq_rpow, show a + 1 = 1 + a by ring]
          have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
          calc Real.sqrt (1 + a) * (1 + a) = Real.sqrt (1 + a) * Real.sqrt (1 + a) ^ 2 := by rw [hsq]
            _ = Real.sqrt (1 + a) ^ 3 := by ring
        rw [h32']; ring
      have hconv_eq : (∫ t in (0 : ℝ)..(a + 1), 6 * (-t - a) * (2 / (Real.pi * Real.sqrt t))) =
          -(12 / Real.pi) * (∫ t in (0 : ℝ)..(a + 1), t ^ (1 / 2 : ℝ)) -
          (12 * a / Real.pi) * (∫ t in (0 : ℝ)..(a + 1), t ^ (-(1 / 2 : ℝ))) := by
        have hi1 : IntervalIntegrable (fun t : ℝ => -(12 / Real.pi) * t ^ (1 / 2 : ℝ))
            MeasureTheory.volume 0 (a + 1) :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
        have hi2 : IntervalIntegrable (fun t : ℝ => (12 * a / Real.pi) * t ^ (-(1 / 2 : ℝ)))
            MeasureTheory.volume 0 (a + 1) :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hi1 hi2]
        rw [intervalIntegral.integral_of_le (le_of_lt ha1),
          intervalIntegral.integral_of_le (le_of_lt ha1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
        have ht0 : 0 < t := ht.1
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht0)
        have hsqne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
        have hr1 : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
        have hr2 : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
          rw [Real.rpow_neg (le_of_lt ht0), ← Real.sqrt_eq_rpow]
        rw [hr1, hr2]
        field_simp [hpine, hsqne]
        nlinarith [hsq]
      rw [hconv_eq, hint_phalf, hint_mhalf]
      have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
      have ha_sub : a = Real.sqrt (1 + a) ^ 2 - 1 := by linarith
      have h1a : 1 + a = Real.sqrt (1 + a) ^ 2 := hsq.symm
      rw [ha_sub]
      field_simp [hpine]
      have hsq' : Real.sqrt (1 + (Real.sqrt (1 + a) ^ 2 - 1)) = Real.sqrt (1 + a) := by
        rw [show 1 + (Real.sqrt (1 + a) ^ 2 - 1) = Real.sqrt (1 + a) ^ 2 by ring,
          Real.sqrt_sq (Real.sqrt_nonneg _)]
      rw [hsq']
      have hsqne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      field_simp [hsqne]
      ring
    have hLm : tctTypeIMinus
        (typeIDecoderMinusPrintedEqA17 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u)) x =
        2 * x ^ 3 - 3 * x ^ 2 + 3 * x - 2 := by
      unfold tctTypeIMinus
      have hmx : -1 < -x := by linarith
      rw [intervalIntegral.integral_of_le (le_of_lt hmx),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : (∫ a in Set.Ioo (-1 : ℝ) (-x),
          typeIDecoderMinusPrintedEqA17 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u) a *
            Real.sqrt (-x - a)) =
          ∫ a in Set.Ioo (-1 : ℝ) (-x),
            ((-(6 / Real.pi) * (1 / Real.sqrt (1 + a) * Real.sqrt (-x - a)) +
              (24 / Real.pi) * (Real.sqrt (1 + a) * Real.sqrt (-x - a))) -
              (32 / Real.pi) * ((Real.sqrt (1 + a)) ^ 3 * Real.sqrt (-x - a))) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
        rw [hPmA17_eval a ha.1]; ring
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hmx)]
      have hi1 : IntervalIntegrable
          (fun a : ℝ => -(6 / Real.pi) * (1 / Real.sqrt (1 + a) * Real.sqrt (-x - a)))
          MeasureTheory.volume (-1) (-x) := by
        have h := integrableOn_Ioc_of_Ioo ((abel_inv_sqrt_integrable hmx).const_mul (-(6 / Real.pi)))
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hmx)).mpr ?_
        refine h.congr_fun (fun a _ => ?_) measurableSet_Ioc
        dsimp only; rw [show a - (-1 : ℝ) = 1 + a by ring]; ring
      have hi2 : IntervalIntegrable
          (fun a : ℝ => (24 / Real.pi) * (Real.sqrt (1 + a) * Real.sqrt (-x - a)))
          MeasureTheory.volume (-1) (-x) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable
          (fun a : ℝ => (32 / Real.pi) * ((Real.sqrt (1 + a)) ^ 3 * Real.sqrt (-x - a)))
          MeasureTheory.volume (-1) (-x) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      change -(6 / Real.pi) * tctTypeIPlus (fun a => 1 / Real.sqrt (1 + a)) (-x) +
        (24 / Real.pi) * tctTypeIPlus (fun a => Real.sqrt (1 + a)) (-x) -
        (32 / Real.pi) * tctTypeIPlus (fun a => (Real.sqrt (1 + a)) ^ 3) (-x) = _
      rw [tctTypeIPlus_inv_sqrt hmx, tctTypeIPlus_sqrt hmx, tctTypeIPlus_sqrt_cube hmx]
      field_simp [hpine]; ring
    unfold tctTypeI; rw [hLp, hLm]; ring
  · -- Part 4: Kernel non-uniqueness (Eqs. 40-41)
    intro Pplus Pminus PepsPlus PepsMinus x hp1 hp2 hm1 hm2 heq
    unfold tctTypeI tctTypeIPlus tctTypeIMinus at *
    have h1 : (∫ a in (-1 : ℝ)..x, (Pplus a + PepsPlus a) * Real.sqrt (x - a)) =
        (∫ a in (-1 : ℝ)..x, Pplus a * Real.sqrt (x - a)) +
        (∫ a in (-1 : ℝ)..x, PepsPlus a * Real.sqrt (x - a)) := by
      have hf : (fun a : ℝ => (Pplus a + PepsPlus a) * Real.sqrt (x - a)) =
          (fun a : ℝ => Pplus a * Real.sqrt (x - a) + PepsPlus a * Real.sqrt (x - a)) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_add hp1 hp2]
    have h2 : (∫ a in (-1 : ℝ)..(-x), (Pminus a - PepsMinus a) * Real.sqrt (-x - a)) =
        (∫ a in (-1 : ℝ)..(-x), Pminus a * Real.sqrt (-x - a)) -
        (∫ a in (-1 : ℝ)..(-x), PepsMinus a * Real.sqrt (-x - a)) := by
      have hf : (fun a : ℝ => (Pminus a - PepsMinus a) * Real.sqrt (-x - a)) =
          (fun a : ℝ => Pminus a * Real.sqrt (-x - a) - PepsMinus a * Real.sqrt (-x - a)) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_sub hm1 hm2]
    rw [h1, h2]; linarith
  · -- Part 5: Laplace transform sign erratum Eq. (A8)
    intro s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have hL1 : (∫ t in Set.Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-(s * t))) = 1 / s := by
      simpa only [one_mul] using integral_Ioi_exp_neg_mul hs
    have hLt : (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(s * t))) = 1 / s ^ 2 :=
      integral_Ioi_mul_exp_neg_mul hs
    rw [hL1, hLt]
    refine ⟨by field_simp [hsne]; ring, by field_simp [hsne]; ring,
      by field_simp [hsne]; ring, by field_simp [hsne]; ring⟩
  · -- Part 6: Exact Type-II (c = 0) inversion (corrected Eq. A21)
    intro g g' g'' hg hg' hg'' x hx1 hx2
    have hrat_cont : Continuous (fun a : ℝ => 2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) := by
      have hne : ∀ a : ℝ, (a ^ 2 + 1) ^ 3 ≠ 0 := fun a => pow_ne_zero 3 (by positivity)
      fun_prop (disch := exact hne)
    set A := remainderConstA g g'
    set B := remainderSlopeB g'
    have hLp : tctTypeIIPlus 0 (typeIIC0DecoderPlusExact g g' g'') x =
        A * (1 / 2 + x / (1 + x ^ 2)) + (B / 2) * ((1 + x) ^ 2 / 2) +
          (1 / 2 : ℝ) * (g x - g (-1) - (x + 1) * g' (-1)) := by
      unfold tctTypeIIPlus typeIIC0DecoderPlusExact
      have hf : (fun a : ℝ => (2 * A * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + B / 2 + g'' a / 2) *
          (x - a + 0)) =
          (fun a : ℝ => (A * ((2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (x - a)) +
            (B / 2) * (x - a)) + (1 / 2 : ℝ) * (g'' a * (x - a))) := by
        funext a; ring
      rw [hf]
      have hi1 : IntervalIntegrable
          (fun a : ℝ => A * ((2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (x - a)))
          MeasureTheory.volume (-1) x :=
        ((hrat_cont.mul (by fun_prop : Continuous (fun a : ℝ => x - a))).const_mul A).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun a : ℝ => (B / 2) * (x - a)) MeasureTheory.volume (-1) x :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun a : ℝ => (1 / 2 : ℝ) * (g'' a * (x - a)))
          MeasureTheory.volume (-1) x := by
        have hsub : Set.uIcc (-1 : ℝ) x ⊆ Set.Icc (-1 : ℝ) 1 := by
          rw [Set.uIcc_of_le hx1]; intro u hu; exact ⟨hu.1, le_trans hu.2 hx2⟩
        exact (((hg''.mono hsub).mul (continuous_const.sub continuous_id).continuousOn).const_mul
          (1 / 2 : ℝ)).intervalIntegrable
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, rational_kernel_typeII_int hx1 hx2,
        linear_kernel_typeII_int x, taylor_second_integral hg hg' hg'' hx1 hx2]
    have hLm : tctTypeIIMinus 0 (typeIIC0DecoderMinusExact g g' g'') x =
        A * (1 / 2 + (-x) / (1 + (-x) ^ 2)) - (B / 2) * ((1 - x) ^ 2 / 2) +
          (1 / 2 : ℝ) * (g x - g 1 - (x - 1) * g' 1) := by
      let h : ℝ → ℝ := fun u => g (-u)
      let h' : ℝ → ℝ := fun u => -g' (-u)
      let h'' : ℝ → ℝ := fun u => g'' (-u)
      have hh : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' u) u := fun u hu =>
        ((hg (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u (hasDerivAt_neg u)).congr_deriv
          (by dsimp only [h']; ring)
      have hh' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h' (h'' u) u := fun u hu =>
        (((hg' (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u (hasDerivAt_neg u)).fun_neg).congr_deriv
          (by dsimp only [h'']; ring)
      have hh'' : ContinuousOn h'' (Set.Icc (-1 : ℝ) 1) :=
        hg''.comp continuous_neg.continuousOn (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      unfold tctTypeIIMinus typeIIC0DecoderMinusExact
      have hf : (fun a : ℝ => (2 * A * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 - B / 2 + g'' (-a) / 2) *
          (-x - a + 0)) =
          (fun a : ℝ => (A * ((2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (-x - a)) -
            (B / 2) * (-x - a)) + (1 / 2 : ℝ) * (h'' a * (-x - a))) := by
        funext a; dsimp only [h'']; ring
      rw [hf]
      have hi1 : IntervalIntegrable
          (fun a : ℝ => A * ((2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (-x - a)))
          MeasureTheory.volume (-1) (-x) :=
        ((hrat_cont.mul (by fun_prop : Continuous (fun a : ℝ => -x - a))).const_mul A).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun a : ℝ => (B / 2) * (-x - a))
          MeasureTheory.volume (-1) (-x) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun a : ℝ => (1 / 2 : ℝ) * (h'' a * (-x - a)))
          MeasureTheory.volume (-1) (-x) := by
        have hsub : Set.uIcc (-1 : ℝ) (-x) ⊆ Set.Icc (-1 : ℝ) 1 := by
          rw [Set.uIcc_of_le (by linarith)]; intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩
        exact (((hh''.mono hsub).mul (continuous_const.sub continuous_id).continuousOn).const_mul
          (1 / 2 : ℝ)).intervalIntegrable
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, rational_kernel_typeII_int (by linarith) (by linarith),
        linear_kernel_typeII_int (-x), taylor_second_integral hh hh' hh'' (by linarith) (by linarith)]
      dsimp only [h, h']; simp only [neg_neg]; ring
    rw [hLp, hLm]
    have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    dsimp only [A, B, remainderConstA, remainderSlopeB]
    field_simp [hpos]
    ring
  · -- Part 7: Verbatim refutation of printed Eq. (A21) on g = 1, x, x^2
    intro x hx1 hx2
    refine ⟨?_, ?_, ?_⟩
    · unfold tctTypeIIPlus tctTypeIIMinus typeIIC0DecoderPlusPrintedEqA21
        typeIIC0DecoderMinusPrintedEqA21 remainderConstA remainderSlopeB
      have h1 : (fun a : ℝ => (2 * ((1 + 1) / 2 + (0 - 0) / 2) +
          2 * ((0 + 0) / 2) * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + 0) * (x - a + 0)) =
          (fun a : ℝ => 2 * (x - a)) := by funext a; ring
      have h2 : (fun a : ℝ => (2 * ((1 + 1) / 2 + (0 - 0) / 2) +
          2 * ((0 + 0) / 2) * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + 0) * (-x - a + 0)) =
          (fun a : ℝ => 2 * (-x - a)) := by funext a; ring
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        linear_kernel_typeII_int x, linear_kernel_typeII_int (-x)]; ring
    · unfold tctTypeIIPlus tctTypeIIMinus typeIIC0DecoderPlusPrintedEqA21
        typeIIC0DecoderMinusPrintedEqA21 remainderConstA remainderSlopeB
      have h1 : (fun a : ℝ => (2 * ((-1 + 1) / 2 + (1 - 1) / 2) +
          2 * ((1 + 1) / 2) * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + 0) * (x - a + 0)) =
          (fun a : ℝ => (2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (x - a)) := by funext a; ring
      have h2 : (fun a : ℝ => (2 * ((-1 + 1) / 2 + (1 - 1) / 2) +
          2 * ((1 + 1) / 2) * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + 0) * (-x - a + 0)) =
          (fun a : ℝ => (2 * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3) * (-x - a)) := by funext a; ring
      rw [h1, h2, rational_kernel_typeII_int hx1 hx2,
        rational_kernel_typeII_int (by linarith) (by linarith)]
      have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    · unfold tctTypeIIPlus tctTypeIIMinus typeIIC0DecoderPlusPrintedEqA21
        typeIIC0DecoderMinusPrintedEqA21 remainderConstA remainderSlopeB
      have h1 : (fun a : ℝ => (2 * (((-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2 +
          (2 * (-1) - 2 * 1) / 2) + 2 * ((2 * (-1) + 2 * 1) / 2) * a * (a ^ 2 - 3) /
          (a ^ 2 + 1) ^ 3 + 2) * (x - a + 0)) = (fun _ => 0) := by funext a; ring
      have h2 : (fun a : ℝ => (2 * (((-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2 +
          (2 * (-1) - 2 * 1) / 2) + 2 * ((2 * (-1) + 2 * 1) / 2) * a * (a ^ 2 - 3) /
          (a ^ 2 + 1) ^ 3 + 2) * (-x - a + 0)) = (fun _ => 0) := by funext a; ring
      rw [h1, h2]; simp
  · -- Part 8: Exact Type-II (c > 0) exponential convolution inversion Eq. (A22)
    intro c h h' h'' hc hh0 hh'0 hh hh' hh'' x hx1 hx2
    by_cases hxe : x = -1
    · subst hxe; unfold tctTypeIIPlus; simp [hh0]
    have hxlt : -1 < x := lt_of_le_of_ne hx1 (Ne.symm hxe)
    have hcne : c ≠ 0 := ne_of_gt hc
    have hexp_kern : ∀ u : ℝ,
        (1 / c) * (∫ a in u..x, Real.exp (-((a - u) / c)) * (x - a + c)) = x - u := by
      intro u
      have hF : ∀ a ∈ Set.uIcc u x,
          HasDerivAt (fun t : ℝ => -(x - t) * Real.exp (-((t - u) / c)))
            ((1 / c) * (Real.exp (-((a - u) / c)) * (x - a + c))) a := by
        intro a _
        have hd1 : HasDerivAt (fun t : ℝ => -(x - t)) 1 a := by
          simpa using ((hasDerivAt_const a x).fun_sub (hasDerivAt_id' a)).fun_neg
        have hd2 : HasDerivAt (fun t : ℝ => -((t - u) / c)) (-(1 / c)) a := by
          simpa using (((hasDerivAt_id' a).sub_const u).div_const c).fun_neg
        have hd3 : HasDerivAt (fun t : ℝ => Real.exp (-((t - u) / c)))
            (Real.exp (-((a - u) / c)) * -(1 / c)) a := hd2.exp
        exact (hd1.fun_mul hd3).congr_deriv (by field_simp [hcne]; ring)
      have hint : IntervalIntegrable
          (fun a : ℝ => (1 / c) * (Real.exp (-((a - u) / c)) * (x - a + c)))
          MeasureTheory.volume u x :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
      rw [intervalIntegral.integral_const_mul] at hval
      simp only [sub_self, zero_div, neg_zero, Real.exp_zero, zero_mul,
        mul_one, zero_sub, neg_neg] at hval
      linarith
    set S : Set ℝ := Set.Ioo (-1 : ℝ) x
    set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict S
    have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu => ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) hx2⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn hh'' with ⟨M0, hM0⟩
    set M := max M0 0
    have hMnn : 0 ≤ M := le_max_right M0 0
    have hMbdd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |h'' u| ≤ M :=
      fun u hu => le_trans (by simpa [Real.norm_eq_abs] using hM0 u hu) (le_max_left M0 0)
    let F : ℝ → ℝ → ℝ := fun a u =>
      if u < a then (1 / c) * Real.exp (-((a - u) / c)) * h'' u * (x - a + c) else 0
    have hinner : ∀ a ∈ S,
        typeIICPosDecoderPlusEqA22 c h'' a * (x - a + c) = ∫ u : ℝ, F a u ∂μ := by
      intro a ha
      unfold typeIICPosDecoderPlusEqA22
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => Real.exp (-((a - u) / c)) * h'' u) a (a := (0 : ℝ)) (b := a + 1)
      have hsub1 : a - (a + 1) = -1 := by ring
      have hsub2 : a - 0 = a := by ring
      rw [hsub1, hsub2] at hcomp
      have hcomp' : (∫ t in (0 : ℝ)..(a + 1), Real.exp (-(t / c)) * h'' (a - t)) =
          ∫ u in (-1 : ℝ)..a, Real.exp (-((a - u) / c)) * h'' u := by
        have harg : (fun t : ℝ => Real.exp (-((a - (a - t)) / c)) * h'' (a - t)) =
            (fun t : ℝ => Real.exp (-(t / c)) * h'' (a - t)) := by
          funext t; congr 3; ring
        rw [← harg]; exact hcomp
      rw [hcomp', mul_assoc, mul_comm (∫ u in (-1 : ℝ)..a, _), ← mul_assoc,
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (le_of_lt ha.1), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hIoo_eq : Set.Ioo (-1 : ℝ) a = S ∩ Set.Iio a := by
        ext u; simp only [S, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 ha.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      rw [hIoo_eq, Set.inter_comm, ← MeasureTheory.Measure.restrict_restrict measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
      by_cases hua : u < a
      · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hua), F, if_pos hua]; ring
      · simp only [Set.indicator_of_notMem (show u ∉ Set.Iio a from hua), F, if_neg hua]
    have hF_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
      have hh''_ae : AEMeasurable (fun p : ℝ × ℝ => h'' p.2) (μ.prod μ) :=
        ((hh''.mono hS_sub).aemeasurable measurableSet_Ioo).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hk1_ae : AEMeasurable
          (fun p : ℝ × ℝ => (1 / c) * Real.exp (-((p.1 - p.2) / c))) (μ.prod μ) :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ => (1 / c) * Real.exp (-((p.1 - p.2) / c)))).measurable.aemeasurable
      have hk2_ae : AEMeasurable (fun p : ℝ × ℝ => x - p.1 + c) (μ.prod μ) :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ => x - p.1 + c)).measurable.aemeasurable
      have hF_eq : Function.uncurry F =
          Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ((1 / c) * Real.exp (-((p.1 - p.2) / c))) * h'' p.2 * (x - p.1 + c)) := by
        funext p; dsimp only [Function.uncurry, F]
        by_cases hlt : p.2 < p.1
        · simp [hlt]
        · simp [hlt]
      rw [hF_eq]
      exact (((hk1_ae.mul hh''_ae).mul hk2_ae).indicator
        (measurableSet_lt measurable_snd measurable_fst)).aestronglyMeasurable
    have hF_int : MeasureTheory.Integrable (Function.uncurry F) (μ.prod μ) := by
      have hfin_μ : MeasureTheory.IsFiniteMeasure μ := by
        constructor; simp only [μ, MeasureTheory.Measure.restrict_apply_univ, S, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      have hdom := MeasureTheory.integrable_const (μ := μ.prod μ) ((1 / c) * M * (x + 1 + c))
      refine hdom.mono' hF_meas ?_
      have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ S ×ˢ S := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact MeasureTheory.ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hprod_ae] with p hp
      dsimp only [Function.uncurry, F]
      split_ifs with hlt
      · have hxc_pos : 0 < x - p.1 + c := by linarith [hp.1.2, hc]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (div_pos one_pos hc), abs_of_pos (Real.exp_pos _), abs_of_pos hxc_pos]
        have hexp_le : Real.exp (-((p.1 - p.2) / c)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have : 0 < (p.1 - p.2) / c := div_pos (sub_pos.mpr hlt) hc; linarith)
        have hM_le : |h'' p.2| ≤ M := hMbdd p.2 (hS_sub hp.2)
        have hx_le : x - p.1 + c ≤ x + 1 + c := by linarith [hp.1.1]
        have h1 : (1 / c) * Real.exp (-((p.1 - p.2) / c)) * |h'' p.2| ≤ (1 / c) * 1 * M := by
          gcongr
        have h2 : 0 ≤ (1 / c) * Real.exp (-((p.1 - p.2) / c)) * |h'' p.2| := by positivity
        nlinarith [div_pos one_pos hc]
      · rw [norm_zero]
        have hxc : 0 < x + 1 + c := by linarith
        positivity
    unfold tctTypeIIPlus
    rw [intervalIntegral.integral_of_le (le_of_lt hxlt), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
      MeasureTheory.integral_integral_swap hF_int]
    have houter : (∫ u : ℝ, ∫ a : ℝ, F a u ∂μ ∂μ) = ∫ u in S, h'' u * (x - u) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      have hset : S ∩ Set.Ioi u = Set.Ioo u x := by
        ext a; simp only [S, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans hu.1 h1, h2⟩, h1⟩⟩
      have hfun : (fun a : ℝ => F a u) =
          Set.indicator (Set.Ioi u)
            (fun a => (h'' u * (1 / c)) * (Real.exp (-((a - u) / c)) * (x - a + c))) := by
        funext a
        by_cases hua : u < a
        · simp only [F, if_pos hua, Set.indicator_of_mem (Set.mem_Ioi.mpr hua)]; ring
        · simp only [F, if_neg hua, Set.indicator_of_notMem (show a ∉ Set.Ioi u from hua)]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioi,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, hset,
        MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hu.2), mul_assoc, hexp_kern u]
    rw [houter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hxlt),
      taylor_second_integral hh hh' hh'' hx1 hx2, hh0, hh'0]
    ring

/-! ## Shared Inner `a`-Integral Helpers for 1D/2D/3D Decoders -/

private lemma tct_rho_0 {z : ℝ} (hz : -1 < z) :
    tctTypeIPlus interceptDensityEq58 z = (Real.pi / (4 * Real.sqrt 2)) * (1 + z) := by
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold tctTypeIPlus interceptDensityEq58
  have hf : (fun a : ℝ => 1 / (2 * Real.sqrt 2 * Real.sqrt (1 + a)) * Real.sqrt (z - a)) =
      (fun a : ℝ => (1 / (2 * Real.sqrt 2)) * (1 / Real.sqrt (1 + a) * Real.sqrt (z - a))) := by
    funext a; ring
  rw [hf, intervalIntegral.integral_const_mul]
  change (1 / (2 * Real.sqrt 2)) * tctTypeIPlus (fun a => 1 / Real.sqrt (1 + a)) z = _
  rw [tctTypeIPlus_inv_sqrt hz]; field_simp [hs2ne]; ring

private lemma tct_rho_1 {z : ℝ} (hz : -1 < z) :
    tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) z =
      (Real.pi / (16 * Real.sqrt 2)) * (1 + z) ^ 2 := by
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold tctTypeIPlus interceptDensityEq58
  rw [intervalIntegral.integral_of_le (le_of_lt hz), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ a in Set.Ioo (-1 : ℝ) z,
      (1 + a) * (1 / (2 * Real.sqrt 2 * Real.sqrt (1 + a))) * Real.sqrt (z - a)) =
      ∫ a in Set.Ioo (-1 : ℝ) z,
        (1 / (2 * Real.sqrt 2)) * (Real.sqrt (1 + a) * Real.sqrt (z - a)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
    have hpos : 0 < 1 + a := by linarith [ha.1]
    have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hs2ne, hne]; rw [hsq]
  rw [hcongr, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt hz)]
  change (1 / (2 * Real.sqrt 2)) * tctTypeIPlus (fun a => Real.sqrt (1 + a)) z = _
  rw [tctTypeIPlus_sqrt hz]; field_simp [hs2ne]; ring

private lemma tct_rho_2 {z : ℝ} (hz : -1 < z) :
    tctTypeIPlus (fun a => (1 + a) ^ 2 * interceptDensityEq58 a) z =
      (Real.pi / (32 * Real.sqrt 2)) * (1 + z) ^ 3 := by
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold tctTypeIPlus interceptDensityEq58
  rw [intervalIntegral.integral_of_le (le_of_lt hz), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ a in Set.Ioo (-1 : ℝ) z,
      (1 + a) ^ 2 * (1 / (2 * Real.sqrt 2 * Real.sqrt (1 + a))) * Real.sqrt (z - a)) =
      ∫ a in Set.Ioo (-1 : ℝ) z,
        (1 / (2 * Real.sqrt 2)) * ((Real.sqrt (1 + a)) ^ 3 * Real.sqrt (z - a)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
    have hpos : 0 < 1 + a := by linarith [ha.1]
    have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hs2ne, hne]
    rw [show Real.sqrt (1 + a) ^ 4 = (Real.sqrt (1 + a) ^ 2) ^ 2 by ring, hsq]
  rw [hcongr, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt hz)]
  change (1 / (2 * Real.sqrt 2)) * tctTypeIPlus (fun a => (Real.sqrt (1 + a)) ^ 3) z = _
  rw [tctTypeIPlus_sqrt_cube hz]; field_simp [hs2ne]; ring

private lemma integrable_rho_0 {z : ℝ} (hz : -1 < z) :
    IntervalIntegrable (fun a : ℝ => interceptDensityEq58 a * Real.sqrt (z - a))
      MeasureTheory.volume (-1) z := by
  have h := integrableOn_Ioc_of_Ioo ((abel_inv_sqrt_integrable hz).const_mul (1 / (2 * Real.sqrt 2)))
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mpr ?_
  refine h.congr_fun (fun a _ => ?_) measurableSet_Ioc
  dsimp only; unfold interceptDensityEq58; rw [show a - (-1 : ℝ) = 1 + a by ring]; ring

private lemma integrable_rho_1 {z : ℝ} (hz : -1 < z) :
    IntervalIntegrable (fun a : ℝ => (1 + a) * interceptDensityEq58 a * Real.sqrt (z - a))
      MeasureTheory.volume (-1) z := by
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : IntervalIntegrable
      (fun a : ℝ => (1 / (2 * Real.sqrt 2)) * (Real.sqrt (1 + a) * Real.sqrt (z - a)))
      MeasureTheory.volume (-1) z :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hIoo : MeasureTheory.IntegrableOn
      (fun a : ℝ => (1 + a) * interceptDensityEq58 a * Real.sqrt (z - a))
      (Set.Ioo (-1 : ℝ) z) MeasureTheory.volume := by
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mp hc).mono_set
      Set.Ioo_subset_Ioc_self).congr_fun (fun a ha => ?_) measurableSet_Ioo
    unfold interceptDensityEq58
    have hpos : 0 < 1 + a := by linarith [ha.1]
    have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hs2ne, hne]; rw [hsq]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mpr (integrableOn_Ioc_of_Ioo hIoo)

private lemma integrable_rho_2 {z : ℝ} (hz : -1 < z) :
    IntervalIntegrable (fun a : ℝ => (1 + a) ^ 2 * interceptDensityEq58 a * Real.sqrt (z - a))
      MeasureTheory.volume (-1) z := by
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : IntervalIntegrable
      (fun a : ℝ => (1 / (2 * Real.sqrt 2)) * ((Real.sqrt (1 + a)) ^ 3 * Real.sqrt (z - a)))
      MeasureTheory.volume (-1) z :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hIoo : MeasureTheory.IntegrableOn
      (fun a : ℝ => (1 + a) ^ 2 * interceptDensityEq58 a * Real.sqrt (z - a))
      (Set.Ioo (-1 : ℝ) z) MeasureTheory.volume := by
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mp hc).mono_set
      Set.Ioo_subset_Ioc_self).congr_fun (fun a ha => ?_) measurableSet_Ioo
    unfold interceptDensityEq58
    have hpos : 0 < 1 + a := by linarith [ha.1]
    have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hs2ne, hne]
    rw [show Real.sqrt (1 + a) ^ 4 = (Real.sqrt (1 + a) ^ 2) ^ 2 by ring, hsq]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mpr (integrableOn_Ioc_of_Ioo hIoo)

/-! ## Theorem 3: O(1/N) Convergence Rates & Neural Integrator Weight Surfaces -/

private lemma iid_mean_and_variance {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (N : ℕ) (Y : Fin N → Ω → ℝ) (g v : ℝ)
    (hN : 0 < N)
    (hLp : ∀ i, MeasureTheory.MemLp (Y i) 2 μ)
    (hind : ∀ i j, i ≠ j → ProbabilityTheory.IndepFun (Y i) (Y j) μ)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = g)
    (hvar : ∀ i, ProbabilityTheory.variance (Y i) μ = v) :
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω ∂μ = g) ∧
    (∫ ω, ((1 / (N : ℝ)) * (∑ i : Fin N, Y i ω) - g) ^ 2 ∂μ = v / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hint_i : ∀ i, MeasureTheory.Integrable (Y i) μ :=
    fun i => (hLp i).integrable one_le_two
  have hmean_sum : (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω ∂μ) = g := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne]
  have hpair : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise
      (fun i j => ProbabilityTheory.IndepFun (Y i) (Y j) μ) :=
    fun i _ j _ hij => hind i j hij
  have hvar_sum : ProbabilityTheory.variance (fun ω => ∑ i : Fin N, Y i ω) μ = (N : ℝ) * v := by
    have hsum_eq : (fun ω => ∑ i : Fin N, Y i ω) = ∑ i : Fin N, Y i := by funext ω; simp
    rw [hsum_eq, ProbabilityTheory.IndepFun.variance_sum (fun i _ => hLp i) hpair]
    simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLp_avg : MeasureTheory.MemLp (fun ω => (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω) 2 μ :=
    (MeasureTheory.memLp_finsetSum Finset.univ (fun i _ => hLp i)).const_mul (1 / (N : ℝ))
  have hvar_avg : ProbabilityTheory.variance (fun ω => (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω) μ =
      v / (N : ℝ) := by
    rw [ProbabilityTheory.variance_const_mul, hvar_sum]
    field_simp [hNne]
  refine ⟨hmean_sum, ?_⟩
  rw [← hvar_avg, ProbabilityTheory.variance_eq_integral hLp_avg.aestronglyMeasurable.aemeasurable,
    hmean_sum]

theorem solution_convergence_rates_and_neural_integrator_weight_surfaces :
    StatementConvergenceRatesAndNeuralIntegratorWeightSurfaces := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Multivariable O(1/N) MSE (Eq. 51)
    intro Ω _ μ _ N Y g v hN hLp hind hmean hvar
    exact iid_mean_and_variance μ N Y g v hN hLp hind hmean hvar
  · -- Part 2: Single-variable ON/OFF 2/N MSE (Eq. 42)
    intro Ω _ μ _ m Xp Xm gp gm vp vm hm hLpp hLpm hindp hindm hindpm hmp hmm hvp hvm
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rcases iid_mean_and_variance μ m Xp gp vp hm hLpp hindp hmp hvp with ⟨hmeanp, hvarp⟩
    rcases iid_mean_and_variance μ m Xm gm vm hm hLpm hindm hmm hvm with ⟨hmeanm, hvarm⟩
    let Sp : Ω → ℝ := fun ω => (1 / (m : ℝ)) * ∑ i : Fin m, Xp i ω
    let Sm : Ω → ℝ := fun ω => (1 / (m : ℝ)) * ∑ i : Fin m, Xm i ω
    have hLp_sp : MeasureTheory.MemLp Sp 2 μ :=
      (MeasureTheory.memLp_finsetSum Finset.univ (fun i _ => hLpp i)).const_mul (1 / (m : ℝ))
    have hLp_sm : MeasureTheory.MemLp Sm 2 μ :=
      (MeasureTheory.memLp_finsetSum Finset.univ (fun i _ => hLpm i)).const_mul (1 / (m : ℝ))
    have hind_sp_sm : ProbabilityTheory.IndepFun Sp Sm μ := by
      have hmeas_mul : Measurable (fun z : ℝ => (1 / (m : ℝ)) * z) :=
        measurable_const.mul measurable_id
      exact hindpm.comp hmeas_mul hmeas_mul
    have hmean_tot : (∫ ω, (Sp ω + Sm ω) ∂μ) = gp + gm := by
      rw [MeasureTheory.integral_add (hLp_sp.integrable one_le_two) (hLp_sm.integrable one_le_two)]
      exact congrArg₂ (· + ·) hmeanp hmeanm
    have hvar_tot : ProbabilityTheory.variance (Sp + Sm) μ =
        (2 / ((2 * m : ℕ) : ℝ)) * (vp + vm) := by
      rw [hind_sp_sm.variance_add hLp_sp hLp_sm,
        ProbabilityTheory.variance_eq_integral hLp_sp.aestronglyMeasurable.aemeasurable,
        ProbabilityTheory.variance_eq_integral hLp_sm.aestronglyMeasurable.aemeasurable,
        hmeanp, hmeanm, hvarp, hvarm]
      push_cast; field_simp [hmne]
    refine ⟨hmean_tot, ?_⟩
    have hadd_lp := hLp_sp.add hLp_sm
    have hveq := ProbabilityTheory.variance_eq_integral hadd_lp.aestronglyMeasurable.aemeasurable
    have hmean_tot' : (∫ ω, (Sp + Sm) ω ∂μ) = gp + gm := hmean_tot
    change (∫ ω, ((Sp + Sm) ω - (gp + gm)) ^ 2 ∂μ) = _
    rw [← hmean_tot', ← hveq, hvar_tot]
  · -- Part 3: Regularized cost C(gamma_N) -> 0 at rate O(1/N) (Eqs. 44-45)
    intro vInt lam eGamSq _ _ _
    have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (vInt + lam * eGamSq)
    simp only [mul_zero] at h2
    refine h2.congr (fun N => ?_)
    simp [div_eq_mul_inv]
  · -- Part 4: Normalization of intercept PDF Eq. (58)
    unfold interceptDensityEq58
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ a in Set.Ioo (-1 : ℝ) 1, 1 / (2 * Real.sqrt 2 * Real.sqrt (1 + a))) =
        ∫ a in Set.Ioo (-1 : ℝ) 1, (1 / (2 * Real.sqrt 2)) * (a - (-1 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
      have hpos : 0 < 1 + a := by linarith [ha.1]
      rw [show a - (-1 : ℝ) = 1 + a by ring, Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-1 : ℝ)]
    norm_num
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0)]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs2ne]
    ring
  · -- Part 5: All 3 Neural Integrators + Eq. (65), (70), (71)/(75) errata
    intro N M x hN hM hx1 hx2
    have hNne : N ≠ 0 := ne_of_gt hN
    have hMne : M ≠ 0 := ne_of_gt hM
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hmx : -1 < -x := by linarith
    have heps_tct : ∀ z : ℝ, -1 < z →
        tctTypeIPlus (fun a => (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)) z =
          (5 * Real.pi / 32) * (1 - z ^ 2) ^ 2 := by
      intro z hz
      unfold tctTypeIPlus
      rw [intervalIntegral.integral_of_le (le_of_lt hz), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : (∫ a in Set.Ioo (-1 : ℝ) z,
          (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a) * Real.sqrt (z - a)) =
          ∫ a in Set.Ioo (-1 : ℝ) z,
            ((4 * ((1 + a) ^ 2 * Real.sqrt (1 + a) * Real.sqrt (z - a)) -
              10 * ((Real.sqrt (1 + a)) ^ 3 * Real.sqrt (z - a))) +
              5 * (Real.sqrt (1 + a) * Real.sqrt (z - a))) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
        have ha1 : 0 ≤ 1 + a := by linarith [ha.1]
        have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt ha1
        have hcube : Real.sqrt (1 + a) ^ 3 = (1 + a) * Real.sqrt (1 + a) := by
          calc Real.sqrt (1 + a) ^ 3 = Real.sqrt (1 + a) ^ 2 * Real.sqrt (1 + a) := by ring
            _ = (1 + a) * Real.sqrt (1 + a) := by rw [hsq]
        rw [hcube]; ring
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hz)]
      rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      change 4 * tctTypeIPlus (fun a => (1 + a) ^ 2 * Real.sqrt (1 + a)) z -
        10 * tctTypeIPlus (fun a => (Real.sqrt (1 + a)) ^ 3) z +
        5 * tctTypeIPlus (fun a => Real.sqrt (1 + a)) z = _
      rw [tctTypeIPlus_sq_sqrt hz, tctTypeIPlus_sqrt_cube hz, tctTypeIPlus_sqrt hz]
      ring
    have hrho_eps : ∀ z : ℝ, -1 < z →
        tctTypeIPlus (fun a => (1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a) z =
          (5 * Real.pi / (64 * Real.sqrt 2)) * (1 - z ^ 2) ^ 2 := by
      intro z hz
      unfold tctTypeIPlus interceptDensityEq58
      rw [intervalIntegral.integral_of_le (le_of_lt hz), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : (∫ a in Set.Ioo (-1 : ℝ) z,
          (1 + a) * (4 * a ^ 2 - 2 * a - 1) * (1 / (2 * Real.sqrt 2 * Real.sqrt (1 + a))) *
            Real.sqrt (z - a)) =
          ∫ a in Set.Ioo (-1 : ℝ) z,
            (1 / (2 * Real.sqrt 2)) * ((4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a) * Real.sqrt (z - a)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
        have hpos : 0 < 1 + a := by linarith [ha.1]
        have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (le_of_lt hpos)
        have hne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        field_simp [hs2ne, hne]; rw [hsq]; ring
      rw [hcongr, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hz)]
      change (1 / (2 * Real.sqrt 2)) *
        tctTypeIPlus (fun a => (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)) z = _
      rw [heps_tct z hz]; field_simp [hs2ne]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Integrator 1 (Eq. 63): sum = x
      unfold expect1DIntegrator integrator1Decoder tctTypeIPlus tctTypeIMinus
      have hf1 : (fun a : ℝ => 1 * (4 * Real.sqrt 2 / (N * M * Real.pi)) * M *
          interceptDensityEq58 a * Real.sqrt (x - a)) =
          (fun a : ℝ => (4 * Real.sqrt 2 * M / (N * M * Real.pi)) *
            (interceptDensityEq58 a * Real.sqrt (x - a))) := by funext a; ring
      have hf2 : (fun a : ℝ => -1 * (4 * Real.sqrt 2 / (N * M * Real.pi)) * M *
          interceptDensityEq58 a * Real.sqrt (-x - a)) =
          (fun a : ℝ => -(4 * Real.sqrt 2 * M / (N * M * Real.pi)) *
            (interceptDensityEq58 a * Real.sqrt (-x - a))) := by funext a; ring
      rw [hf1, hf2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change (N / 2) * ((4 * Real.sqrt 2 * M / (N * M * Real.pi)) * tctTypeIPlus interceptDensityEq58 x) +
        (N / 2) * (-(4 * Real.sqrt 2 * M / (N * M * Real.pi)) * tctTypeIPlus interceptDensityEq58 (-x)) = x
      rw [tct_rho_0 hx1, tct_rho_0 hmx]
      field_simp [hNne, hMne, hpine, hs2ne]; ring
    · -- Exact P_eps ON
      unfold integrator2EpsWeightedExact tctTypeIPlus
      have hf : (fun a : ℝ => (32 / (5 * Real.pi * M)) * (4 * a ^ 2 - 2 * a - 1) *
          Real.sqrt (1 + a) * Real.sqrt (x - a)) =
          (fun a : ℝ => (32 / (5 * Real.pi * M)) *
            ((4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a) * Real.sqrt (x - a))) := by funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change M * ((32 / (5 * Real.pi * M)) *
        tctTypeIPlus (fun a => (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)) x) = _
      rw [heps_tct x hx1]; field_simp [hMne, hpine]
    · -- Exact P_eps OFF
      unfold integrator2EpsWeightedExact tctTypeIMinus
      have hf : (fun a : ℝ => (32 / (5 * Real.pi * M)) * (4 * a ^ 2 - 2 * a - 1) *
          Real.sqrt (1 + a) * Real.sqrt (-x - a)) =
          (fun a : ℝ => (32 / (5 * Real.pi * M)) *
            ((4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a) * Real.sqrt (-x - a))) := by funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change M * ((32 / (5 * Real.pi * M)) *
        tctTypeIPlus (fun a => (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)) (-x)) = _
      rw [heps_tct (-x) hmx]; field_simp [hMne, hpine]
    · -- Printed Eq. (65) pi^2 inflation
      unfold integrator2EpsWeightedPrintedEq65 tctTypeIPlus
      have hf : (fun a : ℝ => (32 * Real.pi / (5 * M)) * (4 * a ^ 2 - 2 * a - 1) *
          Real.sqrt (1 + a) * Real.sqrt (x - a)) =
          (fun a : ℝ => (32 * Real.pi / (5 * M)) *
            ((4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a) * Real.sqrt (x - a))) := by funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change M * ((32 * Real.pi / (5 * M)) *
        tctTypeIPlus (fun a => (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)) x) = _
      rw [heps_tct x hx1]; field_simp [hMne]
    · -- Integrator 2 (Eq. 67): sum = x
      unfold expect1DIntegrator integrator2Decoder integrator1Decoder tctTypeIPlus tctTypeIMinus
      set c1 : ℝ := 4 * Real.sqrt 2 * M / (N * M * Real.pi)
      set c2 : ℝ := 64 * Real.sqrt 2 * M / (5 * M * Real.pi * N)
      have hi_rho_eps : ∀ z : ℝ, -1 < z →
          IntervalIntegrable
            (fun a : ℝ => (1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a * Real.sqrt (z - a))
            MeasureTheory.volume (-1) z := by
        intro z hz
        have hc : IntervalIntegrable
            (fun a : ℝ => (1 / (2 * Real.sqrt 2)) * ((4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a) * Real.sqrt (z - a)))
            MeasureTheory.volume (-1) z :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hIoo : MeasureTheory.IntegrableOn
            (fun a : ℝ => (1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a * Real.sqrt (z - a))
            (Set.Ioo (-1 : ℝ) z) MeasureTheory.volume := by
          refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mp hc).mono_set
            Set.Ioo_subset_Ioc_self).congr_fun (fun a ha => ?_) measurableSet_Ioo
          unfold interceptDensityEq58
          have hpos : 0 < 1 + a := by linarith [ha.1]
          have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (le_of_lt hpos)
          have hne : Real.sqrt (1 + a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
          field_simp [hs2ne, hne]; rw [hsq]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hz)).mpr (integrableOn_Ioc_of_Ioo hIoo)
      have hf1 : (fun a : ℝ => (1 * (4 * Real.sqrt 2 / (N * M * Real.pi)) +
          1 * (64 * Real.sqrt 2 / (5 * M * Real.pi * N)) * (1 + a) * (4 * a ^ 2 - 2 * a - 1)) * M *
          interceptDensityEq58 a * Real.sqrt (x - a)) =
          (fun a : ℝ => c1 * (interceptDensityEq58 a * Real.sqrt (x - a)) +
            c2 * ((1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a * Real.sqrt (x - a))) := by
        funext a; dsimp only [c1, c2]; ring
      have hf2 : (fun a : ℝ => (-1 * (4 * Real.sqrt 2 / (N * M * Real.pi)) +
          -1 * (64 * Real.sqrt 2 / (5 * M * Real.pi * N)) * (1 + a) * (4 * a ^ 2 - 2 * a - 1)) * M *
          interceptDensityEq58 a * Real.sqrt (-x - a)) =
          (fun a : ℝ => (-c1) * (interceptDensityEq58 a * Real.sqrt (-x - a)) +
            (-c2) * ((1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a * Real.sqrt (-x - a))) := by
        funext a; dsimp only [c1, c2]; ring
      rw [hf1, hf2,
        intervalIntegral.integral_add ((integrable_rho_0 hx1).const_mul c1) ((hi_rho_eps x hx1).const_mul c2),
        intervalIntegral.integral_add ((integrable_rho_0 hmx).const_mul (-c1)) ((hi_rho_eps (-x) hmx).const_mul (-c2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change (N / 2) * (c1 * tctTypeIPlus interceptDensityEq58 x +
          c2 * tctTypeIPlus (fun a => (1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a) x) +
        (N / 2) * ((-c1) * tctTypeIPlus interceptDensityEq58 (-x) +
          (-c2) * tctTypeIPlus (fun a => (1 + a) * (4 * a ^ 2 - 2 * a - 1) * interceptDensityEq58 a) (-x)) = x
      rw [tct_rho_0 hx1, tct_rho_0 hmx, hrho_eps x hx1, hrho_eps (-x) hmx]
      dsimp only [c1, c2]; field_simp [hNne, hMne, hpine, hs2ne]; ring
    · -- Exact Eq. (70) weighted decoder
      unfold integrator3WeightedExact tctTypeIPlus
      have hf : (fun a : ℝ => (2 / (M * Real.pi)) * Real.sqrt (1 + a) * Real.sqrt (x - a)) =
          (fun a : ℝ => (2 / (M * Real.pi)) * (Real.sqrt (1 + a) * Real.sqrt (x - a))) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change M * ((2 / (M * Real.pi)) * tctTypeIPlus (fun a => Real.sqrt (1 + a)) x) = _
      rw [tctTypeIPlus_sqrt hx1]; field_simp [hMne, hpine]; ring
    · -- Printed Eq. (70) weighted decoder (half of exact)
      unfold integrator3WeightedPrintedEq70 tctTypeIPlus
      have hf : (fun a : ℝ => (1 / (M * Real.pi)) * Real.sqrt (1 + a) * Real.sqrt (x - a)) =
          (fun a : ℝ => (1 / (M * Real.pi)) * (Real.sqrt (1 + a) * Real.sqrt (x - a))) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change M * ((1 / (M * Real.pi)) * tctTypeIPlus (fun a => Real.sqrt (1 + a)) x) = _
      rw [tctTypeIPlus_sqrt hx1]; field_simp [hMne, hpine]
    · -- Corrected Integrator 3 decoder (4x printed Eq. 71): sum = x
      unfold expect1DIntegrator integrator3DecoderExact tctTypeIPlus tctTypeIMinus
      have hf1 : (fun a : ℝ => 1 * (8 * Real.sqrt 2 * (1 + a) / (M * N * Real.pi)) * M *
          interceptDensityEq58 a * Real.sqrt (x - a)) =
          (fun a : ℝ => (8 * Real.sqrt 2 * M / (M * N * Real.pi)) *
            ((1 + a) * interceptDensityEq58 a * Real.sqrt (x - a))) := by funext a; ring
      have hf2 : (fun a : ℝ => -1 * (8 * Real.sqrt 2 * (1 + a) / (M * N * Real.pi)) * M *
          interceptDensityEq58 a * Real.sqrt (-x - a)) =
          (fun a : ℝ => -(8 * Real.sqrt 2 * M / (M * N * Real.pi)) *
            ((1 + a) * interceptDensityEq58 a * Real.sqrt (-x - a))) := by funext a; ring
      rw [hf1, hf2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change (N / 2) * ((8 * Real.sqrt 2 * M / (M * N * Real.pi)) *
          tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) x) +
        (N / 2) * (-(8 * Real.sqrt 2 * M / (M * N * Real.pi)) *
          tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) (-x)) = x
      rw [tct_rho_1 hx1, tct_rho_1 hmx]
      field_simp [hNne, hMne, hpine, hs2ne]; ring
    · -- Printed Eq. (71)/(75) Integrator 3 decoder: sum = x / 4!
      unfold expect1DIntegrator integrator3DecoderPrintedEq71 tctTypeIPlus tctTypeIMinus
      have hf1 : (fun a : ℝ => 1 * (2 * Real.sqrt 2 * (1 + a) / (M * N * Real.pi)) * M *
          interceptDensityEq58 a * Real.sqrt (x - a)) =
          (fun a : ℝ => (2 * Real.sqrt 2 * M / (M * N * Real.pi)) *
            ((1 + a) * interceptDensityEq58 a * Real.sqrt (x - a))) := by funext a; ring
      have hf2 : (fun a : ℝ => -1 * (2 * Real.sqrt 2 * (1 + a) / (M * N * Real.pi)) * M *
          interceptDensityEq58 a * Real.sqrt (-x - a)) =
          (fun a : ℝ => -(2 * Real.sqrt 2 * M / (M * N * Real.pi)) *
            ((1 + a) * interceptDensityEq58 a * Real.sqrt (-x - a))) := by funext a; ring
      rw [hf1, hf2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change (N / 2) * ((2 * Real.sqrt 2 * M / (M * N * Real.pi)) *
          tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) x) +
        (N / 2) * (-(2 * Real.sqrt 2 * M / (M * N * Real.pi)) *
          tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) (-x)) = x / 4
      rw [tct_rho_1 hx1, tct_rho_1 hmx]
      field_simp [hNne, hMne, hpine, hs2ne]; ring
  · -- Part 6: Leaky filter ODE induced by printed Eq. (71)/(75)
    intro tauS s u htau
    have htaune : tauS ≠ 0 := ne_of_gt htau
    field_simp [htaune]; ring
  · -- Part 7: Non-uniqueness separation, Dale's principle sign violation, & Eq. (72) vs (75) index swap
    intro N M hN hM
    have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · unfold integrator1Weight integrator2Weight integrator1Decoder integrator2Decoder
      intro heq
      have hzero : M ^ 2 * (64 * Real.sqrt 2 / (5 * M * Real.pi * N)) * N = 0 := by
        have h1 : N * (1 * M ^ 2 * (1 * (4 * Real.sqrt 2 / (N * M * Real.pi)))) =
            N * (1 * M ^ 2 * (1 * (4 * Real.sqrt 2 / (N * M * Real.pi)) +
              1 * (64 * Real.sqrt 2 / (5 * M * Real.pi * N)) * (1 + 0) * (4 * 0 ^ 2 - 2 * 0 - 1))) := heq
        linarith
      have hpos : 0 < M ^ 2 * (64 * Real.sqrt 2 / (5 * M * Real.pi * N)) * N := by
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
      linarith
    · unfold integrator1Weight integrator1Decoder
      have hpos : 0 < M ^ 2 * (4 * Real.sqrt 2 / (N * M * Real.pi)) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
      nlinarith
    · intro ai aj hne
      unfold integrator3WeightPrintedEq72 integrator3WeightPrintedEq75
      intro heq
      have hpos : 0 < 2 * Real.sqrt 2 * M / (N * Real.pi) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
      have hdiff : (ai - aj) * (2 * Real.sqrt 2 * M / (N * Real.pi)) = 0 := by
        have : 1 * 1 * (2 * Real.sqrt 2 * (1 + ai) * M / (N * Real.pi)) =
            1 * 1 * (2 * Real.sqrt 2 * (1 + aj) * M / (N * Real.pi)) := heq
        have h1 : 2 * Real.sqrt 2 * (1 + ai) * M / (N * Real.pi) =
            (1 + ai) * (2 * Real.sqrt 2 * M / (N * Real.pi)) := by ring
        have h2 : 2 * Real.sqrt 2 * (1 + aj) * M / (N * Real.pi) =
            (1 + aj) * (2 * Real.sqrt 2 * M / (N * Real.pi)) := by ring
        linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact hne (by linarith)
      · linarith

/-! ## Theorem 4: Table 1 Polar Basis & Van der Pol Oscillator Errata Audit -/

private lemma integral_two_pi_poly_deg3
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ℝ) :
    (∫ th in (0 : ℝ)..(2 * Real.pi),
      (a0 * 1 + a1 * Real.cos th + a2 * Real.sin th + a3 * Real.cos th ^ 2 + a4 * Real.sin th ^ 2 +
       a5 * (Real.cos th * Real.sin th) + a6 * Real.cos th ^ 3 + a7 * (Real.cos th ^ 2 * Real.sin th) +
       a8 * (Real.cos th * Real.sin th ^ 2) + a9 * Real.sin th ^ 3 + a10 * Real.cos th ^ 4 +
       a11 * (Real.cos th ^ 2 * Real.sin th ^ 2) + a12 * Real.sin th ^ 4 +
       a13 * (Real.cos th ^ 3 * Real.sin th) + a14 * (Real.cos th * Real.sin th ^ 3) +
       a15 * Real.cos th ^ 6 + a16 * (Real.cos th ^ 4 * Real.sin th ^ 2) +
       a17 * Real.cos th ^ 5 + a18 * (Real.cos th ^ 4 * Real.sin th) +
       a19 * (Real.cos th ^ 3 * Real.sin th ^ 2) + a20 * (Real.cos th ^ 2 * Real.sin th ^ 3) +
       a21 * (Real.cos th ^ 5 * Real.sin th) + a22 * (Real.cos th ^ 3 * Real.sin th ^ 3))) =
    a0 * (2 * Real.pi) + a3 * Real.pi + a4 * Real.pi + a10 * (3 * Real.pi / 4) +
      a11 * (Real.pi / 4) + a12 * (3 * Real.pi / 4) + a15 * (5 * Real.pi / 8) +
      a16 * (Real.pi / 8) := by
  rcases integral_cos_mul_sin_two_pi_table with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  repeat' rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]
  ring

private lemma integral_two_pi_poly_deg3_eq (f : ℝ → ℝ)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ℝ)
    (hf : ∀ th : ℝ, f th =
      a0 * 1 + a1 * Real.cos th + a2 * Real.sin th + a3 * Real.cos th ^ 2 + a4 * Real.sin th ^ 2 +
      a5 * (Real.cos th * Real.sin th) + a6 * Real.cos th ^ 3 + a7 * (Real.cos th ^ 2 * Real.sin th) +
      a8 * (Real.cos th * Real.sin th ^ 2) + a9 * Real.sin th ^ 3 + a10 * Real.cos th ^ 4 +
      a11 * (Real.cos th ^ 2 * Real.sin th ^ 2) + a12 * Real.sin th ^ 4 +
      a13 * (Real.cos th ^ 3 * Real.sin th) + a14 * (Real.cos th * Real.sin th ^ 3) +
      a15 * Real.cos th ^ 6 + a16 * (Real.cos th ^ 4 * Real.sin th ^ 2) +
      a17 * Real.cos th ^ 5 + a18 * (Real.cos th ^ 4 * Real.sin th) +
      a19 * (Real.cos th ^ 3 * Real.sin th ^ 2) + a20 * (Real.cos th ^ 2 * Real.sin th ^ 3) +
      a21 * (Real.cos th ^ 5 * Real.sin th) + a22 * (Real.cos th ^ 3 * Real.sin th ^ 3)) :
    (∫ th in (0 : ℝ)..(2 * Real.pi), f th) =
    a0 * (2 * Real.pi) + a3 * Real.pi + a4 * Real.pi + a10 * (3 * Real.pi / 4) +
      a11 * (Real.pi / 4) + a12 * (3 * Real.pi / 4) + a15 * (5 * Real.pi / 8) +
      a16 * (Real.pi / 8) := by
  have heq : f = _ := funext hf
  rw [heq]
  exact integral_two_pi_poly_deg3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22

private lemma polar_basis_all (x y : ℝ) :
    polarBasisIntegral (fun _ => 1 / (2 * Real.pi)) 1 x y = 1 ∧
    polarBasisIntegral (fun th => Real.cos th / Real.pi) 1 x y = x ∧
    polarBasisIntegral (fun th => Real.sin th / Real.pi) 1 x y = y ∧
    polarBasisIntegral (fun _ => 1 / Real.pi) 2 x y = x ^ 2 + y ^ 2 + 2 ∧
    polarBasisIntegral (fun th => Real.sin (2 * th) / Real.pi) 2 x y = x * y ∧
    polarBasisIntegral (fun th => Real.cos (2 * th) / Real.pi) 2 x y = (x ^ 2 - y ^ 2) / 2 ∧
    polarBasisIntegral (fun th => (Real.cos (3 * th) + Real.cos th) / Real.pi) 3 x y =
      x ^ 3 + 3 * x := by
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold polarBasisIntegral
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_two_pi_poly_deg3_eq _ (1 / (2 * Real.pi)) (x / (2 * Real.pi)) (y / (2 * Real.pi))
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun th => by ring)]
    field_simp [hpine]; ring
  · rw [integral_two_pi_poly_deg3_eq _ 0 (1 / Real.pi) 0 (x / Real.pi) 0 (y / Real.pi)
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun th => by ring)]
    field_simp [hpine]; ring
  · rw [integral_two_pi_poly_deg3_eq _ 0 0 (1 / Real.pi) 0 (y / Real.pi) (x / Real.pi)
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun th => by ring)]
    field_simp [hpine]; ring
  · rw [integral_two_pi_poly_deg3_eq _ (1 / Real.pi) (2 * x / Real.pi) (2 * y / Real.pi)
      (x ^ 2 / Real.pi) (y ^ 2 / Real.pi) (2 * x * y / Real.pi)
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun th => by ring)]
    field_simp [hpine]; ring
  · rw [integral_two_pi_poly_deg3_eq _ 0 0 0 0 0 (2 / Real.pi) 0 (4 * x / Real.pi) (4 * y / Real.pi) 0
      0 (4 * x * y / Real.pi) 0 (2 * x ^ 2 / Real.pi) (2 * y ^ 2 / Real.pi)
      0 0 0 0 0 0 0 0 (fun th => by dsimp only; rw [Real.sin_two_mul]; ring)]
    field_simp [hpine]; ring
  · rw [integral_two_pi_poly_deg3_eq _ (-(1 / Real.pi)) (-(2 * x / Real.pi)) (-(2 * y / Real.pi))
      ((2 - x ^ 2) / Real.pi) (-(y ^ 2 / Real.pi)) (-(2 * x * y / Real.pi))
      (4 * x / Real.pi) (4 * y / Real.pi) 0 0
      (2 * x ^ 2 / Real.pi) (2 * y ^ 2 / Real.pi) 0 (4 * x * y / Real.pi) 0
      0 0 0 0 0 0 0 0 (fun th => by dsimp only; rw [Real.cos_two_mul]; ring)]
    field_simp [hpine]; ring
  · rw [integral_two_pi_poly_deg3_eq _ 0 (-(2 / Real.pi)) 0 (-(6 * x / Real.pi)) 0 (-(6 * y / Real.pi))
      ((4 - 6 * x ^ 2) / Real.pi) (-(12 * x * y / Real.pi)) (-(6 * y ^ 2 / Real.pi)) 0
      ((12 * x - 2 * x ^ 3) / Real.pi) (-(6 * x * y ^ 2 / Real.pi)) 0
      ((12 * y - 6 * x ^ 2 * y) / Real.pi) (-(2 * y ^ 3 / Real.pi))
      (4 * x ^ 3 / Real.pi) (12 * x * y ^ 2 / Real.pi)
      (12 * x ^ 2 / Real.pi) (24 * x * y / Real.pi) (12 * y ^ 2 / Real.pi) 0
      (12 * x ^ 2 * y / Real.pi) (4 * y ^ 3 / Real.pi)
      (fun th => by dsimp only; rw [Real.cos_three_mul]; ring)]
    field_simp [hpine]; ring

theorem solution_polar_basis_table1_and_van_der_pol_errata :
    StatementPolarBasisTable1AndVanDerPolErrata := by
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: All 6 rows of Table 1
    intro x y
    rcases polar_basis_all x y with ⟨h1, h2, h3, h4, h5, h6, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · -- Part 2: Concrete refutation of Table 1 rows 5-6 swap at (1, 0)
    rcases polar_basis_all 1 0 with ⟨_, _, _, _, h5, h6, _⟩
    rw [h5, h6]; norm_num
  · -- Part 3: Van der Pol Eq. (79) inner a-integrals
    intro z hz
    refine ⟨?_, ?_⟩
    · unfold tctTypeIPlus
      have hf : (fun a : ℝ => 2 / (Real.pi * Real.sqrt (1 + a)) * Real.sqrt (z - a)) =
          (fun a : ℝ => (2 / Real.pi) * (1 / Real.sqrt (1 + a) * Real.sqrt (z - a))) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change (2 / Real.pi) * tctTypeIPlus (fun a => 1 / Real.sqrt (1 + a)) z = _
      rw [tctTypeIPlus_inv_sqrt hz]; field_simp [hpine]; ring
    · unfold tctTypeIPlus
      have hf : (fun a : ℝ => 16 * Real.sqrt (1 + a) ^ 3 / Real.pi * Real.sqrt (z - a)) =
          (fun a : ℝ => (16 / Real.pi) * (Real.sqrt (1 + a) ^ 3 * Real.sqrt (z - a))) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change (16 / Real.pi) * tctTypeIPlus (fun a => Real.sqrt (1 + a) ^ 3) z = _
      rw [tctTypeIPlus_sqrt_cube hz]; field_simp [hpine]; ring
  · -- Part 4: Van der Pol Eq. (79) cubic outer theta-integral (xy^2 cancellation)
    intro x y
    exact (polar_basis_all x y).2.2.2.2.2.2
  · -- Part 5: Van der Pol exact vs printed Eq. (80)-(81) Monte Carlo expectations
    intro N M x y hN hM hdisk
    have hNne : N ≠ 0 := ne_of_gt hN
    have hMne : M ≠ 0 := ne_of_gt hM
    have hgt : ∀ th : ℝ, -1 < Real.cos th * x + Real.sin th * y := by
      intro th
      have hcs : (Real.cos th * x + Real.sin th * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg (Real.sin th * x - Real.cos th * y), Real.sin_sq_add_cos_sq th]
      nlinarith
    rcases polar_basis_all x y with ⟨_, hpx, hpy, _, _, _, hpx3⟩
    unfold polarBasisIntegral at hpx hpy hpx3
    have hpx_pr : expect2DTypeI N M (fun th _ => vdpDecoderXPrintedEq80 N M th) x y = x / 2 := by
      unfold expect2DTypeI vdpDecoderXPrintedEq80
      have hinner : ∀ th : ℝ,
          tctTypeIPlus (fun a => 4 * Real.sqrt 2 * Real.cos th / (M * N * Real.pi) * M *
            interceptDensityEq58 a) (Real.cos th * x + Real.sin th * y) =
          ((Real.pi / N) * (Real.cos th / Real.pi * (Real.cos th * x + Real.sin th * y + 1) ^ 1)) := by
        intro th
        unfold tctTypeIPlus
        have hf : (fun a : ℝ => 4 * Real.sqrt 2 * Real.cos th / (M * N * Real.pi) * M *
            interceptDensityEq58 a * Real.sqrt (Real.cos th * x + Real.sin th * y - a)) =
            (fun a : ℝ => (4 * Real.sqrt 2 * Real.cos th * M / (M * N * Real.pi)) *
              (interceptDensityEq58 a * Real.sqrt (Real.cos th * x + Real.sin th * y - a))) := by
          funext a; ring
        rw [hf, intervalIntegral.integral_const_mul]
        change (4 * Real.sqrt 2 * Real.cos th * M / (M * N * Real.pi)) *
          tctTypeIPlus interceptDensityEq58 (Real.cos th * x + Real.sin th * y) = _
        rw [tct_rho_0 (hgt th)]; field_simp [hNne, hMne, hpine, hs2ne]; ring
      simp_rw [hinner, intervalIntegral.integral_const_mul, hpx]
      field_simp [hNne, hpine]
    have hpy_pr : expect2DTypeI N M (fun th _ => vdpDecoderYPrintedEq80 N M th) x y = y / 2 := by
      unfold expect2DTypeI vdpDecoderYPrintedEq80
      have hinner : ∀ th : ℝ,
          tctTypeIPlus (fun a => 4 * Real.sqrt 2 * Real.sin th / (M * N * Real.pi) * M *
            interceptDensityEq58 a) (Real.cos th * x + Real.sin th * y) =
          ((Real.pi / N) * (Real.sin th / Real.pi * (Real.cos th * x + Real.sin th * y + 1) ^ 1)) := by
        intro th
        unfold tctTypeIPlus
        have hf : (fun a : ℝ => 4 * Real.sqrt 2 * Real.sin th / (M * N * Real.pi) * M *
            interceptDensityEq58 a * Real.sqrt (Real.cos th * x + Real.sin th * y - a)) =
            (fun a : ℝ => (4 * Real.sqrt 2 * Real.sin th * M / (M * N * Real.pi)) *
              (interceptDensityEq58 a * Real.sqrt (Real.cos th * x + Real.sin th * y - a))) := by
          funext a; ring
        rw [hf, intervalIntegral.integral_const_mul]
        change (4 * Real.sqrt 2 * Real.sin th * M / (M * N * Real.pi)) *
          tctTypeIPlus interceptDensityEq58 (Real.cos th * x + Real.sin th * y) = _
        rw [tct_rho_0 (hgt th)]; field_simp [hNne, hMne, hpine, hs2ne]; ring
      simp_rw [hinner, intervalIntegral.integral_const_mul, hpy]
      field_simp [hNne, hpine]
    have hpx3_pr : expect2DTypeI N M (fun th a => vdpDecoderX3PrintedEq81 N M th a) x y = x ^ 3 / 2 := by
      unfold expect2DTypeI vdpDecoderX3PrintedEq81 vdpDecoderXPrintedEq80
      have hinner : ∀ th : ℝ,
          tctTypeIPlus (fun a =>
            (32 * Real.sqrt 2 * (Real.cos (3 * th) + Real.cos th) * (1 + a) ^ 2 / (Real.pi * M * N) -
              3 * (4 * Real.sqrt 2 * Real.cos th / (M * N * Real.pi))) * M * interceptDensityEq58 a)
            (Real.cos th * x + Real.sin th * y) =
          (Real.pi / N) * ((Real.cos (3 * th) + Real.cos th) / Real.pi *
            (Real.cos th * x + Real.sin th * y + 1) ^ 3) -
          (3 * Real.pi / N) * (Real.cos th / Real.pi * (Real.cos th * x + Real.sin th * y + 1) ^ 1) := by
        intro th
        set z := Real.cos th * x + Real.sin th * y
        have hz := hgt th
        unfold tctTypeIPlus
        set cA : ℝ := 32 * Real.sqrt 2 * (Real.cos (3 * th) + Real.cos th) * M / (Real.pi * M * N)
        set cB : ℝ := 12 * Real.sqrt 2 * Real.cos th * M / (M * N * Real.pi)
        have hf : (fun a : ℝ =>
            (32 * Real.sqrt 2 * (Real.cos (3 * th) + Real.cos th) * (1 + a) ^ 2 / (Real.pi * M * N) -
              3 * (4 * Real.sqrt 2 * Real.cos th / (M * N * Real.pi))) * M * interceptDensityEq58 a *
              Real.sqrt (z - a)) =
            (fun a : ℝ => cA * ((1 + a) ^ 2 * interceptDensityEq58 a * Real.sqrt (z - a)) -
              cB * (interceptDensityEq58 a * Real.sqrt (z - a))) := by
          funext a; dsimp only [cA, cB]; ring
        rw [hf, intervalIntegral.integral_sub ((integrable_rho_2 hz).const_mul cA)
            ((integrable_rho_0 hz).const_mul cB),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        change cA * tctTypeIPlus (fun a => (1 + a) ^ 2 * interceptDensityEq58 a) z -
          cB * tctTypeIPlus interceptDensityEq58 z = _
        rw [tct_rho_2 hz, tct_rho_0 hz]
        dsimp only [cA, cB]; field_simp [hNne, hMne, hpine, hs2ne]; ring
      simp_rw [hinner]
      rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpx3, hpx]
      field_simp [hNne, hpine]; ring
    have hscale : ∀ (phi : ℝ → ℝ → ℝ),
        expect2DTypeI N M (fun th a => 2 * phi th a) x y = 2 * expect2DTypeI N M phi x y := by
      intro phi
      unfold expect2DTypeI tctTypeIPlus
      have h1 : ∀ th : ℝ,
          (∫ a in (-1 : ℝ)..(Real.cos th * x + Real.sin th * y),
            2 * phi th a * M * interceptDensityEq58 a *
              Real.sqrt (Real.cos th * x + Real.sin th * y - a)) =
          2 * (∫ a in (-1 : ℝ)..(Real.cos th * x + Real.sin th * y),
            phi th a * M * interceptDensityEq58 a *
              Real.sqrt (Real.cos th * x + Real.sin th * y - a)) := by
        intro th; rw [← intervalIntegral.integral_const_mul]; congr 1; funext a; ring
      simp_rw [h1, intervalIntegral.integral_const_mul]; ring
    refine ⟨?_, ?_, ?_, hpx_pr, hpy_pr, hpx3_pr⟩
    · unfold vdpDecoderXExact; rw [hscale (fun th _ => vdpDecoderXPrintedEq80 N M th), hpx_pr]; ring
    · unfold vdpDecoderYExact; rw [hscale (fun th _ => vdpDecoderYPrintedEq80 N M th), hpy_pr]; ring
    · unfold vdpDecoderX3Exact; rw [hscale (vdpDecoderX3PrintedEq81 N M), hpx3_pr]; ring
  · -- Part 6: Van der Pol damped rate ODE & unique equilibrium at origin
    intro tauS mu x y htau hmu
    have htaune : tauS ≠ 0 := ne_of_gt htau
    have hmune : mu ≠ 0 := ne_of_gt hmu
    refine ⟨by field_simp [htaune]; ring, by field_simp [htaune]; ring, ?_⟩
    unfold vdpF vdpG
    constructor
    · rintro ⟨hF, hG⟩
      have hx0 : x = 0 := (div_eq_zero_iff.mp hG).resolve_right hmune
      subst hx0
      have hy0 : -y = 0 := (mul_eq_zero.mp (by simpa using hF)).resolve_left hmune
      exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, rfl⟩; simp
  · -- Part 7: Fig. 8 origin stability reversal at tau_s = 1/20, mu = 7/10 or mu = 5
    dsimp only
    intro mu hmu
    rcases hmu with rfl | rfl <;> norm_num

/-! ## Theorem 5: 3D Spherical Basis & Lorenz Chaotic Attractor Errata Audit -/

private lemma integral_pi_table :
    (∫ _th in (0 : ℝ)..Real.pi, (1 : ℝ)) = Real.pi ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th) = 2 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.cos th) = 0 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2) = Real.pi / 2 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ 2) = Real.pi / 2 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.cos th) = 0 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ 2 * Real.sin th) = 2 / 3 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2 * Real.cos th) = 0 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2 * Real.cos th ^ 2) = Real.pi / 8 ∧
    (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ 3 * Real.sin th) = 0 := by
  rcases integral_sin_even_pi with ⟨_hs0, hs2, hs4⟩
  have h1 : (∫ _th in (0 : ℝ)..Real.pi, (1 : ℝ)) = Real.pi := by simp
  have hs1 : (∫ th in (0 : ℝ)..Real.pi, Real.sin th) = 2 := by
    have h := integral_cos_pow_mul_sin_pi 0
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
    rw [h]; norm_num
  have hc1 : (∫ th in (0 : ℝ)..Real.pi, Real.cos th) = 0 := by
    have h := integral_sin_pow_mul_cos_zero 0 Real.sin_pi
    simp only [pow_zero, one_mul] at h; exact h
  have hc2 : (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ 2) = Real.pi / 2 := by
    have hf : (fun th : ℝ => Real.cos th ^ 2) = (fun th : ℝ => 1 - Real.sin th ^ 2) := by
      funext th; linarith [Real.sin_sq_add_cos_sq th]
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), h1, hs2]; ring
  have hsc : (∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.cos th) = 0 := by
    have h := integral_cos_pow_mul_sin_pi 1; norm_num at h
    simpa [mul_comm] using h
  have hc2s : (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ 2 * Real.sin th) = 2 / 3 := by
    have h := integral_cos_pow_mul_sin_pi 2; norm_num at h; exact h
  have hs2c : (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2 * Real.cos th) = 0 :=
    integral_sin_pow_mul_cos_zero 2 Real.sin_pi
  have hs2c2 : (∫ th in (0 : ℝ)..Real.pi, Real.sin th ^ 2 * Real.cos th ^ 2) = Real.pi / 8 := by
    have hf : (fun th : ℝ => Real.sin th ^ 2 * Real.cos th ^ 2) =
        (fun th : ℝ => Real.sin th ^ 2 - Real.sin th ^ 4) := by
      funext th; have := Real.sin_sq_add_cos_sq th; nlinarith
    rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), hs2, hs4]; ring
  have hc3s : (∫ th in (0 : ℝ)..Real.pi, Real.cos th ^ 3 * Real.sin th) = 0 := by
    have h := integral_cos_pow_mul_sin_pi 3; norm_num at h; exact h
  exact ⟨h1, hs1, hc1, hs2, hc2, hsc, hc2s, hs2c, hs2c2, hc3s⟩

private lemma sphere_basis_all (x y z : ℝ) :
    sphereBasisIntegral (fun _ ps => Real.cos ps) 1 x y z = 2 * Real.pi * x ∧
    sphereBasisIntegral (fun _ ps => Real.sin ps) 1 x y z = 2 * Real.pi * y ∧
    sphereBasisIntegral (fun th _ => Real.cos th) 1 x y z = Real.pi ^ 2 * z ∧
    sphereBasisIntegral (fun _ ps => Real.sin (2 * ps)) 2 x y z = Real.pi ^ 2 * x * y / 2 ∧
    sphereBasisIntegral (fun th ps => Real.cos (th - ps)) 2 x y z =
      4 * Real.pi * x * z / 3 + Real.pi ^ 2 * y ∧
    sphereBasisIntegral (fun th ps => Real.sin (2 * th) * Real.cos ps) 2 x y z =
      Real.pi ^ 2 * x * z / 2 := by
  rcases integral_pi_table with ⟨_hp1, hps1, hpc1, hps2, hpc2, hpsc, hpc2s, hps2c, hps2c2, _hpc3s⟩
  unfold sphereBasisIntegral sphereDot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hinner : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          Real.cos ps * (Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z + 1) ^ 1) =
        Real.pi * x * Real.sin th := by
      intro th
      rw [integral_two_pi_poly_deg3_eq _ 0 (Real.cos th * z + 1) 0 (Real.sin th * x) 0 (Real.sin th * y)
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun ps => by ring)]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul, hps1]; ring
  · have hinner : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          Real.sin ps * (Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z + 1) ^ 1) =
        Real.pi * y * Real.sin th := by
      intro th
      rw [integral_two_pi_poly_deg3_eq _ 0 0 (Real.cos th * z + 1) 0 (Real.sin th * y) (Real.sin th * x)
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun ps => by ring)]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul, hps1]; ring
  · have hinner : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          Real.cos th * (Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z + 1) ^ 1) =
        (2 * Real.pi * z) * Real.cos th ^ 2 + (2 * Real.pi) * Real.cos th := by
      intro th
      rw [integral_two_pi_poly_deg3_eq _ (Real.cos th * (Real.cos th * z + 1))
        (Real.cos th * Real.sin th * x) (Real.cos th * Real.sin th * y)
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun ps => by ring)]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpc2, hpc1]; ring
  · have hinner : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          Real.sin (2 * ps) * (Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z + 1) ^ 2) =
        (Real.pi * x * y) * Real.sin th ^ 2 := by
      intro th
      set c := Real.cos th * z + 1
      rw [integral_two_pi_poly_deg3_eq _ 0 0 0 0 0 (2 * c ^ 2)
        0 (4 * c * Real.sin th * x) (4 * c * Real.sin th * y) 0
        0 (4 * Real.sin th ^ 2 * x * y) 0 (2 * Real.sin th ^ 2 * x ^ 2) (2 * Real.sin th ^ 2 * y ^ 2)
        0 0 0 0 0 0 0 0 (fun ps => by rw [Real.sin_two_mul]; dsimp only [c]; ring)]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul, hps2]; ring
  · have hinner : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          Real.cos (th - ps) * (Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z + 1) ^ 2) =
        (2 * Real.pi * x * z) * (Real.cos th ^ 2 * Real.sin th) +
        (2 * Real.pi * x) * (Real.sin th * Real.cos th) +
        (2 * Real.pi * y * z) * (Real.sin th ^ 2 * Real.cos th) +
        (2 * Real.pi * y) * Real.sin th ^ 2 := by
      intro th
      set c := Real.cos th * z + 1
      rw [integral_two_pi_poly_deg3_eq _
        0 (Real.cos th * c ^ 2) (Real.sin th * c ^ 2)
        (2 * c * Real.cos th * Real.sin th * x) (2 * c * Real.sin th ^ 2 * y)
        (2 * c * Real.sin th * (Real.cos th * y + Real.sin th * x))
        (Real.cos th * Real.sin th ^ 2 * x ^ 2)
        (Real.sin th ^ 2 * x * (Real.sin th * x + 2 * Real.cos th * y))
        (Real.sin th ^ 2 * y * (Real.cos th * y + 2 * Real.sin th * x))
        (Real.sin th ^ 3 * y ^ 2)
        0 0 0 0 0 0 0 0 0 0 0 0 0 (fun ps => by rw [Real.cos_sub]; dsimp only [c]; ring)]
      dsimp only [c]; ring
    simp_rw [hinner]
    repeat' rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, hpc2s, hpsc, hps2c, hps2]
    ring
  · have hinner : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          (Real.sin (2 * th) * Real.cos ps) *
            (Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z + 1) ^ 2) =
        (4 * Real.pi * x * z) * (Real.sin th ^ 2 * Real.cos th ^ 2) +
        (4 * Real.pi * x) * (Real.sin th ^ 2 * Real.cos th) := by
      intro th
      set c := Real.cos th * z + 1
      rw [integral_two_pi_poly_deg3_eq _
        0 (Real.sin (2 * th) * c ^ 2) 0
        (2 * c * Real.sin (2 * th) * Real.sin th * x) 0
        (2 * c * Real.sin (2 * th) * Real.sin th * y)
        (Real.sin (2 * th) * Real.sin th ^ 2 * x ^ 2)
        (2 * Real.sin (2 * th) * Real.sin th ^ 2 * x * y)
        (Real.sin (2 * th) * Real.sin th ^ 2 * y ^ 2)
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun ps => by dsimp only [c]; ring)]
      rw [Real.sin_two_mul]; dsimp only [c]; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hps2c2, hps2c]
    ring

private lemma lorenz_expect_eval {N M x y z : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hball : x ^ 2 + y ^ 2 + z ^ 2 < 1) :
    expect3DTypeI N M (lorenzDecoderXExact N M) x y z = x ∧
    expect3DTypeI N M (lorenzDecoderYExact N M) x y z = y ∧
    expect3DTypeI N M (lorenzDecoderZ N M) x y z = z ∧
    expect3DTypeI N M (lorenzDecoderXZExact N M) x y z = x * z ∧
    expect3DTypeI N M (lorenzDecoderXZClean N M) x y z = x * z ∧
    expect3DTypeI N M (lorenzDecoderXY N M) x y z = x * y ∧
    expect3DTypeI N M (lorenzDecoderXPrintedEq88 N M) x y z = x / Real.pi ∧
    expect3DTypeI N M (lorenzDecoderYPrintedEq88 N M) x y z = y / Real.pi ∧
    expect3DTypeI N M (lorenzDecoderXZPrintedEq88 N M) x y z =
      x * z / 2 + (3 * Real.pi / 8 - 3 / 4) * y := by
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hNne : N ≠ 0 := ne_of_gt hN
  have hMne : M ≠ 0 := ne_of_gt hM
  have hgt : ∀ th ps : ℝ, -1 < sphereDot th ps x y z := by
    intro th ps
    set e1 := Real.sin th * Real.cos ps
    set e2 := Real.sin th * Real.sin ps
    set e3 := Real.cos th
    have hnorm : e1 ^ 2 + e2 ^ 2 + e3 ^ 2 = 1 := by
      dsimp only [e1, e2, e3]
      have h1 := Real.sin_sq_add_cos_sq ps
      have h2 := Real.sin_sq_add_cos_sq th
      calc (Real.sin th * Real.cos ps) ^ 2 + (Real.sin th * Real.sin ps) ^ 2 + Real.cos th ^ 2
          = Real.sin th ^ 2 * (Real.sin ps ^ 2 + Real.cos ps ^ 2) + Real.cos th ^ 2 := by ring
        _ = Real.sin th ^ 2 * 1 + Real.cos th ^ 2 := by rw [h1]
        _ = 1 := by linarith
    have hlag : (e1 ^ 2 + e2 ^ 2 + e3 ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) -
        (e1 * x + e2 * y + e3 * z) ^ 2 =
        (e1 * y - e2 * x) ^ 2 + (e1 * z - e3 * x) ^ 2 + (e2 * z - e3 * y) ^ 2 := by ring
    have hcs : (sphereDot th ps x y z) ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
      unfold sphereDot
      change (e1 * x + e2 * y + e3 * z) ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2
      nlinarith [sq_nonneg (e1 * y - e2 * x), sq_nonneg (e1 * z - e3 * x),
        sq_nonneg (e2 * z - e3 * y), hnorm, hlag]
    nlinarith
  rcases sphere_basis_all x y z with ⟨hsx, hsy, hsz, hsxy, hsxz_m, hsxz_c⟩
  unfold sphereBasisIntegral at hsx hsy hsz hsxy hsxz_m hsxz_c
  have hdeg0 : ∀ (c : ℝ) (P : ℝ → ℝ → ℝ),
      expect3DTypeI N M (fun th ps _ => c * P th ps) x y z =
        (N * M * c / (8 * Real.sqrt 2 * Real.pi)) *
          ∫ th in (0 : ℝ)..Real.pi, ∫ ps in (0 : ℝ)..(2 * Real.pi),
            P th ps * (sphereDot th ps x y z + 1) ^ 1 := by
    intro c P
    unfold expect3DTypeI
    have h1 : ∀ th ps : ℝ,
        tctTypeIPlus (fun a => c * P th ps * M * interceptDensityEq58 a) (sphereDot th ps x y z) =
        (c * M * Real.pi / (4 * Real.sqrt 2)) * (P th ps * (sphereDot th ps x y z + 1) ^ 1) := by
      intro th ps
      unfold tctTypeIPlus
      have hf : (fun a : ℝ => c * P th ps * M * interceptDensityEq58 a *
          Real.sqrt (sphereDot th ps x y z - a)) =
          (fun a : ℝ => (c * P th ps * M) *
            (interceptDensityEq58 a * Real.sqrt (sphereDot th ps x y z - a))) := by funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change (c * P th ps * M) * tctTypeIPlus interceptDensityEq58 (sphereDot th ps x y z) = _
      rw [tct_rho_0 (hgt th ps)]; field_simp [hs2ne]; ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
    field_simp [hpine, hs2ne]; ring
  have hdeg1 : ∀ (c : ℝ) (P : ℝ → ℝ → ℝ),
      expect3DTypeI N M (fun th ps a => c * P th ps * (1 + a)) x y z =
        (N * M * c / (32 * Real.sqrt 2 * Real.pi)) *
          ∫ th in (0 : ℝ)..Real.pi, ∫ ps in (0 : ℝ)..(2 * Real.pi),
            P th ps * (sphereDot th ps x y z + 1) ^ 2 := by
    intro c P
    unfold expect3DTypeI
    have h1 : ∀ th ps : ℝ,
        tctTypeIPlus (fun a => c * P th ps * (1 + a) * M * interceptDensityEq58 a)
          (sphereDot th ps x y z) =
        (c * M * Real.pi / (16 * Real.sqrt 2)) * (P th ps * (sphereDot th ps x y z + 1) ^ 2) := by
      intro th ps
      unfold tctTypeIPlus
      have hf : (fun a : ℝ => c * P th ps * (1 + a) * M * interceptDensityEq58 a *
          Real.sqrt (sphereDot th ps x y z - a)) =
          (fun a : ℝ => (c * P th ps * M) *
            ((1 + a) * interceptDensityEq58 a * Real.sqrt (sphereDot th ps x y z - a))) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change (c * P th ps * M) *
        tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) (sphereDot th ps x y z) = _
      rw [tct_rho_1 (hgt th ps)]; field_simp [hs2ne]; ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
    field_simp [hpine, hs2ne]; ring
  have hlin_1_0 : ∀ (c1 c2 : ℝ) (P1 P2 : ℝ → ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ => P1 p.1 p.2) →
      Continuous (fun p : ℝ × ℝ => P2 p.1 p.2) →
      expect3DTypeI N M (fun th ps a => c1 * P1 th ps * (1 + a) - c2 * P2 th ps) x y z =
        expect3DTypeI N M (fun th ps a => c1 * P1 th ps * (1 + a)) x y z -
        expect3DTypeI N M (fun th ps _ => c2 * P2 th ps) x y z := by
    intro c1 c2 P1 P2 hP1 hP2
    have hsub_tct : ∀ th ps : ℝ,
        tctTypeIPlus (fun a => (c1 * P1 th ps * (1 + a) - c2 * P2 th ps) * M * interceptDensityEq58 a)
          (sphereDot th ps x y z) =
        tctTypeIPlus (fun a => c1 * P1 th ps * (1 + a) * M * interceptDensityEq58 a)
          (sphereDot th ps x y z) -
        tctTypeIPlus (fun a => c2 * P2 th ps * M * interceptDensityEq58 a)
          (sphereDot th ps x y z) := by
      intro th ps
      set u := sphereDot th ps x y z
      have hu := hgt th ps
      unfold tctTypeIPlus
      have hf : (fun a : ℝ => (c1 * P1 th ps * (1 + a) - c2 * P2 th ps) * M *
          interceptDensityEq58 a * Real.sqrt (u - a)) =
          (fun a : ℝ => (c1 * P1 th ps * M) * ((1 + a) * interceptDensityEq58 a * Real.sqrt (u - a)) -
            (c2 * P2 th ps * M) * (interceptDensityEq58 a * Real.sqrt (u - a))) := by funext a; ring
      have hf1 : (fun a : ℝ => c1 * P1 th ps * (1 + a) * M * interceptDensityEq58 a * Real.sqrt (u - a)) =
          (fun a : ℝ => (c1 * P1 th ps * M) * ((1 + a) * interceptDensityEq58 a * Real.sqrt (u - a))) := by
        funext a; ring
      have hf0 : (fun a : ℝ => c2 * P2 th ps * M * interceptDensityEq58 a * Real.sqrt (u - a)) =
          (fun a : ℝ => (c2 * P2 th ps * M) * (interceptDensityEq58 a * Real.sqrt (u - a))) := by
        funext a; ring
      rw [hf, hf1, hf0, intervalIntegral.integral_sub
        ((integrable_rho_1 hu).const_mul _) ((integrable_rho_0 hu).const_mul _)]
    have hev1 : ∀ th ps : ℝ,
        tctTypeIPlus (fun a => c1 * P1 th ps * (1 + a) * M * interceptDensityEq58 a)
          (sphereDot th ps x y z) =
        (c1 * M * Real.pi / (16 * Real.sqrt 2)) * (P1 th ps * (sphereDot th ps x y z + 1) ^ 2) := by
      intro th ps; unfold tctTypeIPlus
      have hf : (fun a : ℝ => c1 * P1 th ps * (1 + a) * M * interceptDensityEq58 a *
          Real.sqrt (sphereDot th ps x y z - a)) =
          (fun a : ℝ => (c1 * P1 th ps * M) *
            ((1 + a) * interceptDensityEq58 a * Real.sqrt (sphereDot th ps x y z - a))) := by
        funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change (c1 * P1 th ps * M) *
        tctTypeIPlus (fun a => (1 + a) * interceptDensityEq58 a) (sphereDot th ps x y z) = _
      rw [tct_rho_1 (hgt th ps)]; field_simp [hs2ne]; ring
    have hev0 : ∀ th ps : ℝ,
        tctTypeIPlus (fun a => c2 * P2 th ps * M * interceptDensityEq58 a)
          (sphereDot th ps x y z) =
        (c2 * M * Real.pi / (4 * Real.sqrt 2)) * (P2 th ps * (sphereDot th ps x y z + 1) ^ 1) := by
      intro th ps; unfold tctTypeIPlus
      have hf : (fun a : ℝ => c2 * P2 th ps * M * interceptDensityEq58 a *
          Real.sqrt (sphereDot th ps x y z - a)) =
          (fun a : ℝ => (c2 * P2 th ps * M) *
            (interceptDensityEq58 a * Real.sqrt (sphereDot th ps x y z - a))) := by funext a; ring
      rw [hf, intervalIntegral.integral_const_mul]
      change (c2 * P2 th ps * M) * tctTypeIPlus interceptDensityEq58 (sphereDot th ps x y z) = _
      rw [tct_rho_0 (hgt th ps)]; field_simp [hs2ne]; ring
    have hsd_cont : Continuous (fun p : ℝ × ℝ => sphereDot p.1 p.2 x y z) := by
      unfold sphereDot; fun_prop
    have hpsi1_cont : ∀ th : ℝ, Continuous (fun ps : ℝ =>
        (c1 * M * Real.pi / (16 * Real.sqrt 2)) * (P1 th ps * (sphereDot th ps x y z + 1) ^ 2)) :=
      fun th => continuous_const.mul ((hP1.comp (continuous_const.prodMk continuous_id)).mul
        (((hsd_cont.comp (continuous_const.prodMk continuous_id)).add continuous_const).pow 2))
    have hpsi0_cont : ∀ th : ℝ, Continuous (fun ps : ℝ =>
        (c2 * M * Real.pi / (4 * Real.sqrt 2)) * (P2 th ps * (sphereDot th ps x y z + 1) ^ 1)) :=
      fun th => continuous_const.mul ((hP2.comp (continuous_const.prodMk continuous_id)).mul
        (((hsd_cont.comp (continuous_const.prodMk continuous_id)).add continuous_const).pow 1))
    have hth1_cont : Continuous (fun th : ℝ => ∫ ps in (0 : ℝ)..(2 * Real.pi),
        (c1 * M * Real.pi / (16 * Real.sqrt 2)) * (P1 th ps * (sphereDot th ps x y z + 1) ^ 2)) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (continuous_const.mul (hP1.mul ((hsd_cont.add continuous_const).pow 2))) 0 (2 * Real.pi)
    have hth0_cont : Continuous (fun th : ℝ => ∫ ps in (0 : ℝ)..(2 * Real.pi),
        (c2 * M * Real.pi / (4 * Real.sqrt 2)) * (P2 th ps * (sphereDot th ps x y z + 1) ^ 1)) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (continuous_const.mul (hP2.mul ((hsd_cont.add continuous_const).pow 1))) 0 (2 * Real.pi)
    unfold expect3DTypeI
    simp_rw [hsub_tct, hev1, hev0]
    have hpsi_sub : ∀ th : ℝ,
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          ((c1 * M * Real.pi / (16 * Real.sqrt 2)) * (P1 th ps * (sphereDot th ps x y z + 1) ^ 2) -
           (c2 * M * Real.pi / (4 * Real.sqrt 2)) * (P2 th ps * (sphereDot th ps x y z + 1) ^ 1))) =
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          (c1 * M * Real.pi / (16 * Real.sqrt 2)) * (P1 th ps * (sphereDot th ps x y z + 1) ^ 2)) -
        (∫ ps in (0 : ℝ)..(2 * Real.pi),
          (c2 * M * Real.pi / (4 * Real.sqrt 2)) * (P2 th ps * (sphereDot th ps x y z + 1) ^ 1)) :=
      fun th => intervalIntegral.integral_sub
        ((hpsi1_cont th).intervalIntegrable _ _) ((hpsi0_cont th).intervalIntegrable _ _)
    simp_rw [hpsi_sub]
    rw [intervalIntegral.integral_sub (hth1_cont.intervalIntegrable _ _)
      (hth0_cont.intervalIntegrable _ _)]
    ring
  have hex_x : expect3DTypeI N M (lorenzDecoderXExact N M) x y z = x := by
    have hf : lorenzDecoderXExact N M = fun _ ps _ => (4 * Real.sqrt 2 / (N * M)) * Real.cos ps := by
      funext th ps a; unfold lorenzDecoderXExact; ring
    rw [hf, hdeg0, hsx]; field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hex_y : expect3DTypeI N M (lorenzDecoderYExact N M) x y z = y := by
    have hf : lorenzDecoderYExact N M = fun _ ps _ => (4 * Real.sqrt 2 / (N * M)) * Real.sin ps := by
      funext th ps a; unfold lorenzDecoderYExact; ring
    rw [hf, hdeg0, hsy]; field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hex_z : expect3DTypeI N M (lorenzDecoderZ N M) x y z = z := by
    have hf : lorenzDecoderZ N M = fun th _ _ => (8 * Real.sqrt 2 / (N * M * Real.pi)) * Real.cos th := by
      funext th ps a; unfold lorenzDecoderZ; ring
    rw [hf, hdeg0, hsz]; field_simp [hNne, hMne, hpine, hs2ne]
  have hex_xy : expect3DTypeI N M (lorenzDecoderXY N M) x y z = x * y := by
    have hf : lorenzDecoderXY N M =
        fun _ ps a => (64 * Real.sqrt 2 / (N * M * Real.pi)) * Real.sin (2 * ps) * (1 + a) := by
      funext th ps a; unfold lorenzDecoderXY; ring
    rw [hf, hdeg1, hsxy]; field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hex_xz_c : expect3DTypeI N M (lorenzDecoderXZClean N M) x y z = x * z := by
    have hf : lorenzDecoderXZClean N M =
        fun th ps a => (64 * Real.sqrt 2 / (N * M * Real.pi)) *
          (Real.sin (2 * th) * Real.cos ps) * (1 + a) := by
      funext th ps a; unfold lorenzDecoderXZClean; ring
    rw [hf, hdeg1, hsxz_c]; field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hex_xz_ex : expect3DTypeI N M (lorenzDecoderXZExact N M) x y z = x * z := by
    have hf : lorenzDecoderXZExact N M =
        fun th ps a => (24 * Real.sqrt 2 / (N * M)) * Real.cos (th - ps) * (1 + a) -
          ((3 * Real.pi / 4) * (4 * Real.sqrt 2 / (N * M))) * Real.sin ps := by
      funext th ps a; unfold lorenzDecoderXZExact lorenzDecoderYExact; ring
    rw [hf, hlin_1_0 _ _ (fun th ps => Real.cos (th - ps)) (fun _ ps => Real.sin ps)
      (by fun_prop) (by fun_prop), hdeg1, hdeg0, hsxz_m, hsy]
    field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hpr_x : expect3DTypeI N M (lorenzDecoderXPrintedEq88 N M) x y z = x / Real.pi := by
    have hf : lorenzDecoderXPrintedEq88 N M =
        fun _ ps _ => (4 * Real.sqrt 2 / (N * M * Real.pi)) * Real.cos ps := by
      funext th ps a; unfold lorenzDecoderXPrintedEq88; ring
    rw [hf, hdeg0, hsx]; field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hpr_y : expect3DTypeI N M (lorenzDecoderYPrintedEq88 N M) x y z = y / Real.pi := by
    have hf : lorenzDecoderYPrintedEq88 N M =
        fun _ ps _ => (4 * Real.sqrt 2 / (N * M * Real.pi)) * Real.sin ps := by
      funext th ps a; unfold lorenzDecoderYPrintedEq88; ring
    rw [hf, hdeg0, hsy]; field_simp [hNne, hMne, hpine, hs2ne]; ring
  have hpr_xz : expect3DTypeI N M (lorenzDecoderXZPrintedEq88 N M) x y z =
      x * z / 2 + (3 * Real.pi / 8 - 3 / 4) * y := by
    have hf : lorenzDecoderXZPrintedEq88 N M =
        fun th ps a => (12 * Real.sqrt 2 / (N * M)) * Real.cos (th - ps) * (1 + a) -
          ((3 * Real.pi / 4) * (4 * Real.sqrt 2 / (N * M * Real.pi))) * Real.sin ps := by
      funext th ps a; unfold lorenzDecoderXZPrintedEq88 lorenzDecoderYPrintedEq88; ring
    rw [hf, hlin_1_0 _ _ (fun th ps => Real.cos (th - ps)) (fun _ ps => Real.sin ps)
      (by fun_prop) (by fun_prop), hdeg1, hdeg0, hsxz_m, hsy]
    field_simp [hNne, hMne, hpine, hs2ne]; ring
  exact ⟨hex_x, hex_y, hex_z, hex_xz_ex, hex_xz_c, hex_xy, hpr_x, hpr_y, hpr_xz⟩

theorem solution_spherical_basis_lorenz_attractors_and_eq88_90_errata :
    StatementSphericalBasisLorenzAttractorsAndEq88_90Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: All 6 3D spherical basis integrals
    intro x y z
    exact sphere_basis_all x y z
  · -- Part 2: Exact corrected vs printed Eq. (88) Lorenz 3D expectations
    intro N M x y z hN hM hball
    exact lorenz_expect_eval hN hM hball
  · -- Part 3: Concrete nonzero y-contamination witness at (0, 1/2, 0)
    have hval := (lorenz_expect_eval (by norm_num : (0 : ℝ) < 1000) (by norm_num : (0 : ℝ) < 60)
      (by norm_num : (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1)).2.2.2.2.2.2.2.2
    rw [hval]
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  · -- Part 4: Exact Lorenz equilibria and constant phase-space divergence
    intro sig rho bet hsig hbet hrho
    dsimp only
    unfold lorenzF lorenzG lorenzH
    have hsq : Real.sqrt (bet * (rho - 1)) * Real.sqrt (bet * (rho - 1)) = bet * (rho - 1) :=
      Real.mul_self_sqrt (by nlinarith)
    refine ⟨by ring, by ring, by ring, by ring, by ring, by nlinarith,
      by ring, by ring, by nlinarith, by ring⟩
  · -- Part 5: Shifted pitchfork equilibrium structure under printed Eqs. (89)-(90)
    intro tauS sig rho bet x y z htau hsig hbet hEqs
    rcases hEqs with ⟨hF, hG, hH⟩
    unfold lorenzPrintedRateF lorenzF at hF
    unfold lorenzPrintedRateG lorenzG at hG
    unfold lorenzPrintedRateH lorenzH at hH
    have htaune : tauS ≠ 0 := ne_of_gt htau
    have hsigne : sig ≠ 0 := ne_of_gt hsig
    have hF0 : -x + sig * (y - x) = 0 := (div_eq_zero_iff.mp hF).resolve_right htaune
    have hG0 : -y + (x * (rho - z) - y) = 0 := (div_eq_zero_iff.mp hG).resolve_right htaune
    have hH0 : -z + (x * y - bet * z) = 0 := (div_eq_zero_iff.mp hH).resolve_right htaune
    have hy_eq : y = ((sig + 1) / sig) * x := by
      field_simp [hsigne]; linarith
    by_cases hx0 : x = 0
    · left
      have hy0 : y = 0 := by rw [hy_eq, hx0, mul_zero]
      have hz0 : z = 0 := by
        have : (1 + bet) * z = 0 := by rw [hx0, hy0] at hH0; linarith
        exact (mul_eq_zero.mp this).resolve_left (by linarith)
      exact ⟨hx0, hy0, hz0⟩
    · right
      have hz_eq : z = rho - 2 * (sig + 1) / sig := by
        have hG1 : x * (rho - z - 2 * (sig + 1) / sig) = 0 := by
          rw [hy_eq] at hG0
          field_simp [hsigne] at hG0 ⊢
          linarith
        have hzero := (mul_eq_zero.mp hG1).resolve_left hx0
        linarith
      have hz_nonneg : 0 ≤ z := by
        have hxy : x * y = ((sig + 1) / sig) * x ^ 2 := by rw [hy_eq]; ring
        have hz_val : (1 + bet) * z = ((sig + 1) / sig) * x ^ 2 := by linarith
        have hrhs_nn : 0 ≤ ((sig + 1) / sig) * x ^ 2 := by positivity
        nlinarith
      exact ⟨by linarith, hy_eq, hz_eq⟩
  · -- Part 6: Concrete pitchfork disappearance witness at sigma = 10, rho = 2 < 2.2
    intro x y z hEqs
    rcases hEqs with ⟨hF, hG, hH⟩
    unfold lorenzPrintedRateF lorenzF at hF
    unfold lorenzPrintedRateG lorenzG at hG
    unfold lorenzPrintedRateH lorenzH at hH
    have hF0 : -x + 10 * (y - x) = 0 := (div_eq_zero_iff.mp hF).resolve_right (by norm_num)
    have hG0 : -y + (x * (2 - z) - y) = 0 := (div_eq_zero_iff.mp hG).resolve_right (by norm_num)
    have hH0 : -z + (x * y - 8 / 3 * z) = 0 := (div_eq_zero_iff.mp hH).resolve_right (by norm_num)
    have hy : y = (11 / 10 : ℝ) * x := by linarith
    have hz : z = (3 / 11 : ℝ) * (x * y) := by linarith
    have hx_eq : x * (-(1 / 5 : ℝ) - (3 / 10 : ℝ) * x ^ 2) = 0 := by
      rw [hy] at hz hG0; rw [hz] at hG0; linarith
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp hx_eq with h0 | hneg
      · exact h0
      · nlinarith [sq_nonneg x]
    subst hx0
    have hy0 : y = 0 := by linarith
    subst hy0
    have hz0 : z = 0 := by linarith
    exact ⟨rfl, rfl, hz0⟩

end BioProblems.PrescribedMeanFieldSpikingNEF
