import BioProblems.Statements.NonlinearHawkesSpikingStability

/-!
# Proofs for On the Stability and Dynamics of Stochastic Spiking Neuron Models: Nonlinear Hawkes Process and Point Process GLMs

Complete machine-checked Lean 4 proofs for Felipe Gerhard, Moritz Deger, and
Wilson Truccolo (2017), *PLoS Computational Biology* 13(2): e1005390
(DOI:10.1371/journal.pcbi.1005390, PMC5325182, PMID:28234899).
-/

namespace BioProblems.NonlinearHawkesSpikingStability

/-! ## Section 0: Elementary exponential, Taylor, and improper-integral helpers -/

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  have h := hasDerivAt_exp_mul (-1) x
  have hfn : (fun t : ℝ => Real.exp ((-1 : ℝ) * t)) = (fun t : ℝ => Real.exp (-t)) := by
    funext t; congr 1; ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x).deriv]
        exact hf' x (le_of_lt (by simpa [interior_Ici] using hx)))
  have hle : f 0 ≤ f y := hmono (Set.mem_Ici.mpr (le_refl 0)) hy hy
  linarith

private lemma exp_neg_ge_cubic {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have hd_pow : ∀ (n : ℕ) (c x : ℝ),
      HasDerivAt (fun t : ℝ => t ^ n / c) ((n : ℝ) * x ^ (n - 1) / c) x :=
    fun n c x => (hasDerivAt_pow n x).div_const c
  have h2 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := fun x hx => by
    have h := nonneg_of_deriv_nonneg
      (f := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (f' := fun t => Real.exp (-t) - (1 - t)) (by norm_num)
      (fun t => (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
        (hd_pow 2 2 t)).fun_sub (hasDerivAt_exp_neg t)).congr_deriv (by norm_num; ring)))
      (fun t _ => by linarith [Real.add_one_le_exp (-t)]) hx
    linarith
  have h3 := nonneg_of_deriv_nonneg
    (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
    (f' := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by norm_num)
    (fun t => (((hasDerivAt_exp_neg t).fun_sub
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
        (hd_pow 2 2 t)).fun_sub (hd_pow 3 6 t))).congr_deriv (by norm_num; ring)))
    (fun t ht => by linarith [h2 t ht]) hy
  linarith

private lemma exp_neg_ge_quintic {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  have hd_pow : ∀ (n : ℕ) (c x : ℝ),
      HasDerivAt (fun t : ℝ => t ^ n / c) ((n : ℝ) * x ^ (n - 1) / c) x :=
    fun n c x => (hasDerivAt_pow n x).div_const c
  have h4 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 :=
    fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
        (f' := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (by norm_num)
        (fun t => ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          (hd_pow 2 2 t)).fun_sub (hd_pow 3 6 t)).fun_add (hd_pow 4 24 t)).fun_sub
          (hasDerivAt_exp_neg t)).congr_deriv (by norm_num; ring))
        (fun t ht => by linarith [exp_neg_ge_cubic ht]) hx
      linarith
  have h5 := nonneg_of_deriv_nonneg
    (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
    (f' := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t)) (by norm_num)
    (fun t => ((hasDerivAt_exp_neg t).fun_sub
      ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
        (hd_pow 2 2 t)).fun_sub (hd_pow 3 6 t)).fun_add (hd_pow 4 24 t)).fun_sub
        (hd_pow 5 120 t))).congr_deriv (by norm_num; ring))
    (fun t ht => by linarith [h4 t ht]) hy
  linarith

private lemma exp_neg_le_inv_poly {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : 0 < n) :
    Real.exp (-y) ≤ (∑ k ∈ Finset.range n, y ^ k / (Nat.factorial k : ℝ))⁻¹ := by
  have hpos : 0 < ∑ k ∈ Finset.range n, y ^ k / (Nat.factorial k : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
    have hle := Finset.single_le_sum
      (f := fun k : ℕ => y ^ k / (Nat.factorial k : ℝ))
      (fun k _ => div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _)) h0
    simp at hle; linarith
  have hsum : ∑ k ∈ Finset.range n, y ^ k / (Nat.factorial k : ℝ) ≤ Real.exp y :=
    Real.sum_le_exp_of_nonneg hy n
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos y) hpos).mpr hsum

private lemma exp_pos_le_of_cubic_split {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (hden : 0 < 1 - (x / m) + (x / m) ^ 2 / 2 - (x / m) ^ 3 / 6) :
    Real.exp x ≤ (1 - (x / m) + (x / m) ^ 2 / 2 - (x / m) ^ 3 / 6)⁻¹ ^ m := by
  have hy : 0 ≤ x / m := div_nonneg hx (Nat.cast_nonneg m)
  have h1 : 1 - (x / m) + (x / m) ^ 2 / 2 - (x / m) ^ 3 / 6 ≤ Real.exp (-(x / m)) :=
    exp_neg_ge_cubic hy
  have h2 : Real.exp (x / m) ≤ (1 - (x / m) + (x / m) ^ 2 / 2 - (x / m) ^ 3 / 6)⁻¹ := by
    have := (inv_le_inv₀ (Real.exp_pos (-(x / m))) hden).mpr h1
    simpa [Real.exp_neg] using this
  have hpow : (Real.exp (x / m)) ^ m ≤
      ((1 - (x / m) + (x / m) ^ 2 / 2 - (x / m) ^ 3 / 6)⁻¹) ^ m :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 m
  have heq : (Real.exp (x / m)) ^ m = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    field_simp [hm0]
  rwa [heq] at hpow

private lemma exp_pos_ge_of_poly_split {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∑ k ∈ Finset.range n, (x / m) ^ k / (Nat.factorial k : ℝ)) ^ m ≤ Real.exp x := by
  have hy : 0 ≤ x / m := div_nonneg hx (Nat.cast_nonneg m)
  have hsum : ∑ k ∈ Finset.range n, (x / m) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (x / m) :=
    Real.sum_le_exp_of_nonneg hy n
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, (x / m) ^ k / (Nat.factorial k : ℝ) :=
    Finset.sum_nonneg (fun k _ => div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _))
  have hpow := pow_le_pow_left₀ hnonneg hsum m
  have heq : (Real.exp (x / m)) ^ m = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    field_simp [hm0]
  rwa [heq] at hpow

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma tendsto_exp_neg_mul_sub_atTop {a t0 : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * (t - t0))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ => -a * (t - t0)) Filter.atTop Filter.atBot :=
    (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -t0))).const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha)
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_mul_exp_neg_mul_sub_atTop {a t0 : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => t * Real.exp (-a * (t - t0))) Filter.atTop (nhds 0) := by
  have hhalf : 0 < a / 2 := half_pos ha
  have hupper : Filter.Tendsto
      (fun t : ℝ => (2 / a) * Real.exp (a * t0) * Real.exp (-(a / 2) * t))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hhalf).const_mul ((2 / a) * Real.exp (a * t0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht (le_of_lt (Real.exp_pos _))
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 : (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
      linarith [Real.add_one_le_exp ((a / 2) * t)]
    have h2 : t * Real.exp (-(a / 2) * t) ≤ 2 / a := by
      have hmul : (a / 2) * (t * Real.exp (-(a / 2) * t)) ≤ 1 := by
        calc
          (a / 2) * (t * Real.exp (-(a / 2) * t))
              = ((a / 2) * t) * Real.exp (-((a / 2) * t)) := by ring_nf
          _ ≤ Real.exp ((a / 2) * t) * Real.exp (-((a / 2) * t)) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add]; simp
      have hdiv := mul_le_mul_of_nonneg_left hmul (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) ha))
      have hsimp : (2 / a) * ((a / 2) * (t * Real.exp (-(a / 2) * t))) =
          t * Real.exp (-(a / 2) * t) := by
        field_simp [ne_of_gt ha]
      linarith
    have hfac : t * Real.exp (-a * (t - t0)) =
        (t * Real.exp (-(a / 2) * t)) * (Real.exp (a * t0) * Real.exp (-(a / 2) * t)) := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hfac]
    have hpos : 0 ≤ Real.exp (a * t0) * Real.exp (-(a / 2) * t) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    calc
      (t * Real.exp (-(a / 2) * t)) * (Real.exp (a * t0) * Real.exp (-(a / 2) * t))
          ≤ (2 / a) * (Real.exp (a * t0) * Real.exp (-(a / 2) * t)) :=
        mul_le_mul_of_nonneg_right h2 hpos
      _ = (2 / a) * Real.exp (a * t0) * Real.exp (-(a / 2) * t) := by ring

private lemma integrableOn_exp_neg_mul_sub_Ioi {a t0 : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-a * (u - t0))) (Set.Ioi t0) := by
  have h : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (a * t0) * Real.exp (-a * u)) (Set.Ioi t0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t0).const_mul (Real.exp (a * t0))
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← Real.exp_add]
  congr 1; ring

private lemma integral_exp_neg_mul_sub_Ioi {a t0 : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi t0, Real.exp (-a * (u - t0)) = a⁻¹ := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -a⁻¹ * Real.exp (-a * (u - t0)))
      (Real.exp (-a * (x - t0))) x := fun x =>
    (((Real.hasDerivAt_exp (-a * (x - t0))).comp x
      (((hasDerivAt_id' x).sub_const t0).const_mul (-a))).const_mul (-a⁻¹)).congr_deriv (by
        field_simp [ne_of_gt ha])
  have htend : Filter.Tendsto (fun u : ℝ => -a⁻¹ * Real.exp (-a * (u - t0)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_sub_atTop (t0 := t0) ha).const_mul (-a⁻¹)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hderiv x) (integrableOn_exp_neg_mul_sub_Ioi (t0 := t0) ha) htend
  simpa [sub_self, Real.exp_zero] using hint

private lemma integrableOn_exp_neg_div_Ioi {tau t0 : ℝ} (htau : 0 < tau) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u / tau)) (Set.Ioi t0) := by
  have h : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (-(tau⁻¹) * u)) (Set.Ioi t0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr htau)) t0
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only; congr 1; ring

private lemma integral_exp_neg_div_Ioi {tau t0 : ℝ} (htau : 0 < tau) :
    ∫ u in Set.Ioi t0, Real.exp (-u / tau) = tau * Real.exp (-t0 / tau) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -tau * Real.exp (-u / tau))
      (Real.exp (-x / tau)) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => -u / tau) (-tau⁻¹) x := by
      have := ((hasDerivAt_id' x).neg).div_const tau
      exact this.congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-x / tau)).comp x h1).const_mul (-tau)).congr_deriv (by
      field_simp [ne_of_gt htau])
  have htend : Filter.Tendsto (fun u : ℝ => -tau * Real.exp (-u / tau))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.exp (-(tau⁻¹) * u)) Filter.atTop (nhds 0) :=
      tendsto_exp_neg_mul_atTop (inv_pos.mpr htau)
    have h2 : (fun u : ℝ => -tau * Real.exp (-u / tau)) =
        (fun u : ℝ => -tau * Real.exp (-(tau⁻¹) * u)) := by
      funext u; congr 2; ring
    rw [h2]
    simpa using h1.const_mul (-tau)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hderiv x) (integrableOn_exp_neg_div_Ioi (t0 := t0) htau) htend
  simpa using hint

private lemma integral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    ∫ u in Set.Ioi a, f u = (∫ u in a..b, f u) + ∫ u in Set.Ioi b, f u := by
  have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hf1 : MeasureTheory.IntegrableOn f (Set.Ioc a b) :=
    hf.mono_set (by rw [← hunion]; exact Set.subset_union_left)
  have hf2 : MeasureTheory.IntegrableOn f (Set.Ioi b) :=
    hf.mono_set (by rw [← hunion]; exact Set.subset_union_right)
  rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hf1 hf2,
    intervalIntegral.integral_of_le hab]

private lemma integrableOn_mul_exp_neg_mul_sub_Ioi {a t0 : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-a * (u - t0))) (Set.Ioi t0) := by
  have hhalf : 0 < a / 2 := half_pos ha
  have hdom : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((|t0| + 2 / a) : ℝ) * Real.exp (-(a / 2) * (u - t0))) (Set.Ioi t0) :=
    (integrableOn_exp_neg_mul_sub_Ioi (t0 := t0) hhalf).const_mul (|t0| + 2 / a)
  refine hdom.mono' ?_ ?_
  · exact (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u - t0 := le_of_lt (sub_pos.mpr hu)
    have htri : |u| ≤ |t0| + (u - t0) := by
      calc
        |u| = |t0 + (u - t0)| := by ring_nf
        _ ≤ |t0| + |u - t0| := abs_add_le _ _
        _ = |t0| + (u - t0) := by rw [abs_of_nonneg hu0]
    have hbound : (u - t0) * Real.exp (-(a / 2) * (u - t0)) ≤ 2 / a := by
      have h1 : (a / 2) * (u - t0) ≤ Real.exp ((a / 2) * (u - t0)) := by
        linarith [Real.add_one_le_exp ((a / 2) * (u - t0))]
      have hmul : (a / 2) * ((u - t0) * Real.exp (-(a / 2) * (u - t0))) ≤ 1 := by
        calc
          (a / 2) * ((u - t0) * Real.exp (-(a / 2) * (u - t0)))
              = ((a / 2) * (u - t0)) * Real.exp (-((a / 2) * (u - t0))) := by ring_nf
          _ ≤ Real.exp ((a / 2) * (u - t0)) * Real.exp (-((a / 2) * (u - t0))) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add]; simp
      have hdiv := mul_le_mul_of_nonneg_left hmul (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) ha))
      have hsimp : (2 / a) * ((a / 2) * ((u - t0) * Real.exp (-(a / 2) * (u - t0)))) =
          (u - t0) * Real.exp (-(a / 2) * (u - t0)) := by
        field_simp [ne_of_gt ha]
      linarith
    have hexp_le1 : Real.exp (-(a / 2) * (u - t0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hsplit : Real.exp (-a * (u - t0)) =
        Real.exp (-(a / 2) * (u - t0)) * Real.exp (-(a / 2) * (u - t0)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hsplit]
    calc
      |u| * (Real.exp (-(a / 2) * (u - t0)) * Real.exp (-(a / 2) * (u - t0)))
          ≤ (|t0| + (u - t0)) *
              (Real.exp (-(a / 2) * (u - t0)) * Real.exp (-(a / 2) * (u - t0))) :=
        mul_le_mul_of_nonneg_right htri (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      _ = (|t0| * Real.exp (-(a / 2) * (u - t0)) +
            (u - t0) * Real.exp (-(a / 2) * (u - t0))) *
            Real.exp (-(a / 2) * (u - t0)) := by ring
      _ ≤ (|t0| * 1 + 2 / a) * Real.exp (-(a / 2) * (u - t0)) := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        linarith [mul_le_mul_of_nonneg_left hexp_le1 (abs_nonneg t0)]
      _ = (|t0| + 2 / a) * Real.exp (-(a / 2) * (u - t0)) := by ring

/-! ## Section 1: General QR renewal, continuity, and Theorem 1 -/

private lemma survivorFromHazard_props
    {tref m M : ℝ} {lam : ℝ → ℝ}
    (htref : 0 < tref) (hm : 0 < m) (_hmM : m ≤ M)
    (hcont : ContinuousOn lam (Set.Ici tref))
    (hbd : ∀ u : ℝ, tref ≤ u → m ≤ lam u ∧ lam u ≤ M) :
    (∀ tau : ℝ, tref < tau →
      HasDerivAt (survivorFromHazard tref lam) (-isiDensityFromHazard tref lam tau) tau) ∧
    (∀ tau : ℝ, tref ≤ tau →
      Real.exp (-M * (tau - tref)) ≤ survivorFromHazard tref lam tau ∧
      survivorFromHazard tref lam tau ≤ Real.exp (-m * (tau - tref))) ∧
    MeasureTheory.IntegrableOn (survivorFromHazard tref lam) (Set.Ioi tref) ∧
    (∫ tau in Set.Ioi tref, isiDensityFromHazard tref lam tau = 1) ∧
    (∫ tau in Set.Ioi tref, tau * isiDensityFromHazard tref lam tau =
      tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau) ∧
    (m / (1 + m * tref) ≤ (tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau)⁻¹ ∧
      (tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau)⁻¹ ≤ M / (1 + M * tref) ∧
      M / (1 + M * tref) < lambdaMax tref) := by
  have hM : 0 < M := lt_of_lt_of_le hm _hmM
  let Λ : ℝ → ℝ := fun tau => ∫ u in tref..tau, lam u
  have hInt : ∀ tau : ℝ, tref ≤ tau → IntervalIntegrable lam MeasureTheory.volume tref tau :=
    fun tau htau => (hcont.mono (fun u hu => by
      rw [Set.uIcc_of_le htau] at hu; exact hu.1)).intervalIntegrable
  have hΛ_bd : ∀ tau : ℝ, tref ≤ tau → m * (tau - tref) ≤ Λ tau ∧ Λ tau ≤ M * (tau - tref) := by
    intro tau htau
    have h1 : ∫ u in tref..tau, (m : ℝ) ≤ ∫ u in tref..tau, lam u :=
      intervalIntegral.integral_mono_on htau intervalIntegrable_const (hInt tau htau)
        (fun u hu => (hbd u hu.1).1)
    have h2 : ∫ u in tref..tau, lam u ≤ ∫ u in tref..tau, (M : ℝ) :=
      intervalIntegral.integral_mono_on htau (hInt tau htau) intervalIntegrable_const
        (fun u hu => (hbd u hu.1).2)
    simpa [Λ, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using And.intro h1 h2
  have hΛ_deriv : ∀ tau : ℝ, tref < tau → HasDerivAt Λ (lam tau) tau := by
    intro tau htau
    have hmem : Set.Ioi tref ∈ nhds tau := isOpen_Ioi.mem_nhds htau
    have hca : ContinuousAt lam tau :=
      (hcont tau (le_of_lt htau)).continuousAt
        (Filter.mem_of_superset hmem (fun x hx => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx))))
    have hsm : StronglyMeasurableAtFilter lam (nhds tau) MeasureTheory.volume :=
      (hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi tau htau
    exact intervalIntegral.integral_hasDerivAt_right (hInt tau (le_of_lt htau)) hsm hca
  have hΛ_contAt_tref : ContinuousWithinAt Λ (Set.Ici tref) tref := by
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    refine ⟨eps / M, div_pos heps hM, fun tau htau hdist => ?_⟩
    have hge : tref ≤ tau := htau
    have hle : tau - tref < eps / M := by
      have h1 : |tau - tref| < eps / M := by simpa [Real.dist_eq] using hdist
      rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at h1
    have hΛ0 : Λ tref = 0 := intervalIntegral.integral_same
    have hbd_tau := hΛ_bd tau hge
    have hnonneg : 0 ≤ Λ tau := le_trans (mul_nonneg (le_of_lt hm) (sub_nonneg.mpr hge)) hbd_tau.1
    rw [Real.dist_eq, hΛ0, sub_zero, abs_of_nonneg hnonneg]
    calc
      Λ tau ≤ M * (tau - tref) := hbd_tau.2
      _ < M * (eps / M) := mul_lt_mul_of_pos_left hle hM
      _ = eps := by field_simp [ne_of_gt hM]
  have hS_eq_Ioi : ∀ tau : ℝ, tref < tau →
      survivorFromHazard tref lam tau = Real.exp (-Λ tau) := by
    intro tau htau
    simp [survivorFromHazard, not_le.mpr htau, Λ]
  have hS_eq_Ici : ∀ tau : ℝ, tref ≤ tau →
      survivorFromHazard tref lam tau = Real.exp (-Λ tau) := by
    intro tau htau
    rcases eq_or_lt_of_le htau with rfl | hlt
    · simp [survivorFromHazard, Λ]
    · exact hS_eq_Ioi tau hlt
  have hS_deriv : ∀ tau : ℝ, tref < tau →
      HasDerivAt (survivorFromHazard tref lam) (-isiDensityFromHazard tref lam tau) tau := by
    intro tau htau
    have hd_exp : HasDerivAt (fun t => Real.exp (-Λ t))
        (-(Real.exp (-Λ tau) * lam tau)) tau :=
      ((hΛ_deriv tau htau).fun_neg.exp).congr_deriv (by ring)
    have hev : (fun t => Real.exp (-Λ t)) =ᶠ[nhds tau] survivorFromHazard tref lam := by
      filter_upwards [isOpen_Ioi.mem_nhds htau] with t ht
      exact (hS_eq_Ioi t ht).symm
    have hd := hd_exp.congr_of_eventuallyEq hev.symm
    simpa [isiDensityFromHazard, not_le.mpr htau, hS_eq_Ioi tau htau] using hd
  have hS_bd : ∀ tau : ℝ, tref ≤ tau →
      Real.exp (-M * (tau - tref)) ≤ survivorFromHazard tref lam tau ∧
      survivorFromHazard tref lam tau ≤ Real.exp (-m * (tau - tref)) := by
    intro tau htau
    rw [hS_eq_Ici tau htau]
    have h := hΛ_bd tau htau
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hS_contOn : ContinuousOn (fun t => Real.exp (-Λ t)) (Set.Ici tref) := by
    intro tau htau
    rcases eq_or_lt_of_le (Set.mem_Ici.mp htau) with rfl | hlt
    · exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt hΛ_contAt_tref.neg)
    · exact ((hΛ_deriv tau hlt).fun_neg.exp).continuousAt.continuousWithinAt
  have hS_int : MeasureTheory.IntegrableOn (survivorFromHazard tref lam) (Set.Ioi tref) := by
    refine (integrableOn_exp_neg_mul_sub_Ioi (t0 := tref) hm).mono' ?_ ?_
    · have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => Real.exp (-Λ t))
          (MeasureTheory.volume.restrict (Set.Ioi tref)) :=
        (hS_contOn.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      exact hmeas.congr (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hS_eq_Ioi t ht).symm)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hb := hS_bd t (le_of_lt ht)
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hb.1)]
      exact hb.2
  have hP_int : MeasureTheory.IntegrableOn (isiDensityFromHazard tref lam) (Set.Ioi tref) := by
    refine ((integrableOn_exp_neg_mul_sub_Ioi (t0 := tref) hm).const_mul M).mono' ?_ ?_
    · have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => Real.exp (-Λ t) * lam t)
          (MeasureTheory.volume.restrict (Set.Ioi tref)) :=
        ((hS_contOn.mono Set.Ioi_subset_Ici_self).mul
          (hcont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
      exact hmeas.congr (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        simp [isiDensityFromHazard, not_le.mpr (Set.mem_Ioi.mp ht), hS_eq_Ioi t (Set.mem_Ioi.mp ht)])
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hgt : tref < t := Set.mem_Ioi.mp ht
      have hb := hS_bd t (le_of_lt hgt)
      have hl := hbd t (le_of_lt hgt)
      have hP : isiDensityFromHazard tref lam t = survivorFromHazard tref lam t * lam t := by
        simp [isiDensityFromHazard, not_le.mpr hgt]
      rw [hP, Real.norm_eq_abs, abs_mul,
        abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hb.1),
        abs_of_pos (lt_of_lt_of_le hm hl.1)]
      calc
        survivorFromHazard tref lam t * lam t
            ≤ Real.exp (-m * (t - tref)) * M :=
          mul_le_mul hb.2 hl.2 (le_of_lt (lt_of_lt_of_le hm hl.1)) (le_of_lt (Real.exp_pos _))
        _ = M * Real.exp (-m * (t - tref)) := by ring
  have htP_int : MeasureTheory.IntegrableOn
      (fun tau => tau * isiDensityFromHazard tref lam tau) (Set.Ioi tref) := by
    refine ((integrableOn_mul_exp_neg_mul_sub_Ioi (t0 := tref) hm).const_mul M).mono' ?_ ?_
    · have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => t * (Real.exp (-Λ t) * lam t))
          (MeasureTheory.volume.restrict (Set.Ioi tref)) :=
        (continuousOn_id.mul ((hS_contOn.mono Set.Ioi_subset_Ici_self).mul
          (hcont.mono Set.Ioi_subset_Ici_self))).aestronglyMeasurable measurableSet_Ioi
      exact hmeas.congr (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        simp [isiDensityFromHazard, not_le.mpr (Set.mem_Ioi.mp ht), hS_eq_Ioi t (Set.mem_Ioi.mp ht)])
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hgt : tref < t := Set.mem_Ioi.mp ht
      have ht_pos : 0 < t := lt_trans htref hgt
      have hb := hS_bd t (le_of_lt hgt)
      have hl := hbd t (le_of_lt hgt)
      have hP : isiDensityFromHazard tref lam t = survivorFromHazard tref lam t * lam t := by
        simp [isiDensityFromHazard, not_le.mpr hgt]
      rw [hP, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht_pos,
        abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hb.1),
        abs_of_pos (lt_of_lt_of_le hm hl.1)]
      calc
        t * (survivorFromHazard tref lam t * lam t)
            ≤ t * (Real.exp (-m * (t - tref)) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hb.2 hl.2 (le_of_lt (lt_of_lt_of_le hm hl.1)) (le_of_lt (Real.exp_pos _)))
            (le_of_lt ht_pos)
        _ = M * (t * Real.exp (-m * (t - tref))) := by ring
  have hS_tendsto : Filter.Tendsto (fun t => -Real.exp (-Λ t)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t => Real.exp (-Λ t)) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_exp_neg_mul_sub_atTop (t0 := tref) hm) ?_ ?_
      · filter_upwards with t; exact le_of_lt (Real.exp_pos _)
      · filter_upwards [Filter.eventually_ge_atTop tref] with t ht
        exact Real.exp_le_exp.mpr (by linarith [(hΛ_bd t ht).1])
    simpa using h0.neg
  have hP_norm : ∫ tau in Set.Ioi tref, isiDensityFromHazard tref lam tau = 1 := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => -Real.exp (-Λ t))
      (f' := isiDensityFromHazard tref lam)
      (a := tref) (m := 0)
      (hS_contOn tref (le_refl tref)).neg
      (fun tau htau => by
        have hgt : tref < tau := Set.mem_Ioi.mp htau
        have hd := ((hΛ_deriv tau hgt).fun_neg.exp).fun_neg
        have hval : -(-(Real.exp (-Λ tau) * lam tau)) = isiDensityFromHazard tref lam tau := by
          simp [isiDensityFromHazard, not_le.mpr hgt, hS_eq_Ioi tau hgt]
        exact hd.congr_deriv (by rw [← hval]; ring))
      hP_int
      hS_tendsto
    simpa [Λ] using h
  have hIBP : ∫ tau in Set.Ioi tref, tau * isiDensityFromHazard tref lam tau =
      tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau := by
    have htS_tendsto : Filter.Tendsto (fun t => -(t * Real.exp (-Λ t))) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t => t * Real.exp (-Λ t)) Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_mul_exp_neg_mul_sub_atTop (t0 := tref) hm) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_nonneg ht (le_of_lt (Real.exp_pos _))
        · filter_upwards [Filter.eventually_ge_atTop tref] with t ht
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [(hΛ_bd t ht).1])) (le_of_lt (lt_of_lt_of_le htref ht))
      simpa using h0.neg
    have hdiff_int := htP_int.sub hS_int
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => -(t * Real.exp (-Λ t)))
      (f' := fun t => t * isiDensityFromHazard tref lam t - survivorFromHazard tref lam t)
      (a := tref) (m := 0)
      ((continuousWithinAt_id.mul (hS_contOn tref (le_refl tref))).neg)
      (fun tau htau => by
        have hgt : tref < tau := Set.mem_Ioi.mp htau
        have hd1 := ((hasDerivAt_id' tau).mul ((hΛ_deriv tau hgt).fun_neg.exp)).fun_neg
        have hval : tau * isiDensityFromHazard tref lam tau - survivorFromHazard tref lam tau =
            -(1 * Real.exp (-Λ tau) + tau * (Real.exp (-Λ tau) * -lam tau)) := by
          simp [isiDensityFromHazard, not_le.mpr hgt, hS_eq_Ioi tau hgt]; ring
        exact hd1.congr_deriv hval.symm)
      hdiff_int
      htS_tendsto
    have hsub : ∫ tau in Set.Ioi tref,
        (tau * isiDensityFromHazard tref lam tau - survivorFromHazard tref lam tau) =
        (∫ tau in Set.Ioi tref, tau * isiDensityFromHazard tref lam tau) -
          ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau :=
      MeasureTheory.integral_sub htP_int hS_int
    rw [hsub] at h
    simp only [Λ, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
      zero_sub, neg_neg] at h
    linarith
  have hI_lo : M⁻¹ ≤ ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau := by
    rw [← integral_exp_neg_mul_sub_Ioi (t0 := tref) hM]
    exact MeasureTheory.setIntegral_mono_on
      (integrableOn_exp_neg_mul_sub_Ioi (t0 := tref) hM) hS_int measurableSet_Ioi
      (fun u hu => (hS_bd u (le_of_lt hu)).1)
  have hI_hi : ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau ≤ m⁻¹ := by
    rw [← integral_exp_neg_mul_sub_Ioi (t0 := tref) hm]
    exact MeasureTheory.setIntegral_mono_on
      hS_int (integrableOn_exp_neg_mul_sub_Ioi (t0 := tref) hm) measurableSet_Ioi
      (fun u hu => (hS_bd u (le_of_lt hu)).2)
  have hden_pos : 0 < tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau := by
    linarith [inv_pos.mpr hM]
  have hden_lo : tref + M⁻¹ ≤ tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau := by
    linarith
  have hden_hi : tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau ≤ tref + m⁻¹ := by
    linarith
  have hf_lo : m / (1 + m * tref) ≤
      (tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau)⁻¹ := by
    have heq : m / (1 + m * tref) = (tref + m⁻¹)⁻¹ := by
      have hm0 : m ≠ 0 := ne_of_gt hm
      have h1 : 1 + m * tref ≠ 0 := by nlinarith
      field_simp [hm0, h1]; ring
    rw [heq]
    exact (inv_le_inv₀ (by linarith [inv_pos.mpr hm]) hden_pos).mpr hden_hi
  have hf_hi : (tref + ∫ tau in Set.Ioi tref, survivorFromHazard tref lam tau)⁻¹ ≤
      M / (1 + M * tref) := by
    have heq : M / (1 + M * tref) = (tref + M⁻¹)⁻¹ := by
      have hM0 : M ≠ 0 := ne_of_gt hM
      have h1 : 1 + M * tref ≠ 0 := by nlinarith
      field_simp [hM0, h1]; ring
    rw [heq]
    exact (inv_le_inv₀ hden_pos (by linarith [inv_pos.mpr hM])).mpr hden_lo
  have hceil : M / (1 + M * tref) < lambdaMax tref := by
    unfold lambdaMax
    have h1 : 0 < 1 + M * tref := by nlinarith
    rw [div_lt_iff₀ h1]
    have : tref⁻¹ * (1 + M * tref) = tref⁻¹ + M := by
      field_simp [ne_of_gt htref]
    linarith [inv_pos.mpr htref]
  exact ⟨hS_deriv, hS_bd, hS_int, hP_norm, hIBP, hf_lo, hf_hi, hceil⟩

private lemma qrTailIntegral_continuousOn_and_bound
    {tref B : ℝ} {eta : ℝ → ℝ} (_hB : 0 ≤ B)
    (hbd : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ B)
    (hint : MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref)) :
    ContinuousOn (qrTailIntegral eta) (Set.Ici tref) ∧
    (∀ tau : ℝ, tref ≤ tau →
      |qrTailIntegral eta tau| ≤ ∫ u in Set.Ioi tref, |qrGamma eta u|) := by
  have habs_int : MeasureTheory.IntegrableOn (fun u => |qrGamma eta u|) (Set.Ioi tref) :=
    hint.norm
  have hbound : ∀ tau : ℝ, tref ≤ tau →
      |qrTailIntegral eta tau| ≤ ∫ u in Set.Ioi tref, |qrGamma eta u| := by
    intro tau htau
    have hsub : Set.Ioi tau ⊆ Set.Ioi tref := Set.Ioi_subset_Ioi htau
    calc
      |qrTailIntegral eta tau|
          ≤ ∫ u in Set.Ioi tau, |qrGamma eta u| := by
        simpa [qrTailIntegral, Real.norm_eq_abs] using
          (MeasureTheory.norm_integral_le_integral_norm
            (f := qrGamma eta) (μ := MeasureTheory.volume.restrict (Set.Ioi tau)))
      _ ≤ ∫ u in Set.Ioi tref, |qrGamma eta u| :=
        MeasureTheory.setIntegral_mono_set habs_int
          (Filter.Eventually.of_forall (fun u => abs_nonneg _))
          (Filter.Eventually.of_forall hsub)
  have hcont : ContinuousOn (qrTailIntegral eta) (Set.Ici tref) := by
    have hL : 0 < Real.exp B + 1 := by linarith [Real.exp_pos B]
    rw [Metric.continuousOn_iff]
    intro x hx eps heps
    refine ⟨eps / (Real.exp B + 1), div_pos heps hL, fun y hy hxy => ?_⟩
    have hdiff_le : ∀ a b : ℝ, tref ≤ a → a ≤ b →
        |qrTailIntegral eta a - qrTailIntegral eta b| ≤ (Real.exp B + 1) * (b - a) := by
      intro a b ha hab
      have hsplit := integral_Ioi_split hab (hint.mono_set (Set.Ioi_subset_Ioi ha))
      have heq : qrTailIntegral eta a - qrTailIntegral eta b = ∫ u in a..b, qrGamma eta u := by
        unfold qrTailIntegral; linarith
      rw [heq]
      have hbound_u : ∀ u ∈ Set.uIoc a b, ‖qrGamma eta u‖ ≤ Real.exp B + 1 := by
        intro u hu
        rw [Set.uIoc_of_le hab] at hu
        have hu_tref : tref ≤ u := le_trans ha (le_of_lt hu.1)
        have h1 := (hbd u hu_tref).2
        rw [Real.norm_eq_abs]
        unfold qrGamma
        have hle : Real.exp (eta u) ≤ Real.exp B := Real.exp_le_exp.mpr h1
        have hpos : 0 < Real.exp (eta u) := Real.exp_pos _
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos B]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · calc
        |qrTailIntegral eta y - qrTailIntegral eta x|
            = |qrTailIntegral eta x - qrTailIntegral eta y| := abs_sub_comm _ _
        _ ≤ (Real.exp B + 1) * (y - x) := hdiff_le x y hx hle
        _ ≤ (Real.exp B + 1) * |y - x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hL)
        _ < (Real.exp B + 1) * (eps / (Real.exp B + 1)) := mul_lt_mul_of_pos_left hxy hL
        _ = eps := by field_simp [ne_of_gt hL]
    · calc
        |qrTailIntegral eta y - qrTailIntegral eta x|
            ≤ (Real.exp B + 1) * (x - y) := hdiff_le y x hy hle
        _ = (Real.exp B + 1) * |y - x| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        _ < (Real.exp B + 1) * (eps / (Real.exp B + 1)) := mul_lt_mul_of_pos_left hxy hL
        _ = eps := by field_simp [ne_of_gt hL]
  exact ⟨hcont, hbound⟩

private lemma qrCIF_props
    {c tref B : ℝ} {eta : ℝ → ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hcont : ContinuousOn eta (Set.Ici tref))
    (hbd : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ B)
    (hint : MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref))
    {A0 : ℝ} (hA0 : 0 ≤ A0) :
    let Mg := ∫ u in Set.Ioi tref, |qrGamma eta u|
    ContinuousOn (qrCIF c eta A0) (Set.Ici tref) ∧
    (∀ u : ℝ, tref ≤ u →
      c * Real.exp (-B - A0 * Mg) ≤ qrCIF c eta A0 u ∧
      qrCIF c eta A0 u ≤ c * Real.exp (B + A0 * Mg)) := by
  have htail := qrTailIntegral_continuousOn_and_bound hB hbd hint
  refine ⟨?_, ?_⟩
  · exact continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (hcont.add (continuousOn_const.mul htail.1)))
  · intro u hu
    have h1 := hbd u hu
    have h2 := abs_le.mp (htail.2 u hu)
    unfold qrCIF
    constructor
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hc)
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hc)

private lemma qrTransfer_continuousOn_and_bounds
    {c tref B : ℝ} {eta : ℝ → ℝ}
    (hc : 0 < c) (htref : 0 < tref) (hB : 0 ≤ B)
    (hcont : ContinuousOn eta (Set.Ici tref))
    (hbd : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ B)
    (hint : MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref)) :
    ContinuousOn (qrTransfer c tref eta) (Set.Ici 0) ∧
    (∀ A0 : ℝ, 0 ≤ A0 → 0 < qrTransfer c tref eta A0 ∧ qrTransfer c tref eta A0 < lambdaMax tref) := by
  have htail := qrTailIntegral_continuousOn_and_bound hB hbd hint
  set Mg := ∫ u in Set.Ioi tref, |qrGamma eta u|
  have hMg_nonneg : 0 ≤ Mg :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hbounds : ∀ A0 : ℝ, 0 ≤ A0 →
      0 < qrTransfer c tref eta A0 ∧ qrTransfer c tref eta A0 < lambdaMax tref := by
    intro A0 hA0
    have hcif := qrCIF_props hc hB hcont hbd hint hA0
    set m0 := c * Real.exp (-B - A0 * Mg)
    set M0 := c * Real.exp (B + A0 * Mg)
    have hm0 : 0 < m0 := mul_pos hc (Real.exp_pos _)
    have hmM : m0 ≤ M0 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hc)
    have hsp := survivorFromHazard_props htref hm0 hmM hcif.1 hcif.2
    have hlo := hsp.2.2.2.2.2.1
    have hhi := hsp.2.2.2.2.2.2.1
    have hceil := hsp.2.2.2.2.2.2.2
    have hpos : 0 < m0 / (1 + m0 * tref) := div_pos hm0 (by nlinarith)
    exact ⟨lt_of_lt_of_le hpos hlo, lt_of_le_of_lt hhi hceil⟩
  have hI_cont : ContinuousOn
      (fun A0 : ℝ => ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A0 tau) (Set.Ici 0) := by
    intro A1 hA1
    have hA1_0 : 0 ≤ A1 := Set.mem_Ici.mp hA1
    set m1 := c * Real.exp (-B - A1 * Mg)
    have hm1 : 0 < m1 := mul_pos hc (Real.exp_pos _)
    have hcif1 := qrCIF_props hc hB hcont hbd hint hA1_0
    have hsp1 := survivorFromHazard_props htref hm1
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hB, hA1_0, hMg_nonneg])) (le_of_lt hc))
      hcif1.1 hcif1.2
    have hdiff_bound : ∀ A2 : ℝ, 0 ≤ A2 →
        |(∫ tau in Set.Ioi tref, qrSurvivor c tref eta A2 tau) -
          (∫ tau in Set.Ioi tref, qrSurvivor c tref eta A1 tau)| ≤
        4 * Real.exp (Mg * |A2 - A1|) * (Real.exp (Mg * |A2 - A1|) ^ 2 - 1) / m1 := by
      intro A2 hA2
      set r := Real.exp (Mg * |A2 - A1|)
      have hr1 : 1 ≤ r := Real.one_le_exp (mul_nonneg hMg_nonneg (abs_nonneg _))
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hcif2 := qrCIF_props hc hB hcont hbd hint hA2
      have hsp2 := survivorFromHazard_props htref
        (mul_pos hc (Real.exp_pos _))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hc))
        hcif2.1 hcif2.2
      have hratio : ∀ u : ℝ, tref ≤ u →
          r⁻¹ * qrCIF c eta A1 u ≤ qrCIF c eta A2 u ∧
          qrCIF c eta A2 u ≤ r * qrCIF c eta A1 u := by
        intro u hu
        have hGu : |qrTailIntegral eta u| ≤ Mg := htail.2 u hu
        have habs_mul : |(A2 - A1) * qrTailIntegral eta u| ≤ Mg * |A2 - A1| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hGu (abs_nonneg _)
        have hpair := abs_le.mp habs_mul
        have h1 : qrCIF c eta A2 u =
            Real.exp ((A2 - A1) * qrTailIntegral eta u) * qrCIF c eta A1 u := by
          unfold qrCIF
          rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [h1]
        have hcpos : 0 ≤ qrCIF c eta A1 u := le_of_lt (lt_of_lt_of_le hm1 (hcif1.2 u hu).1)
        constructor
        · have : r⁻¹ ≤ Real.exp ((A2 - A1) * qrTailIntegral eta u) := by
            rw [show r⁻¹ = Real.exp (-(Mg * |A2 - A1|)) from (Real.exp_neg _).symm]
            exact Real.exp_le_exp.mpr hpair.1
          exact mul_le_mul_of_nonneg_right this hcpos
        · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpair.2) hcpos
      have hInt1 : ∀ tau : ℝ, tref ≤ tau →
          IntervalIntegrable (qrCIF c eta A1) MeasureTheory.volume tref tau :=
        fun tau htau => (hcif1.1.mono (by rw [Set.uIcc_of_le htau]; exact fun _ h => h.1)).intervalIntegrable
      have hInt2 : ∀ tau : ℝ, tref ≤ tau →
          IntervalIntegrable (qrCIF c eta A2) MeasureTheory.volume tref tau :=
        fun tau htau => (hcif2.1.mono (by rw [Set.uIcc_of_le htau]; exact fun _ h => h.1)).intervalIntegrable
      have hpt : ∀ tau : ℝ, tref < tau →
          |qrSurvivor c tref eta A2 tau - qrSurvivor c tref eta A1 tau| ≤
            2 * r * (r - r⁻¹) * Real.exp (-(m1 / (2 * r)) * (tau - tref)) := by
        intro tau htau
        have hge : tref ≤ tau := le_of_lt htau
        set L1 := ∫ u in tref..tau, qrCIF c eta A1 u
        set L2 := ∫ u in tref..tau, qrCIF c eta A2 u
        have hL1_lo : m1 * (tau - tref) ≤ L1 := by
          have := intervalIntegral.integral_mono_on hge intervalIntegrable_const (hInt1 tau hge)
            (fun u hu => (hcif1.2 u hu.1).1)
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
          exact this
        have hL1_nonneg : 0 ≤ L1 := le_trans (mul_nonneg (le_of_lt hm1) (sub_nonneg.mpr hge)) hL1_lo
        have hL2_lo : r⁻¹ * L1 ≤ L2 := by
          have := intervalIntegral.integral_mono_on hge ((hInt1 tau hge).const_mul r⁻¹)
            (hInt2 tau hge) (fun u hu => (hratio u hu.1).1)
          simpa [intervalIntegral.integral_const_mul] using this
        have hL2_hi : L2 ≤ r * L1 := by
          have := intervalIntegral.integral_mono_on hge (hInt2 tau hge)
            ((hInt1 tau hge).const_mul r) (fun u hu => (hratio u hu.1).2)
          simpa [intervalIntegral.integral_const_mul] using this
        have hL1_lo' : r⁻¹ * L1 ≤ L1 := by
          have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
          nlinarith
        have hL1_hi' : L1 ≤ r * L1 := by nlinarith
        have hS1_eq : qrSurvivor c tref eta A1 tau = Real.exp (-L1) := by
          simp [qrSurvivor, survivorFromHazard, not_le.mpr htau, L1]
        have hS2_eq : qrSurvivor c tref eta A2 tau = Real.exp (-L2) := by
          simp [qrSurvivor, survivorFromHazard, not_le.mpr htau, L2]
        rw [hS1_eq, hS2_eq]
        have hgap : |Real.exp (-L2) - Real.exp (-L1)| ≤
            Real.exp (-(r⁻¹ * L1)) - Real.exp (-(r * L1)) := by
          have h1a : Real.exp (-(r * L1)) ≤ Real.exp (-L2) := Real.exp_le_exp.mpr (by linarith)
          have h1b : Real.exp (-L2) ≤ Real.exp (-(r⁻¹ * L1)) := Real.exp_le_exp.mpr (by linarith)
          have h2a : Real.exp (-(r * L1)) ≤ Real.exp (-L1) := Real.exp_le_exp.mpr (by linarith)
          have h2b : Real.exp (-L1) ≤ Real.exp (-(r⁻¹ * L1)) := Real.exp_le_exp.mpr (by linarith)
          rw [abs_le]; constructor <;> linarith
        have h1m : Real.exp (-(r⁻¹ * L1)) - Real.exp (-(r * L1)) ≤
            Real.exp (-(r⁻¹ * L1)) * ((r - r⁻¹) * L1) := by
          have hfac : Real.exp (-(r⁻¹ * L1)) - Real.exp (-(r * L1)) =
              Real.exp (-(r⁻¹ * L1)) * (1 - Real.exp (-((r - r⁻¹) * L1))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfac]
          have hlin : 1 - Real.exp (-((r - r⁻¹) * L1)) ≤ (r - r⁻¹) * L1 := by
            linarith [Real.add_one_le_exp (-((r - r⁻¹) * L1))]
          exact mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos _))
        have hue : ∀ u : ℝ, 0 ≤ u → u * Real.exp (-u) ≤ 2 * Real.exp (-u / 2) := by
          intro u hu
          have hle : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
          have hmul : (u / 2) * Real.exp (-u / 2) ≤ 1 := by
            calc
              (u / 2) * Real.exp (-u / 2) ≤ Real.exp (u / 2) * Real.exp (-u / 2) :=
                mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
              _ = 1 := by rw [← Real.exp_add]; rw [show u / 2 + -u / 2 = 0 by ring]; exact Real.exp_zero
          have h2 : u * Real.exp (-u) = (2 * ((u / 2) * Real.exp (-u / 2))) * Real.exp (-u / 2) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add]
            have hhalf : -u / 2 + -u / 2 = -u := by ring
            rw [hhalf]; ring
          rw [h2]
          nlinarith [Real.exp_pos (-u / 2)]
        have hu_nonneg : 0 ≤ r⁻¹ * L1 := mul_nonneg (le_of_lt (inv_pos.mpr hr_pos)) hL1_nonneg
        have hstep := hue (r⁻¹ * L1) hu_nonneg
        have hr_sub_nonneg : 0 ≤ r - r⁻¹ := by
          have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
          linarith
        have hrewrite : Real.exp (-(r⁻¹ * L1)) * ((r - r⁻¹) * L1) =
            r * (r - r⁻¹) * ((r⁻¹ * L1) * Real.exp (-(r⁻¹ * L1))) := by
          field_simp [ne_of_gt hr_pos]
        have hexp_mon : Real.exp (-(r⁻¹ * L1) / 2) ≤ Real.exp (-(m1 / (2 * r)) * (tau - tref)) := by
          apply Real.exp_le_exp.mpr
          have hmul : r⁻¹ * (m1 * (tau - tref)) ≤ r⁻¹ * L1 :=
            mul_le_mul_of_nonneg_left hL1_lo (le_of_lt (inv_pos.mpr hr_pos))
          have heq : -(r⁻¹ * (m1 * (tau - tref))) / 2 = -(m1 / (2 * r)) * (tau - tref) := by
            field_simp [ne_of_gt hr_pos]
          linarith
        calc
          |Real.exp (-L2) - Real.exp (-L1)|
              ≤ Real.exp (-(r⁻¹ * L1)) * ((r - r⁻¹) * L1) := le_trans hgap h1m
          _ = r * (r - r⁻¹) * ((r⁻¹ * L1) * Real.exp (-(r⁻¹ * L1))) := hrewrite
          _ ≤ r * (r - r⁻¹) * (2 * Real.exp (-(r⁻¹ * L1) / 2)) :=
            mul_le_mul_of_nonneg_left hstep (mul_nonneg (le_of_lt hr_pos) hr_sub_nonneg)
          _ ≤ r * (r - r⁻¹) * (2 * Real.exp (-(m1 / (2 * r)) * (tau - tref))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_mon (by norm_num))
              (mul_nonneg (le_of_lt hr_pos) hr_sub_nonneg)
          _ = 2 * r * (r - r⁻¹) * Real.exp (-(m1 / (2 * r)) * (tau - tref)) := by ring
      have ha_pos : 0 < m1 / (2 * r) := div_pos hm1 (mul_pos (by norm_num) hr_pos)
      have hdom_int : MeasureTheory.IntegrableOn
          (fun tau => 2 * r * (r - r⁻¹) * Real.exp (-(m1 / (2 * r)) * (tau - tref)))
          (Set.Ioi tref) :=
        (integrableOn_exp_neg_mul_sub_Ioi (t0 := tref) ha_pos).const_mul (2 * r * (r - r⁻¹))
      have hsub_eq : (∫ tau in Set.Ioi tref, qrSurvivor c tref eta A2 tau) -
          (∫ tau in Set.Ioi tref, qrSurvivor c tref eta A1 tau) =
          ∫ tau in Set.Ioi tref, (qrSurvivor c tref eta A2 tau - qrSurvivor c tref eta A1 tau) :=
        (MeasureTheory.integral_sub hsp2.2.2.1 hsp1.2.2.1).symm
      rw [hsub_eq]
      calc
        |∫ tau in Set.Ioi tref, (qrSurvivor c tref eta A2 tau - qrSurvivor c tref eta A1 tau)|
            ≤ ∫ tau in Set.Ioi tref,
                |qrSurvivor c tref eta A2 tau - qrSurvivor c tref eta A1 tau| := by
          simpa [Real.norm_eq_abs] using
            (MeasureTheory.norm_integral_le_integral_norm
              (f := fun tau => qrSurvivor c tref eta A2 tau - qrSurvivor c tref eta A1 tau)
              (μ := MeasureTheory.volume.restrict (Set.Ioi tref)))
        _ ≤ ∫ tau in Set.Ioi tref,
              2 * r * (r - r⁻¹) * Real.exp (-(m1 / (2 * r)) * (tau - tref)) :=
          MeasureTheory.setIntegral_mono_on (hsp2.2.2.1.sub hsp1.2.2.1).norm hdom_int
            measurableSet_Ioi (fun tau htau => hpt tau htau)
        _ = 2 * r * (r - r⁻¹) * (m1 / (2 * r))⁻¹ := by
          rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_sub_Ioi (t0 := tref) ha_pos]
        _ = 4 * r * (r ^ 2 - 1) / m1 := by
          field_simp [ne_of_gt hr_pos, ne_of_gt hm1]; ring
    have htend0 : Filter.Tendsto
        (fun A2 : ℝ => 4 * Real.exp (Mg * |A2 - A1|) * (Real.exp (Mg * |A2 - A1|) ^ 2 - 1) / m1)
        (nhdsWithin A1 (Set.Ici 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun A2 : ℝ => Mg * |A2 - A1|)
          (nhdsWithin A1 (Set.Ici 0)) (nhds 0) := by
        have hc0 : Continuous (fun A2 : ℝ => Mg * |A2 - A1|) :=
          continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
        have hc1 := hc0.continuousWithinAt (s := Set.Ici 0) (x := A1)
        rw [ContinuousWithinAt, sub_self, abs_zero, mul_zero] at hc1
        exact hc1
      have h2 := (Real.continuous_exp.continuousAt.tendsto.comp h1)
      simp only [Real.exp_zero] at h2
      have h3 := (((h2.const_mul 4).mul
        ((h2.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ))))).div_const m1)
      simpa using h3
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    rcases Metric.tendsto_nhdsWithin_nhds.mp htend0 eps heps with ⟨delta, hdelta, hball⟩
    refine ⟨delta, hdelta, fun A2 hA2 hdist => ?_⟩
    have hlt := hball hA2 hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hlt
    · exact lt_of_le_of_lt (hdiff_bound A2 (Set.mem_Ici.mp hA2)) hlt
    · have hr1 : 1 ≤ Real.exp (Mg * |A2 - A1|) :=
        Real.one_le_exp (mul_nonneg hMg_nonneg (abs_nonneg _))
      have hsq : 0 ≤ Real.exp (Mg * |A2 - A1|) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))) hsq)
        (le_of_lt hm1)
  have htr_cont : ContinuousOn (qrTransfer c tref eta) (Set.Ici 0) := by
    intro A0 hA0
    have hden_ne : tref + ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A0 tau ≠ 0 := by
      have hpos := (hbounds A0 hA0).1
      unfold qrTransfer at hpos
      exact inv_pos.mp hpos |> ne_of_gt
    exact (continuousWithinAt_const.add (hI_cont A0 hA0)).inv₀ hden_ne
  exact ⟨htr_cont, hbounds⟩

private lemma qrTransfer_antitone_of_nonpos_tail
    {c tref B : ℝ} {eta : ℝ → ℝ}
    (hc : 0 < c) (htref : 0 < tref) (hB : 0 ≤ B)
    (hcont : ContinuousOn eta (Set.Ici tref))
    (hbd : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ B)
    (hint : MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref))
    (htail_le : ∀ u : ℝ, tref ≤ u → qrTailIntegral eta u ≤ 0) :
    AntitoneOn (qrTransfer c tref eta) (Set.Ici 0) := by
  intro A1 hA1 A2 hA2 hle
  have hA1_0 : 0 ≤ A1 := Set.mem_Ici.mp hA1
  have hA2_0 : 0 ≤ A2 := Set.mem_Ici.mp hA2
  have hMg0 : 0 ≤ ∫ u in Set.Ioi tref, |qrGamma eta u| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hcif1 := qrCIF_props hc hB hcont hbd hint hA1_0
  have hcif2 := qrCIF_props hc hB hcont hbd hint hA2_0
  have hsp1 := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hB, hA1_0, hMg0])) (le_of_lt hc))
    hcif1.1 hcif1.2
  have hsp2 := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hB, hA2_0, hMg0])) (le_of_lt hc))
    hcif2.1 hcif2.2
  have hS_le : ∀ tau : ℝ, tref < tau →
      qrSurvivor c tref eta A1 tau ≤ qrSurvivor c tref eta A2 tau := by
    intro tau htau
    have hge : tref ≤ tau := le_of_lt htau
    simp only [qrSurvivor, survivorFromHazard, not_le.mpr htau, ↓reduceIte]
    apply Real.exp_le_exp.mpr
    have hI : ∫ u in tref..tau, qrCIF c eta A2 u ≤ ∫ u in tref..tau, qrCIF c eta A1 u := by
      refine intervalIntegral.integral_mono_on hge
        ((hcif2.1.mono (by rw [Set.uIcc_of_le hge]; exact fun _ h => h.1)).intervalIntegrable)
        ((hcif1.1.mono (by rw [Set.uIcc_of_le hge]; exact fun _ h => h.1)).intervalIntegrable)
        (fun u hu => ?_)
      unfold qrCIF
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [htail_le u hu.1])) (le_of_lt hc)
    linarith
  have hInt_le : ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A1 tau ≤
      ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A2 tau :=
    MeasureTheory.setIntegral_mono_on hsp1.2.2.1 hsp2.2.2.1 measurableSet_Ioi
      (fun tau htau => hS_le tau htau)
  have hden1_pos : 0 < tref + ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A1 tau := by
    have h1 : 0 ≤ ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A1 tau :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u hu =>
        le_of_lt (lt_of_lt_of_le (Real.exp_pos _) (hsp1.2.1 u (le_of_lt (Set.mem_Ioi.mp hu))).1))
    linarith
  exact (inv_le_inv₀ (by linarith) hden1_pos).mpr (by linarith)

private lemma qrTransfer_monotone_of_nonneg_tail
    {c tref B : ℝ} {eta : ℝ → ℝ}
    (hc : 0 < c) (htref : 0 < tref) (hB : 0 ≤ B)
    (hcont : ContinuousOn eta (Set.Ici tref))
    (hbd : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ B)
    (hint : MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref))
    (htail_ge : ∀ u : ℝ, tref ≤ u → 0 ≤ qrTailIntegral eta u) :
    MonotoneOn (qrTransfer c tref eta) (Set.Ici 0) := by
  intro A1 hA1 A2 hA2 hle
  have hA1_0 : 0 ≤ A1 := Set.mem_Ici.mp hA1
  have hA2_0 : 0 ≤ A2 := Set.mem_Ici.mp hA2
  have hMg0 : 0 ≤ ∫ u in Set.Ioi tref, |qrGamma eta u| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hcif1 := qrCIF_props hc hB hcont hbd hint hA1_0
  have hcif2 := qrCIF_props hc hB hcont hbd hint hA2_0
  have hsp1 := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hB, hA1_0, hMg0])) (le_of_lt hc))
    hcif1.1 hcif1.2
  have hsp2 := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hB, hA2_0, hMg0])) (le_of_lt hc))
    hcif2.1 hcif2.2
  have hS_le : ∀ tau : ℝ, tref < tau →
      qrSurvivor c tref eta A2 tau ≤ qrSurvivor c tref eta A1 tau := by
    intro tau htau
    have hge : tref ≤ tau := le_of_lt htau
    simp only [qrSurvivor, survivorFromHazard, not_le.mpr htau, ↓reduceIte]
    apply Real.exp_le_exp.mpr
    have hI : ∫ u in tref..tau, qrCIF c eta A1 u ≤ ∫ u in tref..tau, qrCIF c eta A2 u := by
      refine intervalIntegral.integral_mono_on hge
        ((hcif1.1.mono (by rw [Set.uIcc_of_le hge]; exact fun _ h => h.1)).intervalIntegrable)
        ((hcif2.1.mono (by rw [Set.uIcc_of_le hge]; exact fun _ h => h.1)).intervalIntegrable)
        (fun u hu => ?_)
      unfold qrCIF
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [htail_ge u hu.1])) (le_of_lt hc)
    linarith
  have hInt_le : ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A2 tau ≤
      ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A1 tau :=
    MeasureTheory.setIntegral_mono_on hsp2.2.2.1 hsp1.2.2.1 measurableSet_Ioi
      (fun tau htau => hS_le tau htau)
  have hden2_pos : 0 < tref + ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A2 tau := by
    have h2 : 0 ≤ ∫ tau in Set.Ioi tref, qrSurvivor c tref eta A2 tau :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u hu =>
        le_of_lt (lt_of_lt_of_le (Real.exp_pos _) (hsp2.2.1 u (le_of_lt (Set.mem_Ioi.mp hu))).1))
    linarith
  exact (inv_le_inv₀ (by linarith) hden2_pos).mpr (by linarith)

private lemma exists_root_Ioo_of_sign_change {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Set.Icc a b))
    (ha : 0 < g a) (hb : g b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ g x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨le_of_lt hb, le_of_lt ha⟩
  rcases intermediate_value_Icc' (le_of_lt hab) hcont hmem with ⟨x, hx, hgx⟩
  have hxa : a < x := lt_of_le_of_ne hx.1 (fun h => by subst h; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h => by subst h; linarith)
  exact ⟨x, hxa, hxb, hgx⟩

private lemma exists_root_Ioo_of_sign_change_up {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Set.Icc a b))
    (ha : g a < 0) (hb : 0 < g b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ g x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨le_of_lt ha, le_of_lt hb⟩
  rcases intermediate_value_Icc (le_of_lt hab) hcont hmem with ⟨x, hx, hgx⟩
  have hxa : a < x := lt_of_le_of_ne hx.1 (fun h => by subst h; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h => by subst h; linarith)
  exact ⟨x, hxa, hxb, hgx⟩

private lemma nonpos_kernel_stability_core
    {c tref B : ℝ} {eta : ℝ → ℝ}
    (hc : 0 < c) (htref : 0 < tref) (hB : 0 ≤ B)
    (hcont : ContinuousOn eta (Set.Ici tref))
    (hbd : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ 0)
    (hint : MeasureTheory.IntegrableOn (qrGamma eta) (Set.Ioi tref)) :
    AntitoneOn (qrTransfer c tref eta) (Set.Ici 0) ∧
    ContinuousOn (qrTransfer c tref eta) (Set.Ici 0) ∧
    (∀ A1 A2 : ℝ, 0 ≤ A1 → A1 < A2 →
      (qrTransfer c tref eta A2 - A2) - (qrTransfer c tref eta A1 - A1) ≤ -(A2 - A1)) ∧
    (∃! Ahat : ℝ, 0 ≤ Ahat ∧ qrTransfer c tref eta Ahat = Ahat) ∧
    (∀ Ahat : ℝ, 0 ≤ Ahat → qrTransfer c tref eta Ahat = Ahat →
      0 < Ahat ∧ Ahat ≤ c / (1 + c * tref) ∧ (c < 9 / tref → Ahat < lambdaThr tref)) := by
  have hbd2 : ∀ u : ℝ, tref ≤ u → -B ≤ eta u ∧ eta u ≤ B :=
    fun u hu => ⟨(hbd u hu).1, le_trans (hbd u hu).2 hB⟩
  have htail_le : ∀ u : ℝ, tref ≤ u → qrTailIntegral eta u ≤ 0 := by
    intro u hu
    unfold qrTailIntegral
    exact MeasureTheory.setIntegral_nonpos measurableSet_Ioi (fun s hs => by
      unfold qrGamma
      have hs' : tref ≤ s := le_trans hu (le_of_lt hs)
      linarith [Real.exp_le_one_iff.mpr (hbd s hs').2])
  have hcb := qrTransfer_continuousOn_and_bounds hc htref hB hcont hbd2 hint
  have hanti := qrTransfer_antitone_of_nonpos_tail hc htref hB hcont hbd2 hint htail_le
  have hslope : ∀ A1 A2 : ℝ, 0 ≤ A1 → A1 < A2 →
      (qrTransfer c tref eta A2 - A2) - (qrTransfer c tref eta A1 - A1) ≤ -(A2 - A1) := by
    intro A1 A2 hA1 hlt
    have hle : qrTransfer c tref eta A2 ≤ qrTransfer c tref eta A1 :=
      hanti hA1 (le_trans hA1 (le_of_lt hlt)) (le_of_lt hlt)
    linarith
  have hupper_f : ∀ A0 : ℝ, 0 ≤ A0 → qrTransfer c tref eta A0 ≤ c / (1 + c * tref) := by
    intro A0 hA0
    have hcif := qrCIF_props hc hB hcont hbd2 hint hA0
    set Mg := ∫ u in Set.Ioi tref, |qrGamma eta u|
    set m0 := c * Real.exp (-B - A0 * Mg)
    have hm0 : 0 < m0 := mul_pos hc (Real.exp_pos _)
    have hm0_le : m0 ≤ c := by
      have hMg : 0 ≤ Mg :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
      have : Real.exp (-B - A0 * Mg) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hcif_le_c : ∀ u : ℝ, tref ≤ u → m0 ≤ qrCIF c eta A0 u ∧ qrCIF c eta A0 u ≤ c := by
      intro u hu
      refine ⟨(hcif.2 u hu).1, ?_⟩
      unfold qrCIF
      have hexp : Real.exp (eta u + A0 * qrTailIntegral eta u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(hbd u hu).2, htail_le u hu])
      nlinarith
    exact (survivorFromHazard_props htref hm0 hm0_le hcif.1 hcif_le_c).2.2.2.2.2.2.1
  have hex : ∃ Ahat : ℝ, 0 < Ahat ∧ Ahat < lambdaMax tref ∧ qrTransfer c tref eta Ahat = Ahat := by
    have hg_cont : ContinuousOn (fun A => qrTransfer c tref eta A - A)
        (Set.Icc 0 (lambdaMax tref)) :=
      (hcb.1.mono (fun x hx => hx.1)).sub continuousOn_id
    have h0 : 0 < qrTransfer c tref eta 0 - 0 := by
      simpa using (hcb.2 0 (le_refl 0)).1
    have hlmax_pos : 0 < lambdaMax tref := inv_pos.mpr htref
    have h1 : qrTransfer c tref eta (lambdaMax tref) - lambdaMax tref < 0 := by
      linarith [(hcb.2 (lambdaMax tref) (le_of_lt hlmax_pos)).2]
    rcases exists_root_Ioo_of_sign_change hlmax_pos hg_cont h0 h1 with ⟨Ahat, hA1, hA2, hroot⟩
    exact ⟨Ahat, hA1, hA2, sub_eq_zero.mp hroot⟩
  rcases hex with ⟨Ahat, hApos, _, hAfix⟩
  have huniq : ∃! A : ℝ, 0 ≤ A ∧ qrTransfer c tref eta A = A := by
    refine ⟨Ahat, ⟨le_of_lt hApos, hAfix⟩, fun A' ⟨hA'0, hA'fix⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hslope A' Ahat hA'0 hlt; linarith
    · have := hslope Ahat A' (le_of_lt hApos) hgt; linarith
  have hthr_iff : c < 9 / tref → c / (1 + c * tref) < lambdaThr tref := by
    intro hclt
    unfold lambdaThr lambdaMax
    have h1 : 0 < 1 + c * tref := by nlinarith
    have hct : c * tref < 9 := (lt_div_iff₀ htref).mp hclt
    rw [div_lt_iff₀ h1]
    have heq : (9 / 10 : ℝ) * tref⁻¹ * (1 + c * tref) = (9 / 10 : ℝ) * tref⁻¹ + (9 / 10 : ℝ) * c := by
      field_simp [ne_of_gt htref]
    rw [heq]
    have : (1 / 10 : ℝ) * c < (9 / 10 : ℝ) * tref⁻¹ := by
      have hsub : (9 / 10 : ℝ) * tref⁻¹ - (1 / 10 : ℝ) * c = (9 - c * tref) / (10 * tref) := by
        field_simp [ne_of_gt htref]
      have hpos : 0 < (9 - c * tref) / (10 * tref) := div_pos (by linarith) (by linarith)
      linarith
    linarith
  refine ⟨hanti, hcb.1, hslope, huniq, fun A hA0 hAfix => ?_⟩
  have hpos : 0 < A := by rw [← hAfix]; exact (hcb.2 A hA0).1
  have hle : A ≤ c / (1 + c * tref) := by rw [← hAfix]; exact hupper_f A hA0
  exact ⟨hpos, hle, fun hclt => lt_of_le_of_lt hle (hthr_iff hclt)⟩

theorem solution_qr_transfer_and_refractory_bounds :
    StatementQRTransferFunctionAndRefractoryBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: S1 Fig nonlinearity global dominance
    intro x
    have hrect0 : 0 ≤ linRectifier x := le_max_right _ _
    have hrect_le : linRectifier x ≤ Real.exp x :=
      max_le (Real.add_one_le_exp x) (le_of_lt (Real.exp_pos x))
    have hrect_eq : linRectifier x = Real.exp x ↔ x = 0 := by
      constructor
      · intro heq
        by_contra hx0
        have hlt : x + 1 < Real.exp x := Real.add_one_lt_exp hx0
        have hmax : max (x + 1) 0 < Real.exp x := max_lt hlt (Real.exp_pos x)
        exact ne_of_lt hmax heq
      · intro hx0; subst hx0; unfold linRectifier; norm_num
    have h1pe : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have hsoft_gt_x : x < softplus x := by
      unfold softplus
      calc
        x = Real.log (Real.exp x) := (Real.log_exp x).symm
        _ < Real.log (1 + Real.exp x) :=
          Real.log_lt_log (Real.exp_pos x) (by linarith)
    have hsoft_gt_0 : 0 < softplus x := by
      unfold softplus
      calc
        (0 : ℝ) = Real.log 1 := Real.log_one.symm
        _ < Real.log (1 + Real.exp x) :=
          Real.log_lt_log zero_lt_one (by linarith [Real.exp_pos x])
    have hsoft_lt_exp : softplus x < Real.exp x := by
      unfold softplus
      rw [Real.log_lt_iff_lt_exp h1pe]
      have hne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
      linarith [Real.add_one_lt_exp hne]
    exact ⟨hrect0, hrect_le, hrect_eq, max_lt hsoft_gt_x hsoft_gt_0, hsoft_lt_exp⟩
  · -- Part 2: Values at 0
    refine ⟨by unfold linRectifier; norm_num, by unfold softplus; norm_num, ?_⟩
    unfold softplus
    rw [Real.exp_zero]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  · -- Part 3: General renewal ODE, normalization, Eq. (16) IBP, and refractory bounds
    intro tref m M lam htref hm hmM hcont hbd
    have h := survivorFromHazard_props htref hm hmM hcont hbd
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · -- Part 4: Vanishing-filter closed form
    intro c tref A0 hc htref
    have hzero : qrTailIntegral (fun _ => 0) = fun _ => 0 := by
      funext s; simp [qrTailIntegral, qrGamma]
    have hcif : qrCIF c (fun _ => 0) A0 = fun _ => c := by
      funext u; simp [qrCIF, hzero]
    have hsp := survivorFromHazard_props (lam := qrCIF c (fun _ => 0) A0) htref hc (le_refl c)
      (by rw [hcif]; exact continuousOn_const)
      (by intro u _; rw [hcif]; exact ⟨le_refl c, le_refl c⟩)
    have hlo := hsp.2.2.2.2.2.1
    have hhi := hsp.2.2.2.2.2.2.1
    unfold qrTransfer qrSurvivor
    exact le_antisymm hhi hlo
  · -- Part 5: Exact stability threshold c < 9 / tau_ref
    intro c tref hc htref
    unfold lambdaThr lambdaMax
    have h1 : 0 < 1 + c * tref := by nlinarith
    rw [div_lt_iff₀ h1, lt_div_iff₀ htref]
    have heq : (9 / 10 : ℝ) * tref⁻¹ * (1 + c * tref) = (9 / 10 : ℝ) * tref⁻¹ + (9 / 10 : ℝ) * c := by
      field_simp [ne_of_gt htref]
    rw [heq]
    constructor
    · intro hlt
      have : (1 / 10 : ℝ) * c < (9 / 10 : ℝ) * tref⁻¹ := by linarith
      have hmul := mul_lt_mul_of_pos_right this (mul_pos (by norm_num : (0 : ℝ) < 10) htref)
      have hL : (1 / 10 : ℝ) * c * (10 * tref) = c * tref := by ring
      have hR : (9 / 10 : ℝ) * tref⁻¹ * (10 * tref) = 9 := by field_simp [ne_of_gt htref]
      linarith
    · intro hlt
      have hsub : (9 / 10 : ℝ) * tref⁻¹ - (1 / 10 : ℝ) * c = (9 - c * tref) / (10 * tref) := by
        field_simp [ne_of_gt htref]
      have hpos : 0 < (9 - c * tref) / (10 * tref) := div_pos (by linarith) (by linarith)
      linarith
  · -- Part 6: Concrete boundary witness c = 4500, tau_ref = 1/500
    have h0 : qrTransfer 4500 (1 / 500) (fun _ => 0) 450 = 4500 / (1 + 4500 * (1 / 500)) := by
      have hzero : qrTailIntegral (fun _ => 0) = fun _ => 0 := by
        funext s; simp [qrTailIntegral, qrGamma]
      have hcif : qrCIF 4500 (fun _ => 0) 450 = fun _ => 4500 := by
        funext u; simp [qrCIF, hzero]
      have hsp := survivorFromHazard_props (lam := qrCIF 4500 (fun _ => 0) 450)
        (by norm_num : (0 : ℝ) < 1 / 500) (by norm_num : (0 : ℝ) < 4500) (le_refl _)
        (by rw [hcif]; exact continuousOn_const)
        (by intro u _; rw [hcif]; exact ⟨le_refl _, le_refl _⟩)
      exact le_antisymm hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.1
    constructor
    · rw [h0]; norm_num
    · unfold lambdaThr lambdaMax; norm_num
  · -- Part 7: General non-positive kernel stability theorem
    intro c tref B eta hc htref hB hcont hbd hint
    exact nonpos_kernel_stability_core hc htref hB hcont hbd hint

/-! ## Section 2: Single-exponential QR dynamics & Fig. 5B three-phase proof (Theorem 2) -/

private lemma singleExp_tail_props (J tau s : ℝ) (htau : 0 < tau) :
    MeasureTheory.IntegrableOn (qrGamma (singleExpKernel J tau)) (Set.Ioi s) ∧
    (J < 0 → qrTailIntegral (singleExpKernel J tau) s < 0) ∧
    (J = 0 → qrTailIntegral (singleExpKernel J tau) s = 0) ∧
    (0 < J → 0 < qrTailIntegral (singleExpKernel J tau) s) ∧
    (0 ≤ J →
      J * tau * Real.exp (-s / tau) ≤ qrTailIntegral (singleExpKernel J tau) s ∧
      qrTailIntegral (singleExpKernel J tau) s ≤
        J * tau * Real.exp (-s / tau) * Real.exp (J * Real.exp (-s / tau))) := by
  have hexp_abs_le : ∀ x : ℝ, |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
      have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
      have heq : (1 - Real.exp (-x)) * Real.exp x = Real.exp x - 1 := by
        rw [sub_mul, one_mul, ← Real.exp_add]; simp
      linarith
    · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
      rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
      have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
      have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp hnx
      nlinarith
  have hint : MeasureTheory.IntegrableOn (qrGamma (singleExpKernel J tau)) (Set.Ioi s) := by
    set C := |J| * Real.exp (|J| * Real.exp (-s / tau))
    refine ((integrableOn_exp_neg_div_Ioi (t0 := s) htau).const_mul C).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.neg.div_const tau)))).sub continuous_const).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_le : Real.exp (-u / tau) ≤ Real.exp (-s / tau) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [Set.mem_Ioi.mp hu]) (le_of_lt htau))
      have harg : |singleExpKernel J tau u| = |J| * Real.exp (-u / tau) := by
        unfold singleExpKernel; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have harg_le : |singleExpKernel J tau u| ≤ |J| * Real.exp (-s / tau) := by
        rw [harg]; exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg J)
      rw [Real.norm_eq_abs]
      calc
        |qrGamma (singleExpKernel J tau) u|
            ≤ |singleExpKernel J tau u| * Real.exp |singleExpKernel J tau u| := hexp_abs_le _
        _ = |J| * Real.exp (-u / tau) * Real.exp |singleExpKernel J tau u| := by rw [harg]
        _ ≤ |J| * Real.exp (-u / tau) * Real.exp (|J| * Real.exp (-s / tau)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le)
            (mul_nonneg (abs_nonneg J) (le_of_lt (Real.exp_pos _)))
        _ = C * Real.exp (-u / tau) := by ring
  have hneg : J < 0 → qrTailIntegral (singleExpKernel J tau) s < 0 := by
    intro hJ
    have hle_pt : ∀ u : ℝ, s < u →
        qrGamma (singleExpKernel J tau) u ≤ (Real.exp (J * Real.exp (-s / tau)) - 1) *
          (Real.exp (-u / tau) / Real.exp (-s / tau)) := by
      intro u hu
      have h1 : Real.exp (-u / tau) ≤ Real.exp (-s / tau) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (le_of_lt htau))
      set t := Real.exp (-u / tau) / Real.exp (-s / tau)
      have ht0 : 0 < t := div_pos (Real.exp_pos _) (Real.exp_pos _)
      have ht1 : t ≤ 1 := (div_le_one (Real.exp_pos _)).mpr h1
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
        (Set.mem_univ (J * Real.exp (-s / tau))) (sub_nonneg.mpr ht1) (le_of_lt ht0) (by ring)
      have harg : (1 - t) • (0 : ℝ) + t • (J * Real.exp (-s / tau)) = singleExpKernel J tau u := by
        simp only [smul_eq_mul, mul_zero, zero_add, t, singleExpKernel]
        field_simp [ne_of_gt (Real.exp_pos (-s / tau))]
      rw [harg] at hconv
      simp only [Real.exp_zero, smul_eq_mul, mul_one] at hconv
      unfold qrGamma; linarith
    have hdom_int : MeasureTheory.IntegrableOn
        (fun u => ((Real.exp (J * Real.exp (-s / tau)) - 1) / Real.exp (-s / tau)) *
          Real.exp (-u / tau)) (Set.Ioi s) :=
      (integrableOn_exp_neg_div_Ioi (t0 := s) htau).const_mul _
    have hmono : qrTailIntegral (singleExpKernel J tau) s ≤
        ∫ u in Set.Ioi s, ((Real.exp (J * Real.exp (-s / tau)) - 1) / Real.exp (-s / tau)) *
          Real.exp (-u / tau) := by
      unfold qrTailIntegral
      refine MeasureTheory.setIntegral_mono_on hint hdom_int measurableSet_Ioi (fun u hu => ?_)
      have h := hle_pt u hu; linarith [show ((Real.exp (J * Real.exp (-s / tau)) - 1) /
        Real.exp (-s / tau)) * Real.exp (-u / tau) =
        (Real.exp (J * Real.exp (-s / tau)) - 1) * (Real.exp (-u / tau) / Real.exp (-s / tau)) by ring]
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi (t0 := s) htau] at hmono
    have hval : ((Real.exp (J * Real.exp (-s / tau)) - 1) / Real.exp (-s / tau)) *
        (tau * Real.exp (-s / tau)) = tau * (Real.exp (J * Real.exp (-s / tau)) - 1) := by
      field_simp [ne_of_gt (Real.exp_pos (-s / tau))]
    rw [hval] at hmono
    have hlt0 : Real.exp (J * Real.exp (-s / tau)) - 1 < 0 := by
      have : J * Real.exp (-s / tau) < 0 := mul_neg_of_neg_of_pos hJ (Real.exp_pos _)
      linarith [Real.exp_lt_one_iff.mpr this]
    exact lt_of_le_of_lt hmono (mul_neg_of_pos_of_neg htau hlt0)
  have hzero : J = 0 → qrTailIntegral (singleExpKernel J tau) s = 0 := by
    intro hJ; subst hJ; simp [qrTailIntegral, qrGamma, singleExpKernel]
  have hsand : 0 ≤ J →
      J * tau * Real.exp (-s / tau) ≤ qrTailIntegral (singleExpKernel J tau) s ∧
      qrTailIntegral (singleExpKernel J tau) s ≤
        J * tau * Real.exp (-s / tau) * Real.exp (J * Real.exp (-s / tau)) := by
    intro hJ
    constructor
    · have hlo_int : MeasureTheory.IntegrableOn
          (fun u => J * Real.exp (-u / tau)) (Set.Ioi s) :=
        (integrableOn_exp_neg_div_Ioi (t0 := s) htau).const_mul J
      have hle := MeasureTheory.setIntegral_mono_on hlo_int hint measurableSet_Ioi (fun u _ => by
        unfold qrGamma singleExpKernel
        linarith [Real.add_one_le_exp (J * Real.exp (-u / tau))])
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi (t0 := s) htau] at hle
      unfold qrTailIntegral; linarith
    · set K := J * Real.exp (J * Real.exp (-s / tau))
      have hhi_int : MeasureTheory.IntegrableOn
          (fun u => K * Real.exp (-u / tau)) (Set.Ioi s) :=
        (integrableOn_exp_neg_div_Ioi (t0 := s) htau).const_mul K
      have hle := MeasureTheory.setIntegral_mono_on hint hhi_int measurableSet_Ioi (fun u hu => by
        have hpos : 0 ≤ singleExpKernel J tau u :=
          mul_nonneg hJ (le_of_lt (Real.exp_pos _))
        have habs := hexp_abs_le (singleExpKernel J tau u)
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hpos)), abs_of_nonneg hpos] at habs
        have hu_le : Real.exp (-u / tau) ≤ Real.exp (-s / tau) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [Set.mem_Ioi.mp hu]) (le_of_lt htau))
        have h1 : singleExpKernel J tau u ≤ J * Real.exp (-s / tau) :=
          mul_le_mul_of_nonneg_left hu_le hJ
        calc
          qrGamma (singleExpKernel J tau) u
              ≤ singleExpKernel J tau u * Real.exp (singleExpKernel J tau u) := habs
          _ ≤ (J * Real.exp (-u / tau)) * Real.exp (J * Real.exp (-s / tau)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hpos
          _ = K * Real.exp (-u / tau) := by ring)
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi (t0 := s) htau] at hle
      unfold qrTailIntegral; linarith
  have hpos : 0 < J → 0 < qrTailIntegral (singleExpKernel J tau) s := fun hJ =>
    lt_of_lt_of_le (mul_pos (mul_pos hJ htau) (Real.exp_pos _)) (hsand (le_of_lt hJ)).1
  exact ⟨hint, hneg, hzero, hpos, hsand⟩

private lemma singleExp_tail_poly5_lb {J tau s : ℝ} (hJ : 0 ≤ J) (htau : 0 < tau) :
    let x := J * Real.exp (-s / tau)
    tau * (x + x ^ 2 / 4 + x ^ 3 / 18 + x ^ 4 / 96 + x ^ 5 / 600) ≤
      qrTailIntegral (singleExpKernel J tau) s := by
  intro x
  have hterm : ∀ (n : ℕ), 0 < n →
      ∫ u in Set.Ioi s, (J * Real.exp (-u / tau)) ^ n / (Nat.factorial n : ℝ) =
        tau * (x ^ n / ((n : ℝ) * (Nat.factorial n : ℝ))) := by
    intro n hn
    have htau_n : 0 < tau / (n : ℝ) := div_pos htau (Nat.cast_pos.mpr hn)
    have heq : (fun u : ℝ => (J * Real.exp (-u / tau)) ^ n / (Nat.factorial n : ℝ)) =
        fun u => (J ^ n / (Nat.factorial n : ℝ)) * Real.exp (-u / (tau / (n : ℝ))) := by
      funext u
      rw [mul_pow, ← Real.exp_nat_mul]
      have h1 : (n : ℝ) * (-u / tau) = -u / (tau / (n : ℝ)) := by
        field_simp [ne_of_gt htau, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
      rw [h1]; ring
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi (t0 := s) htau_n]
    have hxpow : x ^ n = J ^ n * Real.exp (-s / (tau / (n : ℝ))) := by
      simp only [x, mul_pow, ← Real.exp_nat_mul]
      congr 2
      field_simp [ne_of_gt htau, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    rw [hxpow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hint_n : ∀ (n : ℕ), 0 < n →
      MeasureTheory.IntegrableOn
        (fun u : ℝ => (J * Real.exp (-u / tau)) ^ n / (Nat.factorial n : ℝ)) (Set.Ioi s) := by
    intro n hn
    have htau_n : 0 < tau / (n : ℝ) := div_pos htau (Nat.cast_pos.mpr hn)
    have h : MeasureTheory.IntegrableOn
        (fun u : ℝ => (J ^ n / (Nat.factorial n : ℝ)) * Real.exp (-u / (tau / (n : ℝ))))
        (Set.Ioi s) :=
      (integrableOn_exp_neg_div_Ioi (t0 := s) htau_n).const_mul
        (J ^ n / (Nat.factorial n : ℝ))
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only
    rw [mul_pow, ← Real.exp_nat_mul]
    have h1 : (n : ℝ) * (-u / tau) = -u / (tau / (n : ℝ)) := by
      field_simp [ne_of_gt htau, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    rw [h1]; ring
  let g1 : ℝ → ℝ := fun u => (J * Real.exp (-u / tau)) ^ 1 / (Nat.factorial 1 : ℝ)
  let g2 : ℝ → ℝ := fun u => (J * Real.exp (-u / tau)) ^ 2 / (Nat.factorial 2 : ℝ)
  let g3 : ℝ → ℝ := fun u => (J * Real.exp (-u / tau)) ^ 3 / (Nat.factorial 3 : ℝ)
  let g4 : ℝ → ℝ := fun u => (J * Real.exp (-u / tau)) ^ 4 / (Nat.factorial 4 : ℝ)
  let g5 : ℝ → ℝ := fun u => (J * Real.exp (-u / tau)) ^ 5 / (Nat.factorial 5 : ℝ)
  have i1 : MeasureTheory.IntegrableOn g1 (Set.Ioi s) := hint_n 1 (by norm_num)
  have i2 : MeasureTheory.IntegrableOn g2 (Set.Ioi s) := hint_n 2 (by norm_num)
  have i3 : MeasureTheory.IntegrableOn g3 (Set.Ioi s) := hint_n 3 (by norm_num)
  have i4 : MeasureTheory.IntegrableOn g4 (Set.Ioi s) := hint_n 4 (by norm_num)
  have i5 : MeasureTheory.IntegrableOn g5 (Set.Ioi s) := hint_n 5 (by norm_num)
  have i12 : MeasureTheory.IntegrableOn (fun u => g1 u + g2 u) (Set.Ioi s) := i1.add i2
  have i123 : MeasureTheory.IntegrableOn (fun u => g1 u + g2 u + g3 u) (Set.Ioi s) := i12.add i3
  have i1234 : MeasureTheory.IntegrableOn (fun u => g1 u + g2 u + g3 u + g4 u) (Set.Ioi s) :=
    i123.add i4
  have hf_int : MeasureTheory.IntegrableOn
      (fun u => g1 u + g2 u + g3 u + g4 u + g5 u) (Set.Ioi s) := i1234.add i5
  have hpt : ∀ u : ℝ, u ∈ Set.Ioi s →
      g1 u + g2 u + g3 u + g4 u + g5 u ≤ qrGamma (singleExpKernel J tau) u := by
    intro u _
    have harg : 0 ≤ J * Real.exp (-u / tau) := mul_nonneg hJ (le_of_lt (Real.exp_pos _))
    have hsum := Real.sum_le_exp_of_nonneg harg 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    simp only [g1, g2, g3, g4, g5, qrGamma, singleExpKernel, Nat.factorial, pow_one]
    linarith
  have hmono := MeasureTheory.setIntegral_mono_on hf_int
    (singleExp_tail_props J tau s htau).1 measurableSet_Ioi hpt
  have hcalc : ∫ u in Set.Ioi s, (g1 u + g2 u + g3 u + g4 u + g5 u) =
      tau * (x + x ^ 2 / 4 + x ^ 3 / 18 + x ^ 4 / 96 + x ^ 5 / 600) := by
    rw [MeasureTheory.integral_add i1234 i5, MeasureTheory.integral_add i123 i4,
      MeasureTheory.integral_add i12 i3, MeasureTheory.integral_add i1 i2]
    change (∫ u in Set.Ioi s, (J * Real.exp (-u / tau)) ^ 1 / (Nat.factorial 1 : ℝ)) +
      (∫ u in Set.Ioi s, (J * Real.exp (-u / tau)) ^ 2 / (Nat.factorial 2 : ℝ)) +
      (∫ u in Set.Ioi s, (J * Real.exp (-u / tau)) ^ 3 / (Nat.factorial 3 : ℝ)) +
      (∫ u in Set.Ioi s, (J * Real.exp (-u / tau)) ^ 4 / (Nat.factorial 4 : ℝ)) +
      (∫ u in Set.Ioi s, (J * Real.exp (-u / tau)) ^ 5 / (Nat.factorial 5 : ℝ)) = _
    rw [hterm 1 (by norm_num), hterm 2 (by norm_num), hterm 3 (by norm_num),
      hterm 4 (by norm_num), hterm 5 (by norm_num)]
    norm_num [Nat.factorial]
    ring
  unfold qrTailIntegral
  linarith

private lemma singleExp_survivor_one_split_ub
    {c J tau tref s1 L1 : ℝ}
    (hc : 0 < c) (hJ : 0 ≤ J) (htau : 0 < tau) (htref : 0 < tref)
    (hs1 : tref ≤ s1) (hL1 : 0 < L1) {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hlam_lo : ∀ u : ℝ, tref ≤ u → u ≤ s1 → L1 ≤ qrCIF c (singleExpKernel J tau) A0 u) :
    ∫ u in Set.Ioi tref, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
      L1⁻¹ + Real.exp (-L1 * (s1 - tref)) / c := by
  have htail_p := singleExp_tail_props J tau tref htau
  have hcont : ContinuousOn (singleExpKernel J tau) (Set.Ici tref) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.neg.div_const tau))).continuousOn
  have hbd : ∀ u : ℝ, tref ≤ u → -|J| ≤ singleExpKernel J tau u ∧ singleExpKernel J tau u ≤ |J| := by
    intro u hu
    have h0 : 0 ≤ Real.exp (-u / tau) := le_of_lt (Real.exp_pos _)
    have h1 : Real.exp (-u / tau) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htau))
    unfold singleExpKernel
    rw [abs_of_nonneg hJ]; constructor <;> nlinarith
  have hMg0 : 0 ≤ ∫ u in Set.Ioi tref, |qrGamma (singleExpKernel J tau) u| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hcif := qrCIF_props hc (abs_nonneg J) hcont hbd htail_p.1 hA0
  have hsp := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg J, hA0, hMg0]))
      (le_of_lt hc))
    hcif.1 hcif.2
  have hcif_ge_c : ∀ u : ℝ, tref ≤ u → c ≤ qrCIF c (singleExpKernel J tau) A0 u := by
    intro u hu
    unfold qrCIF
    have h1 : 0 ≤ singleExpKernel J tau u := mul_nonneg hJ (le_of_lt (Real.exp_pos _))
    have h2 : 0 ≤ qrTailIntegral (singleExpKernel J tau) u :=
      le_trans (mul_nonneg (mul_nonneg hJ (le_of_lt htau)) (le_of_lt (Real.exp_pos _)))
        ((singleExp_tail_props J tau u htau).2.2.2.2 hJ).1
    have hexp : 1 ≤ Real.exp (singleExpKernel J tau u + A0 * qrTailIntegral (singleExpKernel J tau) u) :=
      Real.one_le_exp (by nlinarith)
    nlinarith
  have hInt : ∀ t : ℝ, tref ≤ t →
      IntervalIntegrable (qrCIF c (singleExpKernel J tau) A0) MeasureTheory.volume tref t :=
    fun t ht => (hcif.1.mono (by rw [Set.uIcc_of_le ht]; exact fun _ h => h.1)).intervalIntegrable
  have hS_int : MeasureTheory.IntegrableOn
      (qrSurvivor c tref (singleExpKernel J tau) A0) (Set.Ioi tref) := hsp.2.2.1
  rw [integral_Ioi_split hs1 hS_int]
  have hpart1 : ∫ u in tref..s1, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤ L1⁻¹ := by
    have hle : ∫ u in tref..s1, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
        ∫ u in tref..s1, Real.exp (-L1 * (u - tref)) := by
      refine intervalIntegral.integral_mono_on hs1
        (by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs1]
          exact hS_int.mono_set Set.Ioc_subset_Ioi_self)
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable tref s1)
        (fun u hu => ?_)
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · simp [qrSurvivor, survivorFromHazard]
      · simp only [qrSurvivor, survivorFromHazard, not_le.mpr hlt, ↓reduceIte]
        apply Real.exp_le_exp.mpr
        have hI : ∫ v in tref..u, L1 ≤ ∫ v in tref..u, qrCIF c (singleExpKernel J tau) A0 v :=
          intervalIntegral.integral_mono_on hu.1 intervalIntegrable_const (hInt u hu.1)
            (fun v hv => hlam_lo v hv.1 (le_trans hv.2 hu.2))
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hI
        linarith
    have heval : ∫ u in tref..s1, Real.exp (-L1 * (u - tref)) =
        (1 - Real.exp (-L1 * (s1 - tref))) / L1 := by
      have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -L1⁻¹ * Real.exp (-L1 * (u - tref)))
          (Real.exp (-L1 * (x - tref))) x := fun x =>
        (((Real.hasDerivAt_exp (-L1 * (x - tref))).comp x
          (((hasDerivAt_id' x).sub_const tref).const_mul (-L1))).const_mul (-L1⁻¹)).congr_deriv (by
            field_simp [ne_of_gt hL1])
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable tref s1)
      rw [h]; simp only [sub_self, mul_zero, Real.exp_zero]; field_simp [ne_of_gt hL1]; ring
    rw [heval] at hle
    have : (1 - Real.exp (-L1 * (s1 - tref))) / L1 ≤ L1⁻¹ := by
      rw [show L1⁻¹ = 1 / L1 from (one_div L1).symm]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-L1 * (s1 - tref))]) (le_of_lt hL1)
    linarith
  have hpart2 : ∫ u in Set.Ioi s1, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
      Real.exp (-L1 * (s1 - tref)) / c := by
    have hdom_int : MeasureTheory.IntegrableOn
        (fun u => Real.exp (-L1 * (s1 - tref)) * Real.exp (-c * (u - s1))) (Set.Ioi s1) :=
      (integrableOn_exp_neg_mul_sub_Ioi (t0 := s1) hc).const_mul _
    have hle := MeasureTheory.setIntegral_mono_on
      (hS_int.mono_set (Set.Ioi_subset_Ioi hs1)) hdom_int measurableSet_Ioi (fun u hu => by
        have hgt : tref < u := lt_of_le_of_lt hs1 hu
        simp only [qrSurvivor, survivorFromHazard, not_le.mpr hgt, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hInt_s1u : IntervalIntegrable (qrCIF c (singleExpKernel J tau) A0)
            MeasureTheory.volume s1 u :=
          (hcif.1.mono (by rw [Set.uIcc_of_le (le_of_lt hu)]; exact fun _ h => le_trans hs1 h.1)).intervalIntegrable
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt s1 hs1) hInt_s1u
        have h1 : L1 * (s1 - tref) ≤ ∫ v in tref..s1, qrCIF c (singleExpKernel J tau) A0 v := by
          have := intervalIntegral.integral_mono_on hs1 intervalIntegrable_const (hInt s1 hs1)
            (fun v hv => hlam_lo v hv.1 hv.2)
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
        have h2 : c * (u - s1) ≤ ∫ v in s1..u, qrCIF c (singleExpKernel J tau) A0 v := by
          have := intervalIntegral.integral_mono_on (le_of_lt hu) intervalIntegrable_const hInt_s1u
            (fun v hv => hcif_ge_c v (le_trans hs1 hv.1))
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
        linarith)
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_sub_Ioi (t0 := s1) hc] at hle
    simpa [div_eq_mul_inv] using hle
  linarith

private lemma singleExp_survivor_one_split_lb
    {c J tau tref s1 U1 U2 : ℝ}
    (hc : 0 < c) (hJ : 0 ≤ J) (htau : 0 < tau) (htref : 0 < tref)
    (hs1 : tref ≤ s1) (hU1 : 0 < U1) (hU2 : 0 < U2) {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hlam1 : ∀ u : ℝ, tref ≤ u → u ≤ s1 → qrCIF c (singleExpKernel J tau) A0 u ≤ U1)
    (hlam2 : ∀ u : ℝ, s1 ≤ u → qrCIF c (singleExpKernel J tau) A0 u ≤ U2) :
    (1 - Real.exp (-U1 * (s1 - tref))) / U1 + Real.exp (-U1 * (s1 - tref)) / U2 ≤
      ∫ u in Set.Ioi tref, qrSurvivor c tref (singleExpKernel J tau) A0 u := by
  have htail_p := singleExp_tail_props J tau tref htau
  have hcont : ContinuousOn (singleExpKernel J tau) (Set.Ici tref) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.neg.div_const tau))).continuousOn
  have hbd : ∀ u : ℝ, tref ≤ u → -|J| ≤ singleExpKernel J tau u ∧ singleExpKernel J tau u ≤ |J| := by
    intro u hu
    have h0 : 0 ≤ Real.exp (-u / tau) := le_of_lt (Real.exp_pos _)
    have h1 : Real.exp (-u / tau) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htau))
    unfold singleExpKernel; rw [abs_of_nonneg hJ]; constructor <;> nlinarith
  have hMg0 : 0 ≤ ∫ u in Set.Ioi tref, |qrGamma (singleExpKernel J tau) u| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hcif := qrCIF_props hc (abs_nonneg J) hcont hbd htail_p.1 hA0
  have hsp := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg J, hA0, hMg0]))
      (le_of_lt hc))
    hcif.1 hcif.2
  have hInt : ∀ t : ℝ, tref ≤ t →
      IntervalIntegrable (qrCIF c (singleExpKernel J tau) A0) MeasureTheory.volume tref t :=
    fun t ht => (hcif.1.mono (by rw [Set.uIcc_of_le ht]; exact fun _ h => h.1)).intervalIntegrable
  have hS_int : MeasureTheory.IntegrableOn
      (qrSurvivor c tref (singleExpKernel J tau) A0) (Set.Ioi tref) := hsp.2.2.1
  rw [integral_Ioi_split hs1 hS_int]
  have hpart1 : (1 - Real.exp (-U1 * (s1 - tref))) / U1 ≤
      ∫ u in tref..s1, qrSurvivor c tref (singleExpKernel J tau) A0 u := by
    have heval : ∫ u in tref..s1, Real.exp (-U1 * (u - tref)) =
        (1 - Real.exp (-U1 * (s1 - tref))) / U1 := by
      have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -U1⁻¹ * Real.exp (-U1 * (u - tref)))
          (Real.exp (-U1 * (x - tref))) x := fun x =>
        (((Real.hasDerivAt_exp (-U1 * (x - tref))).comp x
          (((hasDerivAt_id' x).sub_const tref).const_mul (-U1))).const_mul (-U1⁻¹)).congr_deriv (by
            field_simp [ne_of_gt hU1])
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable tref s1)
      rw [h]; simp only [sub_self, mul_zero, Real.exp_zero]; field_simp [ne_of_gt hU1]; ring
    rw [← heval]
    refine intervalIntegral.integral_mono_on hs1
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable tref s1)
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs1]
        exact hS_int.mono_set Set.Ioc_subset_Ioi_self)
      (fun u hu => ?_)
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp [qrSurvivor, survivorFromHazard]
    · simp only [qrSurvivor, survivorFromHazard, not_le.mpr hlt, ↓reduceIte]
      apply Real.exp_le_exp.mpr
      have hI : ∫ v in tref..u, qrCIF c (singleExpKernel J tau) A0 v ≤ ∫ v in tref..u, U1 :=
        intervalIntegral.integral_mono_on hu.1 (hInt u hu.1) intervalIntegrable_const
          (fun v hv => hlam1 v hv.1 (le_trans hv.2 hu.2))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hI
      linarith
  have hpart2 : Real.exp (-U1 * (s1 - tref)) / U2 ≤
      ∫ u in Set.Ioi s1, qrSurvivor c tref (singleExpKernel J tau) A0 u := by
    have hdom_int : MeasureTheory.IntegrableOn
        (fun u => Real.exp (-U1 * (s1 - tref)) * Real.exp (-U2 * (u - s1))) (Set.Ioi s1) :=
      (integrableOn_exp_neg_mul_sub_Ioi (t0 := s1) hU2).const_mul _
    have hle := MeasureTheory.setIntegral_mono_on hdom_int
      (hS_int.mono_set (Set.Ioi_subset_Ioi hs1)) measurableSet_Ioi (fun u hu => by
        have hgt : tref < u := lt_of_le_of_lt hs1 hu
        simp only [qrSurvivor, survivorFromHazard, not_le.mpr hgt, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hInt_s1u : IntervalIntegrable (qrCIF c (singleExpKernel J tau) A0)
            MeasureTheory.volume s1 u :=
          (hcif.1.mono (by rw [Set.uIcc_of_le (le_of_lt hu)]; exact fun _ h => le_trans hs1 h.1)).intervalIntegrable
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt s1 hs1) hInt_s1u
        have h1 : ∫ v in tref..s1, qrCIF c (singleExpKernel J tau) A0 v ≤ U1 * (s1 - tref) := by
          have := intervalIntegral.integral_mono_on hs1 (hInt s1 hs1) intervalIntegrable_const
            (fun v hv => hlam1 v hv.1 hv.2)
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
        have h2 : ∫ v in s1..u, qrCIF c (singleExpKernel J tau) A0 v ≤ U2 * (u - s1) := by
          have := intervalIntegral.integral_mono_on (le_of_lt hu) hInt_s1u
            intervalIntegrable_const (fun v hv => hlam2 v hv.1)
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
        linarith)
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_sub_Ioi (t0 := s1) hU2] at hle
    simpa [div_eq_mul_inv] using hle
  linarith

private lemma singleExp_cif_antitone {c J tau A0 : ℝ}
    (hc : 0 < c) (hJ : 0 ≤ J) (htau : 0 < tau) (hA0 : 0 ≤ A0)
    {u v : ℝ} (huv : u ≤ v) :
    qrCIF c (singleExpKernel J tau) A0 v ≤ qrCIF c (singleExpKernel J tau) A0 u := by
  unfold qrCIF
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hc)
  have h1 : singleExpKernel J tau v ≤ singleExpKernel J tau u :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (le_of_lt htau))) hJ
  have h2 : qrTailIntegral (singleExpKernel J tau) v ≤ qrTailIntegral (singleExpKernel J tau) u := by
    unfold qrTailIntegral
    exact MeasureTheory.setIntegral_mono_set
      (singleExp_tail_props J tau u htau).1
      (Filter.Eventually.of_forall (fun w => by
        change 0 ≤ qrGamma (singleExpKernel J tau) w
        unfold qrGamma singleExpKernel
        linarith [Real.one_le_exp (mul_nonneg hJ (le_of_lt (Real.exp_pos (-w / tau))))]))
      (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi huv))
  nlinarith [h1, h2, hA0]

private lemma singleExp_survivor_five_split_ub
    {c J tau tref s1 s2 s3 s4 s5 L1 L2 L3 L4 L5 : ℝ}
    (hc : 0 < c) (hJ : 0 ≤ J) (htau : 0 < tau) (htref : 0 < tref)
    (hs1 : tref ≤ s1) (hs2 : s1 ≤ s2) (hs3 : s2 ≤ s3) (hs4 : s3 ≤ s4) (hs5 : s4 ≤ s5)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hL3 : 0 < L3) (hL4 : 0 < L4) (hL5 : 0 < L5)
    {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hl1 : L1 ≤ qrCIF c (singleExpKernel J tau) A0 s1)
    (hl2 : L2 ≤ qrCIF c (singleExpKernel J tau) A0 s2)
    (hl3 : L3 ≤ qrCIF c (singleExpKernel J tau) A0 s3)
    (hl4 : L4 ≤ qrCIF c (singleExpKernel J tau) A0 s4)
    (hl5 : L5 ≤ qrCIF c (singleExpKernel J tau) A0 s5) :
    let H1 := L1 * (s1 - tref)
    let H2 := H1 + L2 * (s2 - s1)
    let H3 := H2 + L3 * (s3 - s2)
    let H4 := H3 + L4 * (s4 - s3)
    let H5 := H4 + L5 * (s5 - s4)
    ∫ u in Set.Ioi tref, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
      (1 - Real.exp (-L1 * (s1 - tref))) / L1 +
      Real.exp (-H1) * (1 - Real.exp (-L2 * (s2 - s1))) / L2 +
      Real.exp (-H2) * (1 - Real.exp (-L3 * (s3 - s2))) / L3 +
      Real.exp (-H3) * (1 - Real.exp (-L4 * (s4 - s3))) / L4 +
      Real.exp (-H4) * (1 - Real.exp (-L5 * (s5 - s4))) / L5 +
      Real.exp (-H5) / c := by
  intro H1 H2 H3 H4 H5
  have htail_p := singleExp_tail_props J tau tref htau
  have hcont : ContinuousOn (singleExpKernel J tau) (Set.Ici tref) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.neg.div_const tau))).continuousOn
  have hbd : ∀ u : ℝ, tref ≤ u → -|J| ≤ singleExpKernel J tau u ∧ singleExpKernel J tau u ≤ |J| := by
    intro u hu
    have h0 : 0 ≤ Real.exp (-u / tau) := le_of_lt (Real.exp_pos _)
    have h1 : Real.exp (-u / tau) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htau))
    unfold singleExpKernel; rw [abs_of_nonneg hJ]; constructor <;> nlinarith
  have hMg0 : 0 ≤ ∫ u in Set.Ioi tref, |qrGamma (singleExpKernel J tau) u| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hcif := qrCIF_props hc (abs_nonneg J) hcont hbd htail_p.1 hA0
  have hsp := survivorFromHazard_props htref (mul_pos hc (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg J, hA0, hMg0]))
      (le_of_lt hc))
    hcif.1 hcif.2
  have hInt : ∀ a b : ℝ, tref ≤ a → a ≤ b →
      IntervalIntegrable (qrCIF c (singleExpKernel J tau) A0) MeasureTheory.volume a b :=
    fun a b ha hab =>
      (hcif.1.mono (by rw [Set.uIcc_of_le hab]; exact fun _ h => le_trans ha h.1)).intervalIntegrable
  have hstep_int : ∀ a b H L : ℝ, tref ≤ a → a ≤ b → 0 < L →
      H ≤ ∫ v in tref..a, qrCIF c (singleExpKernel J tau) A0 v →
      L ≤ qrCIF c (singleExpKernel J tau) A0 b →
      (H + L * (b - a) ≤ ∫ v in tref..b, qrCIF c (singleExpKernel J tau) A0 v) ∧
      (∫ u in a..b, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
        Real.exp (-H) * (1 - Real.exp (-L * (b - a))) / L) := by
    intro a b H L ha hab hL hHa hLb
    have hseg : L * (b - a) ≤ ∫ v in a..b, qrCIF c (singleExpKernel J tau) A0 v := by
      have := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hInt a b ha hab)
        (fun v hv => le_trans hLb (singleExp_cif_antitone hc hJ htau hA0 hv.2))
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
    have hHb : H + L * (b - a) ≤ ∫ v in tref..b, qrCIF c (singleExpKernel J tau) A0 v := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt tref a (le_refl _) ha) (hInt a b ha hab)
      linarith
    have hint_le : ∫ u in a..b, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
        ∫ u in a..b, Real.exp (-H) * Real.exp (-L * (u - a)) := by
      refine intervalIntegral.integral_mono_on hab
        (by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
          exact hsp.2.2.1.mono_set (fun x hx => lt_of_le_of_lt ha hx.1))
        (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).const_mul
            (Real.exp (-H))).intervalIntegrable a b)
        (fun u hu => ?_)
      rcases eq_or_lt_of_le (le_trans ha hu.1) with hEq | hgt
      · have hua : u = a := le_antisymm (by linarith) hu.1
        have ha0 : a = tref := by linarith
        have hH0 : H ≤ 0 := by rw [ha0, intervalIntegral.integral_same] at hHa; exact hHa
        simp only [qrSurvivor, survivorFromHazard, hua, ha0, le_refl, ↓reduceIte,
          sub_self, mul_zero, Real.exp_zero, mul_one]
        exact Real.one_le_exp (by linarith)
      · simp only [qrSurvivor, survivorFromHazard, not_le.mpr hgt, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hInt tref a (le_refl _) ha) (hInt a u ha hu.1)
        have hseg_u : L * (u - a) ≤ ∫ v in a..u, qrCIF c (singleExpKernel J tau) A0 v := by
          have := intervalIntegral.integral_mono_on hu.1 intervalIntegrable_const (hInt a u ha hu.1)
            (fun v hv => le_trans hLb (singleExp_cif_antitone hc hJ htau hA0 (le_trans hv.2 hu.2)))
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
        linarith
    have heval : ∫ u in a..b, Real.exp (-H) * Real.exp (-L * (u - a)) =
        Real.exp (-H) * (1 - Real.exp (-L * (b - a))) / L := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -L⁻¹ * Real.exp (-L * (u - a)))
          (Real.exp (-L * (x - a))) x := fun x =>
        (((Real.hasDerivAt_exp (-L * (x - a))).comp x
          (((hasDerivAt_id' x).sub_const a).const_mul (-L))).const_mul (-L⁻¹)).congr_deriv (by
            field_simp [ne_of_gt hL])
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b)
      rw [h]; simp only [sub_self, mul_zero, Real.exp_zero]; field_simp [ne_of_gt hL]; ring
    exact ⟨hHb, by linarith⟩
  have hS_int : MeasureTheory.IntegrableOn
      (qrSurvivor c tref (singleExpKernel J tau) A0) (Set.Ioi tref) := hsp.2.2.1
  have h0 : (0 : ℝ) ≤ ∫ v in tref..tref, qrCIF c (singleExpKernel J tau) A0 v := by
    simp
  have st1 := hstep_int tref s1 0 L1 (le_refl _) hs1 hL1 h0 hl1
  have hs2_ge : tref ≤ s2 := le_trans hs1 hs2
  have hs3_ge : tref ≤ s3 := le_trans hs2_ge hs3
  have hs4_ge : tref ≤ s4 := le_trans hs3_ge hs4
  have hs5_ge : tref ≤ s5 := le_trans hs4_ge hs5
  have st2 := hstep_int s1 s2 H1 L2 hs1 hs2 hL2 (by simpa [H1] using st1.1) hl2
  have st3 := hstep_int s2 s3 H2 L3 hs2_ge hs3 hL3 (by simpa [H2] using st2.1) hl3
  have st4 := hstep_int s3 s4 H3 L4 hs3_ge hs4 hL4 (by simpa [H3] using st3.1) hl4
  have st5 := hstep_int s4 s5 H4 L5 hs4_ge hs5 hL5 (by simpa [H4] using st4.1) hl5
  have htail_ub : ∫ u in Set.Ioi s5, qrSurvivor c tref (singleExpKernel J tau) A0 u ≤
      Real.exp (-H5) / c := by
    have hcif_ge_c : ∀ u : ℝ, tref ≤ u → c ≤ qrCIF c (singleExpKernel J tau) A0 u := by
      intro u _
      unfold qrCIF
      have h1 : 0 ≤ singleExpKernel J tau u := mul_nonneg hJ (le_of_lt (Real.exp_pos _))
      have h2 : 0 ≤ qrTailIntegral (singleExpKernel J tau) u :=
        le_trans (mul_nonneg (mul_nonneg hJ (le_of_lt htau)) (le_of_lt (Real.exp_pos _)))
          ((singleExp_tail_props J tau u htau).2.2.2.2 hJ).1
      have harg : 0 ≤ singleExpKernel J tau u + A0 * qrTailIntegral (singleExpKernel J tau) u :=
        add_nonneg h1 (mul_nonneg hA0 h2)
      have hexp1 : 1 ≤ Real.exp (singleExpKernel J tau u + A0 * qrTailIntegral (singleExpKernel J tau) u) :=
        Real.one_le_exp harg
      nlinarith
    have hdom_int : MeasureTheory.IntegrableOn
        (fun u => Real.exp (-H5) * Real.exp (-c * (u - s5))) (Set.Ioi s5) :=
      (integrableOn_exp_neg_mul_sub_Ioi (t0 := s5) hc).const_mul _
    have hle := MeasureTheory.setIntegral_mono_on
      (hS_int.mono_set (Set.Ioi_subset_Ioi hs5_ge)) hdom_int measurableSet_Ioi (fun u hu => by
        have hgt : tref < u := lt_of_le_of_lt hs5_ge hu
        simp only [qrSurvivor, survivorFromHazard, not_le.mpr hgt, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hInt tref s5 (le_refl _) hs5_ge) (hInt s5 u hs5_ge (le_of_lt hu))
        have hseg : c * (u - s5) ≤ ∫ v in s5..u, qrCIF c (singleExpKernel J tau) A0 v := by
          have := intervalIntegral.integral_mono_on (le_of_lt hu) intervalIntegrable_const
            (hInt s5 u hs5_ge (le_of_lt hu)) (fun v hv => hcif_ge_c v (le_trans hs5_ge hv.1))
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
        have hH5 : H5 ≤ ∫ v in tref..s5, qrCIF c (singleExpKernel J tau) A0 v := by
          simpa [H5] using st5.1
        linarith)
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_sub_Ioi (t0 := s5) hc] at hle
    simpa [div_eq_mul_inv] using hle
  rw [integral_Ioi_split hs1 hS_int,
    integral_Ioi_split hs2 (hS_int.mono_set (Set.Ioi_subset_Ioi hs1)),
    integral_Ioi_split hs3 (hS_int.mono_set (Set.Ioi_subset_Ioi hs2_ge)),
    integral_Ioi_split hs4 (hS_int.mono_set (Set.Ioi_subset_Ioi hs3_ge)),
    integral_Ioi_split hs5 (hS_int.mono_set (Set.Ioi_subset_Ioi hs4_ge))]
  have h1 := st1.2
  simp only [neg_zero, Real.exp_zero, one_mul] at h1
  have hsum12 := add_le_add h1 st2.2
  have hsum34 := add_le_add st3.2 st4.2
  have hsum56 := add_le_add st5.2 htail_ub
  have hsum14 := add_le_add hsum12 hsum34
  have htot := add_le_add hsum14 hsum56
  simpa only [add_assoc] using htot

private noncomputable def expPoly6 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720

private noncomputable def expPoly8 (y : ℝ) : ℝ :=
  expPoly6 y + y ^ 7 / 5040 + y ^ 8 / 40320

private lemma exp_neg_le_inv_poly6 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ (expPoly6 y)⁻¹ := by
  have h := exp_neg_le_inv_poly hy (by norm_num : 0 < 7)
  have heq : ∑ k ∈ Finset.range 7, y ^ k / (Nat.factorial k : ℝ) = expPoly6 y := by
    unfold expPoly6
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [heq] at h

private lemma exp_pos_ge_poly6_split {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    (expPoly6 (x / m)) ^ m ≤ Real.exp x := by
  have h := exp_pos_ge_of_poly_split hx hm 7
  have heq : ∑ k ∈ Finset.range 7, (x / m) ^ k / (Nat.factorial k : ℝ) = expPoly6 (x / m) := by
    unfold expPoly6
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [heq] at h

private lemma exp_pos_ge_poly8_split {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    (expPoly8 (x / m)) ^ m ≤ Real.exp x := by
  have h := exp_pos_ge_of_poly_split hx hm 9
  have heq : ∑ k ∈ Finset.range 9, (x / m) ^ k / (Nat.factorial k : ℝ) = expPoly8 (x / m) := by
    unfold expPoly8 expPoly6
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [heq] at h

private lemma fig5b_j3_step_helper {A0 target L1 L2 L3 L4 L5 : ℝ}
    (hA0 : 0 ≤ A0) (htgt : 0 < target)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hL3 : 0 < L3) (hL4 : 0 < L4) (hL5 : 0 < L5)
    (hl1 : L1 ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 (4 / 1000))
    (hl2 : L2 ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 (7 / 1000))
    (hl3 : L3 ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 (11 / 1000))
    (hl4 : L4 ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 (16 / 1000))
    (hl5 : L5 ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 (24 / 1000))
    (hsum :
      let H1 := L1 * (2 / 1000)
      let H2 := H1 + L2 * (3 / 1000)
      let H3 := H2 + L3 * (4 / 1000)
      let H4 := H3 + L4 * (5 / 1000)
      let H5 := H4 + L5 * (8 / 1000)
      let f5 := fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120
      let term := fun (H L dt : ℝ) =>
        (expPoly6 H)⁻¹ * (if L * dt < 1 then (1 - f5 (L * dt)) / L else 1 / L)
      (1 / 500 : ℝ) +
        ((if L1 * (2 / 1000) < 1 then (1 - f5 (L1 * (2 / 1000))) / L1 else 1 / L1) +
         term H1 L2 (3 / 1000) + term H2 L3 (4 / 1000) +
         term H3 L4 (5 / 1000) + term H4 L5 (8 / 1000) + (expPoly6 H5)⁻¹ / 5) < target⁻¹) :
    target < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0 := by
  have h5 := singleExp_survivor_five_split_ub
    (c := 5) (J := 3) (tau := 1 / 50) (tref := 1 / 500)
    (s1 := 4 / 1000) (s2 := 7 / 1000) (s3 := 11 / 1000) (s4 := 16 / 1000) (s5 := 24 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hL1 hL2 hL3 hL4 hL5 hA0 hl1 hl2 hl3 hl4 hl5
  have hfac_le_fn : ∀ L dt : ℝ, 0 < L → 0 ≤ dt →
      (1 - Real.exp (-L * dt)) / L ≤
        (if L * dt < 1 then
          (1 - (1 - L * dt + (L * dt) ^ 2 / 2 - (L * dt) ^ 3 / 6 +
            (L * dt) ^ 4 / 24 - (L * dt) ^ 5 / 120)) / L
        else 1 / L) := by
    intro L dt hL hdt
    split_ifs
    · apply div_le_div_of_nonneg_right _ (le_of_lt hL)
      have hq := exp_neg_ge_quintic (mul_nonneg (le_of_lt hL) hdt)
      have : -L * dt = -(L * dt) := by ring
      rw [this]; linarith
    · apply div_le_div_of_nonneg_right _ (le_of_lt hL)
      linarith [Real.exp_pos (-L * dt)]
  have hterm_le : ∀ H L dt : ℝ, 0 ≤ H → 0 < L → 0 ≤ dt →
      Real.exp (-H) * (1 - Real.exp (-L * dt)) / L ≤
        (expPoly6 H)⁻¹ *
          (if L * dt < 1 then
            (1 - (1 - L * dt + (L * dt) ^ 2 / 2 - (L * dt) ^ 3 / 6 +
              (L * dt) ^ 4 / 24 - (L * dt) ^ 5 / 120)) / L
          else 1 / L) := by
    intro H L dt hH hL hdt
    have hE := exp_neg_le_inv_poly6 hH
    have hnum_nonneg : 0 ≤ 1 - Real.exp (-L * dt) := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -L * dt ≤ 0)]
    calc
      Real.exp (-H) * (1 - Real.exp (-L * dt)) / L
          = Real.exp (-H) * ((1 - Real.exp (-L * dt)) / L) := by ring
      _ ≤ (expPoly6 H)⁻¹ * ((1 - Real.exp (-L * dt)) / L) :=
        mul_le_mul_of_nonneg_right hE (div_nonneg hnum_nonneg (le_of_lt hL))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfac_le_fn L dt hL hdt)
          (le_trans (le_of_lt (Real.exp_pos _)) hE)
  set H1 := L1 * (2 / 1000 : ℝ)
  set H2 := H1 + L2 * (3 / 1000 : ℝ)
  set H3 := H2 + L3 * (4 / 1000 : ℝ)
  set H4 := H3 + L4 * (5 / 1000 : ℝ)
  set H5 := H4 + L5 * (8 / 1000 : ℝ)
  have hH1 : 0 ≤ H1 := by positivity
  have hH2 : 0 ≤ H2 := by positivity
  have hH3 : 0 ≤ H3 := by positivity
  have hH4 : 0 ≤ H4 := by positivity
  have hH5 : 0 ≤ H5 := by positivity
  have ht1 := hfac_le_fn L1 (2 / 1000) hL1 (by norm_num)
  have ht2 := hterm_le H1 L2 (3 / 1000) hH1 hL2 (by norm_num)
  have ht3 := hterm_le H2 L3 (4 / 1000) hH2 hL3 (by norm_num)
  have ht4 := hterm_le H3 L4 (5 / 1000) hH3 hL4 (by norm_num)
  have ht5 := hterm_le H4 L5 (8 / 1000) hH4 hL5 (by norm_num)
  have ht6 : Real.exp (-H5) / 5 ≤ (expPoly6 H5)⁻¹ / 5 :=
    div_le_div_of_nonneg_right (exp_neg_le_inv_poly6 hH5) (by norm_num)
  have hnorm1 : (4 / 1000 : ℝ) - 1 / 500 = 2 / 1000 := by norm_num
  have hnorm2 : (7 / 1000 : ℝ) - 4 / 1000 = 3 / 1000 := by norm_num
  have hnorm3 : (11 / 1000 : ℝ) - 7 / 1000 = 4 / 1000 := by norm_num
  have hnorm4 : (16 / 1000 : ℝ) - 11 / 1000 = 5 / 1000 := by norm_num
  have hnorm5 : (24 / 1000 : ℝ) - 16 / 1000 = 8 / 1000 := by norm_num
  rw [hnorm1, hnorm2, hnorm3, hnorm4, hnorm5] at h5
  have hden_lt : (1 / 500 : ℝ) +
      ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0 u <
      target⁻¹ := by
    have h5' : ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0 u ≤
        (1 - Real.exp (-L1 * (2 / 1000))) / L1 +
        Real.exp (-H1) * (1 - Real.exp (-L2 * (3 / 1000))) / L2 +
        Real.exp (-H2) * (1 - Real.exp (-L3 * (4 / 1000))) / L3 +
        Real.exp (-H3) * (1 - Real.exp (-L4 * (5 / 1000))) / L4 +
        Real.exp (-H4) * (1 - Real.exp (-L5 * (8 / 1000))) / L5 +
        Real.exp (-H5) / 5 := h5
    have hsum' :
        (1 / 500 : ℝ) +
          ((if L1 * (2 / 1000) < 1 then
              (1 - (1 - L1 * (2 / 1000) + (L1 * (2 / 1000)) ^ 2 / 2 - (L1 * (2 / 1000)) ^ 3 / 6 +
                (L1 * (2 / 1000)) ^ 4 / 24 - (L1 * (2 / 1000)) ^ 5 / 120)) / L1 else 1 / L1) +
           (expPoly6 H1)⁻¹ * (if L2 * (3 / 1000) < 1 then
              (1 - (1 - L2 * (3 / 1000) + (L2 * (3 / 1000)) ^ 2 / 2 - (L2 * (3 / 1000)) ^ 3 / 6 +
                (L2 * (3 / 1000)) ^ 4 / 24 - (L2 * (3 / 1000)) ^ 5 / 120)) / L2 else 1 / L2) +
           (expPoly6 H2)⁻¹ * (if L3 * (4 / 1000) < 1 then
              (1 - (1 - L3 * (4 / 1000) + (L3 * (4 / 1000)) ^ 2 / 2 - (L3 * (4 / 1000)) ^ 3 / 6 +
                (L3 * (4 / 1000)) ^ 4 / 24 - (L3 * (4 / 1000)) ^ 5 / 120)) / L3 else 1 / L3) +
           (expPoly6 H3)⁻¹ * (if L4 * (5 / 1000) < 1 then
              (1 - (1 - L4 * (5 / 1000) + (L4 * (5 / 1000)) ^ 2 / 2 - (L4 * (5 / 1000)) ^ 3 / 6 +
                (L4 * (5 / 1000)) ^ 4 / 24 - (L4 * (5 / 1000)) ^ 5 / 120)) / L4 else 1 / L4) +
           (expPoly6 H4)⁻¹ * (if L5 * (8 / 1000) < 1 then
              (1 - (1 - L5 * (8 / 1000) + (L5 * (8 / 1000)) ^ 2 / 2 - (L5 * (8 / 1000)) ^ 3 / 6 +
                (L5 * (8 / 1000)) ^ 4 / 24 - (L5 * (8 / 1000)) ^ 5 / 120)) / L5 else 1 / L5) +
           (expPoly6 H5)⁻¹ / 5) < target⁻¹ := hsum
    linarith [h5', ht1, ht2, ht3, ht4, ht5, ht6, hsum']
  have hden_pos : 0 < (1 / 500 : ℝ) +
      ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0 u := by
    have hnonneg : 0 ≤
        ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0 u :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => by
        unfold qrSurvivor survivorFromHazard
        split_ifs
        · norm_num
        · exact le_of_lt (Real.exp_pos _))
    linarith
  unfold qrTransfer
  have := (inv_lt_inv₀ (inv_pos.mpr htgt) hden_pos).mpr hden_lt
  simpa using this

private lemma cif_j3_lb6 {s e_lb g_lb A0 L : ℝ} (hA0 : 0 ≤ A0)
    (he : e_lb ≤ Real.exp (-s / (1 / 50)))
    (hg : g_lb ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) s)
    (harg_nonneg : 0 ≤ 3 * e_lb + A0 * g_lb)
    (m : ℕ) (hm : 0 < m)
    (hL : L ≤ 5 * (expPoly6 ((3 * e_lb + A0 * g_lb) / m)) ^ m) :
    L ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 s := by
  unfold qrCIF
  change L ≤ 5 * Real.exp (3 * Real.exp (-s / (1 / 50)) + A0 * qrTailIntegral (singleExpKernel 3 (1 / 50)) s)
  have harg : 3 * e_lb + A0 * g_lb ≤
      3 * Real.exp (-s / (1 / 50)) + A0 * qrTailIntegral (singleExpKernel 3 (1 / 50)) s := by
    nlinarith
  have hexp : (expPoly6 ((3 * e_lb + A0 * g_lb) / m)) ^ m ≤
      Real.exp (3 * Real.exp (-s / (1 / 50)) + A0 * qrTailIntegral (singleExpKernel 3 (1 / 50)) s) :=
    le_trans (exp_pos_ge_poly6_split harg_nonneg hm) (Real.exp_le_exp.mpr harg)
  nlinarith [hL, hexp]

private lemma cif_j3_lb8 {s e_lb g_lb A0 L : ℝ} (hA0 : 0 ≤ A0)
    (he : e_lb ≤ Real.exp (-s / (1 / 50)))
    (hg : g_lb ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) s)
    (harg_nonneg : 0 ≤ 3 * e_lb + A0 * g_lb)
    (m : ℕ) (hm : 0 < m)
    (hL : L ≤ 5 * (expPoly8 ((3 * e_lb + A0 * g_lb) / m)) ^ m) :
    L ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) A0 s := by
  unfold qrCIF
  change L ≤ 5 * Real.exp (3 * Real.exp (-s / (1 / 50)) + A0 * qrTailIntegral (singleExpKernel 3 (1 / 50)) s)
  have harg : 3 * e_lb + A0 * g_lb ≤
      3 * Real.exp (-s / (1 / 50)) + A0 * qrTailIntegral (singleExpKernel 3 (1 / 50)) s := by
    nlinarith
  have hexp : (expPoly8 ((3 * e_lb + A0 * g_lb) / m)) ^ m ≤
      Real.exp (3 * Real.exp (-s / (1 / 50)) + A0 * qrTailIntegral (singleExpKernel 3 (1 / 50)) s) :=
    le_trans (exp_pos_ge_poly8_split harg_nonneg hm) (Real.exp_le_exp.mpr harg)
  nlinarith [hL, hexp]

private lemma fig5b_j3_knots :
    ((818 / 1000 : ℝ) ≤ Real.exp (-(4 / 1000 : ℝ) / (1 / 50)) ∧
     (704 / 1000 : ℝ) ≤ Real.exp (-(7 / 1000 : ℝ) / (1 / 50)) ∧
     (576 / 1000 : ℝ) ≤ Real.exp (-(11 / 1000 : ℝ) / (1 / 50)) ∧
     (449 / 1000 : ℝ) ≤ Real.exp (-(16 / 1000 : ℝ) / (1 / 50)) ∧
     (297 / 1000 : ℝ) ≤ Real.exp (-(24 / 1000 : ℝ) / (1 / 50))) ∧
    ((106 / 1000 : ℝ) ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) (4 / 1000) ∧
     (80 / 1000 : ℝ) ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) (7 / 1000) ∧
     (57 / 1000 : ℝ) ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) (11 / 1000) ∧
     (39 / 1000 : ℝ) ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) (16 / 1000) ∧
     (22 / 1000 : ℝ) ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) (24 / 1000)) := by
  have he1 : (818 / 1000 : ℝ) ≤ Real.exp (-(4 / 1000 : ℝ) / (1 / 50)) := by
    have h := exp_neg_ge_quintic (y := 2 / 10) (by norm_num)
    rw [show -(4 / 1000 : ℝ) / (1 / 50) = -(2 / 10) by norm_num]; norm_num at h; linarith
  have he2 : (704 / 1000 : ℝ) ≤ Real.exp (-(7 / 1000 : ℝ) / (1 / 50)) := by
    have h := exp_neg_ge_quintic (y := 35 / 100) (by norm_num)
    rw [show -(7 / 1000 : ℝ) / (1 / 50) = -(35 / 100) by norm_num]; norm_num at h; linarith
  have he3 : (576 / 1000 : ℝ) ≤ Real.exp (-(11 / 1000 : ℝ) / (1 / 50)) := by
    have h := exp_neg_ge_quintic (y := 55 / 100) (by norm_num)
    rw [show -(11 / 1000 : ℝ) / (1 / 50) = -(55 / 100) by norm_num]; norm_num at h; linarith
  have he4 : (449 / 1000 : ℝ) ≤ Real.exp (-(16 / 1000 : ℝ) / (1 / 50)) := by
    have h := exp_neg_ge_quintic (y := 8 / 10) (by norm_num)
    rw [show -(16 / 1000 : ℝ) / (1 / 50) = -(8 / 10) by norm_num]; norm_num at h; linarith
  have he5 : (297 / 1000 : ℝ) ≤ Real.exp (-(24 / 1000 : ℝ) / (1 / 50)) := by
    have h := exp_neg_ge_quintic (y := 12 / 10) (by norm_num)
    rw [show -(24 / 1000 : ℝ) / (1 / 50) = -(12 / 10) by norm_num]; norm_num at h; linarith
  have hG_from_e : ∀ s e_lb g_lb : ℝ, 0 ≤ e_lb →
      e_lb ≤ Real.exp (-s / (1 / 50)) →
      g_lb ≤ (1 / 50 : ℝ) * ((3 * e_lb) + (3 * e_lb) ^ 2 / 4 + (3 * e_lb) ^ 3 / 18 +
        (3 * e_lb) ^ 4 / 96 + (3 * e_lb) ^ 5 / 600) →
      g_lb ≤ qrTailIntegral (singleExpKernel 3 (1 / 50)) s := by
    intro s e_lb g_lb he0 he hg
    have hpoly := singleExp_tail_poly5_lb (J := 3) (tau := 1 / 50) (s := s)
      (by norm_num) (by norm_num)
    dsimp only at hpoly
    have hx : 3 * e_lb ≤ 3 * Real.exp (-s / (1 / 50)) := by linarith
    have hx0 : 0 ≤ 3 * e_lb := by linarith
    have h2 := pow_le_pow_left₀ hx0 hx 2
    have h3 := pow_le_pow_left₀ hx0 hx 3
    have h4 := pow_le_pow_left₀ hx0 hx 4
    have h5 := pow_le_pow_left₀ hx0 hx 5
    linarith
  exact ⟨⟨he1, he2, he3, he4, he5⟩,
    ⟨hG_from_e _ _ _ (by norm_num) he1 (by norm_num),
     hG_from_e _ _ _ (by norm_num) he2 (by norm_num),
     hG_from_e _ _ _ (by norm_num) he3 (by norm_num),
     hG_from_e _ _ _ (by norm_num) he4 (by norm_num),
     hG_from_e _ _ _ (by norm_num) he5 (by norm_num)⟩⟩

private lemma fig5b_j3_step0 :
    (7 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 0 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 58) (L2 := 41) (L3 := 28) (L4 := 19) (L5 := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb8 (by norm_num) he1 hg1 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he2 hg2 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he3 hg3 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step7 :
    (10 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 7 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 121) (L2 := 72) (L3 := 83 / 2) (L4 := 25) (L5 := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb8 (by norm_num) he2 hg2 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he3 hg3 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step10 :
    (12 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 10 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 166) (L2 := 183 / 2) (L3 := 99 / 2) (L4 := 28) (L5 := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb8 (by norm_num) he2 hg2 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he3 hg3 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step12 :
    (14 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 12 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 409 / 2) (L2 := 107) (L3 := 111 / 2) (L4 := 61 / 2) (L5 := 31 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb6 (by norm_num) he2 hg2 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb8 (by norm_num) he3 hg3 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step14 :
    (17 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 14 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 503 / 2) (L2 := 251 / 2) (L3 := 62) (L4 := 33) (L5 := 33 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb6 (by norm_num) he2 hg2 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb8 (by norm_num) he3 hg3 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step17 :
    (24 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 17 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 703 / 2) (L2 := 159) (L3 := 74) (L4 := 37) (L5 := 35 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 3 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb6 (by norm_num) he2 hg2 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb6 (by norm_num) he3 hg3 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step24 :
    (50 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 24 := by
  rcases fig5b_j3_knots with ⟨⟨he1, he2, he3, he4, he5⟩, ⟨hg1, hg2, hg3, hg4, hg5⟩⟩
  exact fig5b_j3_step_helper (L1 := 730) (L2 := 281) (L3 := 110) (L4 := 49) (L5 := 41 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 4 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb6 (by norm_num) he2 hg2 (by norm_num) 3 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb6 (by norm_num) he3 hg3 (by norm_num) 2 (by norm_num) (by norm_num [expPoly6]))
    (cif_j3_lb8 (by norm_num) he4 hg4 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (cif_j3_lb8 (by norm_num) he5 hg5 (by norm_num) 1 (by norm_num) (by norm_num [expPoly8, expPoly6]))
    (by norm_num [expPoly6])

private lemma fig5b_j3_step50 :
    (450 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 50 := by
  rcases fig5b_j3_knots with ⟨⟨he1, _, _, _, _⟩, ⟨hg1, _, _, _, _⟩⟩
  have hlam50 : (11600 : ℝ) ≤ qrCIF 5 (singleExpKernel 3 (1 / 50)) 50 (4 / 1000) :=
    cif_j3_lb6 (by norm_num) he1 hg1 (by norm_num) 8 (by norm_num) (by norm_num [expPoly6])
  have hsurv_ub := singleExp_survivor_one_split_ub
    (c := 5) (J := 3) (tau := 1 / 50) (tref := 1 / 500) (s1 := 4 / 1000) (L1 := 11600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun u _ hu => le_trans hlam50 (singleExp_cif_antitone (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hu))
  have he_tail : Real.exp (-11600 * (4 / 1000 - 1 / 500)) ≤ 1 / 10000 := by
    have h1 := exp_neg_le_inv_poly (y := 23) (by norm_num) (by norm_num : 0 < 5)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have hle : Real.exp (-11600 * (4 / 1000 - 1 / 500)) ≤ Real.exp (-(23 : ℝ)) :=
      Real.exp_le_exp.mpr (by norm_num)
    norm_num at h1; linarith
  have hden_lt : (1 / 500 : ℝ) +
      ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 50 u <
      (450 : ℝ)⁻¹ := by
    have : (1 / 500 : ℝ) + ((11600 : ℝ)⁻¹ + (1 / 10000 : ℝ) / 5) < (450 : ℝ)⁻¹ := by norm_num
    linarith
  have hden_pos : 0 < (1 / 500 : ℝ) +
      ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 50 u := by
    have hnonneg : 0 ≤
        ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 3 (1 / 50)) 50 u :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => by
        unfold qrSurvivor survivorFromHazard; split_ifs <;> positivity)
    linarith
  unfold qrTransfer
  have := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < (450 : ℝ)⁻¹) hden_pos).mpr hden_lt
  simpa using this

theorem solution_single_exp_qr_three_phase_classification :
    StatementSingleExpQRThreePhaseClassification := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Tail integral properties
    exact singleExp_tail_props
  · -- Part 2: Continuity, monotonicity, refractory ceiling, universal fixed-point existence
    intro c J tau tref hc htau htref
    have hcont : ContinuousOn (singleExpKernel J tau) (Set.Ici tref) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.neg.div_const tau))).continuousOn
    have hbd : ∀ u : ℝ, tref ≤ u →
        -|J| ≤ singleExpKernel J tau u ∧ singleExpKernel J tau u ≤ |J| := by
      intro u hu
      have h1 : Real.exp (-u / tau) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htau))
      have h0 : 0 ≤ Real.exp (-u / tau) := le_of_lt (Real.exp_pos _)
      have habs : |singleExpKernel J tau u| ≤ |J| := by
        unfold singleExpKernel
        rw [abs_mul, abs_of_nonneg h0]
        nlinarith [abs_nonneg J]
      exact abs_le.mp habs
    have hint := (singleExp_tail_props J tau tref htau).1
    have hcb := qrTransfer_continuousOn_and_bounds hc htref (abs_nonneg J) hcont hbd hint
    have hanti : J ≤ 0 → AntitoneOn (qrTransfer c tref (singleExpKernel J tau)) (Set.Ici 0) := by
      intro hJ
      refine qrTransfer_antitone_of_nonpos_tail hc htref (abs_nonneg J) hcont hbd hint (fun u _ => ?_)
      rcases eq_or_lt_of_le hJ with rfl | hlt
      · rw [(singleExp_tail_props 0 tau u htau).2.2.1 rfl]
      · exact le_of_lt ((singleExp_tail_props J tau u htau).2.1 hlt)
    have hmono : 0 ≤ J → MonotoneOn (qrTransfer c tref (singleExpKernel J tau)) (Set.Ici 0) := by
      intro hJ
      refine qrTransfer_monotone_of_nonneg_tail hc htref (abs_nonneg J) hcont hbd hint (fun u _ => ?_)
      exact le_trans (mul_nonneg (mul_nonneg hJ (le_of_lt htau)) (le_of_lt (Real.exp_pos _)))
        ((singleExp_tail_props J tau u htau).2.2.2.2 hJ).1
    have hex : ∃ Ahat : ℝ, 0 < Ahat ∧ Ahat < lambdaMax tref ∧
        qrTransfer c tref (singleExpKernel J tau) Ahat = Ahat := by
      have hg_cont : ContinuousOn (fun A => qrTransfer c tref (singleExpKernel J tau) A - A)
          (Set.Icc 0 (lambdaMax tref)) :=
        (hcb.1.mono (fun x hx => hx.1)).sub continuousOn_id
      have hlmax_pos : 0 < lambdaMax tref := inv_pos.mpr htref
      have h0 : 0 < qrTransfer c tref (singleExpKernel J tau) 0 - 0 := by
        simpa using (hcb.2 0 (le_refl 0)).1
      have h1 : qrTransfer c tref (singleExpKernel J tau) (lambdaMax tref) - lambdaMax tref < 0 := by
        linarith [(hcb.2 (lambdaMax tref) (le_of_lt hlmax_pos)).2]
      rcases exists_root_Ioo_of_sign_change hlmax_pos hg_cont h0 h1 with ⟨Ahat, hA1, hA2, hr⟩
      exact ⟨Ahat, hA1, hA2, sub_eq_zero.mp hr⟩
    exact ⟨hcb.1, hanti, hmono, hcb.2, hex⟩
  · -- Part 3: Fig. 5B Top (J = -1, c = 5) -> STABLE
    have hcont : ContinuousOn (singleExpKernel (-1) (1 / 50)) (Set.Ici (1 / 500 : ℝ)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.neg.div_const (1 / 50 : ℝ)))).continuousOn
    have hbd : ∀ u : ℝ, (1 / 500 : ℝ) ≤ u →
        -1 ≤ singleExpKernel (-1) (1 / 50) u ∧ singleExpKernel (-1) (1 / 50) u ≤ 0 := by
      intro u hu
      have h1 : Real.exp (-u / (1 / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      unfold singleExpKernel; constructor <;> nlinarith [Real.exp_pos (-u / (1 / 50))]
    have hstab := nonpos_kernel_stability_core (c := 5) (tref := 1 / 500) (B := 1)
      (by norm_num) (by norm_num) (by norm_num) hcont hbd
      (singleExp_tail_props (-1) (1 / 50) (1 / 500) (by norm_num)).1
    refine ⟨hstab.2.2.2.1, fun Ahat hA0 hAfix => ?_⟩
    have h := hstab.2.2.2.2 Ahat hA0 hAfix
    refine ⟨h.1, ?_, h.2.2 (by norm_num)⟩
    have h5 : (5 : ℝ) / (1 + 5 * (1 / 500)) < 5 := by norm_num
    exact lt_of_le_of_lt h.2.1 h5
  · -- Part 4: Fig. 5B Middle (J = 1, c = 5) -> FRAGILE (at least 3 fixed points)
    have hcont_eta : ContinuousOn (singleExpKernel 1 (1 / 50)) (Set.Ici (1 / 500 : ℝ)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.neg.div_const (1 / 50 : ℝ)))).continuousOn
    have hbd_eta : ∀ u : ℝ, (1 / 500 : ℝ) ≤ u →
        -1 ≤ singleExpKernel 1 (1 / 50) u ∧ singleExpKernel 1 (1 / 50) u ≤ 1 := by
      intro u hu
      have h1 : Real.exp (-u / (1 / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      unfold singleExpKernel; constructor <;> nlinarith [Real.exp_pos (-u / (1 / 50))]
    have hcb := qrTransfer_continuousOn_and_bounds (c := 5) (tref := 1 / 500) (B := 1)
      (by norm_num) (by norm_num) (by norm_num) hcont_eta hbd_eta
      (singleExp_tail_props 1 (1 / 50) (1 / 500) (by norm_num)).1
    set g := fun A : ℝ => qrTransfer 5 (1 / 500) (singleExpKernel 1 (1 / 50)) A - A
    have hg_cont : ContinuousOn g (Set.Ici 0) := hcb.1.sub continuousOn_id
    -- (a) g(0) > 0
    have hg0 : 0 < g 0 := by simpa [g] using (hcb.2 0 (le_refl 0)).1
    -- (b) g(20) < 0 via one-split lower bound on survivor integral at s1 = 42/1000
    have hg20 : g 20 < 0 := by
      have he0 : Real.exp (-(1 / 500 : ℝ) / (1 / 50)) ≤ 91 / 100 := by
        have h1 := exp_neg_le_inv_poly (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : 0 < 4)
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        have heq : -(1 / 500 : ℝ) / (1 / 50) = -(1 / 10 : ℝ) := by norm_num
        rw [heq]; linarith
      have he1 : Real.exp (-(42 / 1000 : ℝ) / (1 / 50)) ≤ 13 / 100 := by
        have h1 := exp_neg_le_inv_poly (by norm_num : (0 : ℝ) ≤ 21 / 10) (by norm_num : 0 < 6)
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        have heq : -(42 / 1000 : ℝ) / (1 / 50) = -(21 / 10 : ℝ) := by norm_num
        rw [heq]; linarith
      have hG0 : qrTailIntegral (singleExpKernel 1 (1 / 50)) (1 / 500) ≤ 46 / 1000 := by
        have h1 := ((singleExp_tail_props 1 (1 / 50) (1 / 500) (by norm_num)).2.2.2.2 (by norm_num)).2
        have hexp_ub : Real.exp (91 / 100 : ℝ) ≤ 25 / 10 := by
          have := exp_pos_le_of_cubic_split (x := 91 / 100) (by norm_num) (m := 2) (by norm_num) (by norm_num)
          norm_num at this; linarith
        have h2 : Real.exp (1 * Real.exp (-(1 / 500 : ℝ) / (1 / 50))) ≤ 25 / 10 :=
          le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_ub
        calc
          qrTailIntegral (singleExpKernel 1 (1 / 50)) (1 / 500)
              ≤ 1 * (1 / 50) * Real.exp (-(1 / 500 : ℝ) / (1 / 50)) *
                  Real.exp (1 * Real.exp (-(1 / 500 : ℝ) / (1 / 50))) := h1
          _ ≤ 1 * (1 / 50) * (91 / 100) * (25 / 10) := by
            have := mul_le_mul he0 h2 (le_of_lt (Real.exp_pos _)) (by norm_num)
            nlinarith
          _ ≤ 46 / 1000 := by norm_num
      have hG1 : qrTailIntegral (singleExpKernel 1 (1 / 50)) (42 / 1000) ≤ 3 / 1000 := by
        have h1 := ((singleExp_tail_props 1 (1 / 50) (42 / 1000) (by norm_num)).2.2.2.2 (by norm_num)).2
        have hexp_ub : Real.exp (13 / 100 : ℝ) ≤ 115 / 100 := by
          have := exp_pos_le_of_cubic_split (x := 13 / 100) (by norm_num) (m := 1) (by norm_num) (by norm_num)
          norm_num at this; linarith
        have h2 : Real.exp (1 * Real.exp (-(42 / 1000 : ℝ) / (1 / 50))) ≤ 115 / 100 :=
          le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_ub
        calc
          qrTailIntegral (singleExpKernel 1 (1 / 50)) (42 / 1000)
              ≤ 1 * (1 / 50) * Real.exp (-(42 / 1000 : ℝ) / (1 / 50)) *
                  Real.exp (1 * Real.exp (-(42 / 1000 : ℝ) / (1 / 50))) := h1
          _ ≤ 1 * (1 / 50) * (13 / 100) * (115 / 100) := by
            have := mul_le_mul he1 h2 (le_of_lt (Real.exp_pos _)) (by norm_num)
            nlinarith
          _ ≤ 3 / 1000 := by norm_num
      have hU1_cif : qrCIF 5 (singleExpKernel 1 (1 / 50)) 20 (1 / 500) ≤ 32 := by
        unfold qrCIF
        change 5 * Real.exp (1 * Real.exp (-(1 / 500 : ℝ) / (1 / 50)) +
            20 * qrTailIntegral (singleExpKernel 1 (1 / 50)) (1 / 500)) ≤ 32
        have harg : 1 * Real.exp (-(1 / 500 : ℝ) / (1 / 50)) +
            20 * qrTailIntegral (singleExpKernel 1 (1 / 50)) (1 / 500) ≤ 183 / 100 := by
          linarith
        have hexp_ub : Real.exp (183 / 100 : ℝ) ≤ 64 / 10 := by
          have := exp_pos_le_of_cubic_split (x := 183 / 100) (by norm_num) (m := 4) (by norm_num) (by norm_num)
          norm_num at this; linarith
        have := le_trans (Real.exp_le_exp.mpr harg) hexp_ub
        linarith
      have hU2_cif : qrCIF 5 (singleExpKernel 1 (1 / 50)) 20 (42 / 1000) ≤ 61 / 10 := by
        unfold qrCIF
        change 5 * Real.exp (1 * Real.exp (-(42 / 1000 : ℝ) / (1 / 50)) +
            20 * qrTailIntegral (singleExpKernel 1 (1 / 50)) (42 / 1000)) ≤ 61 / 10
        have harg : 1 * Real.exp (-(42 / 1000 : ℝ) / (1 / 50)) +
            20 * qrTailIntegral (singleExpKernel 1 (1 / 50)) (42 / 1000) ≤ 19 / 100 := by
          linarith
        have hexp_ub : Real.exp (19 / 100 : ℝ) ≤ 122 / 100 := by
          have := exp_pos_le_of_cubic_split (x := 19 / 100) (by norm_num) (m := 1) (by norm_num) (by norm_num)
          norm_num at this; linarith
        have := le_trans (Real.exp_le_exp.mpr harg) hexp_ub
        linarith
      have hsurv_lb := singleExp_survivor_one_split_lb
        (c := 5) (J := 1) (tau := 1 / 50) (tref := 1 / 500) (s1 := 42 / 1000)
        (U1 := 32) (U2 := 61 / 10) (A0 := 20)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun u hu _ => le_trans (singleExp_cif_antitone (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hu) hU1_cif)
        (fun u hu => le_trans (singleExp_cif_antitone (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hu) hU2_cif)
      have heH_lb : (27 / 100 : ℝ) ≤ Real.exp (-32 * (42 / 1000 - 1 / 500)) := by
        have hq := exp_neg_ge_quintic (y := 128 / 100) (by norm_num)
        have heq : (-32 : ℝ) * (42 / 1000 - 1 / 500) = -(128 / 100) := by norm_num
        rw [heq]; norm_num at hq; linarith
      have hint_gt : (49 / 1000 : ℝ) <
          ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 1 (1 / 50)) 20 u := by
        have hlin : (1 - Real.exp (-32 * (42 / 1000 - 1 / 500))) / 32 +
            Real.exp (-32 * (42 / 1000 - 1 / 500)) / (61 / 10) =
            1 / 32 + (10 / 61 - 1 / 32) * Real.exp (-32 * (42 / 1000 - 1 / 500)) := by ring
        rw [hlin] at hsurv_lb
        have hstep : (1 / 32 : ℝ) + (10 / 61 - 1 / 32) * (27 / 100) ≤
            1 / 32 + (10 / 61 - 1 / 32) * Real.exp (-32 * (42 / 1000 - 1 / 500)) := by
          nlinarith
        linarith
      have hf20_lt : qrTransfer 5 (1 / 500) (singleExpKernel 1 (1 / 50)) 20 < 20 := by
        unfold qrTransfer
        have hden : (1 / 20 : ℝ) < (1 / 500 : ℝ) +
            ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 1 (1 / 50)) 20 u := by
          linarith
        have := (inv_lt_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 20)).mpr hden
        simpa using this
      dsimp only [g]; linarith
    -- (c) g(450) > 0 via one-split upper bound on survivor integral at s1 = 4/1000
    have hg450 : 0 < g (lambdaThr (1 / 500)) := by
      have hthr_eq : lambdaThr (1 / 500) = 450 := by unfold lambdaThr lambdaMax; norm_num
      rw [hthr_eq]
      have he2 : (818 / 1000 : ℝ) ≤ Real.exp (-(4 / 1000 : ℝ) / (1 / 50)) := by
        have hq := exp_neg_ge_cubic (y := 1 / 5) (by norm_num)
        have heq : -(4 / 1000 : ℝ) / (1 / 50) = -(1 / 5 : ℝ) := by norm_num
        rw [heq]; norm_num at hq; linarith
      have hG2 : (1636 / 100000 : ℝ) ≤ qrTailIntegral (singleExpKernel 1 (1 / 50)) (4 / 1000) := by
        have h1 := ((singleExp_tail_props 1 (1 / 50) (4 / 1000) (by norm_num)).2.2.2.2 (by norm_num)).1
        linarith
      have hlam_s1 : (14500 : ℝ) ≤ qrCIF 5 (singleExpKernel 1 (1 / 50)) 450 (4 / 1000) := by
        unfold qrCIF
        change 14500 ≤ 5 * Real.exp (1 * Real.exp (-(4 / 1000 : ℝ) / (1 / 50)) +
            450 * qrTailIntegral (singleExpKernel 1 (1 / 50)) (4 / 1000))
        have harg : (8 : ℝ) ≤ 1 * Real.exp (-(4 / 1000 : ℝ) / (1 / 50)) +
            450 * qrTailIntegral (singleExpKernel 1 (1 / 50)) (4 / 1000) := by linarith
        have hexp8 : (2900 : ℝ) ≤ Real.exp 8 := by
          have := exp_pos_ge_of_poly_split (x := 8) (by norm_num) (m := 4) (by norm_num) 7
          simp [Finset.sum_range_succ, Nat.factorial] at this
          norm_num at this; linarith
        have := le_trans hexp8 (Real.exp_le_exp.mpr harg)
        linarith
      have hsurv_ub := singleExp_survivor_one_split_ub
        (c := 5) (J := 1) (tau := 1 / 50) (tref := 1 / 500) (s1 := 4 / 1000) (L1 := 14500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
        (fun u _ hu => le_trans hlam_s1 (singleExp_cif_antitone (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hu))
      have he_tail : Real.exp (-14500 * (4 / 1000 - 1 / 500)) ≤ 1 / 10000 := by
        have h1 := exp_neg_le_inv_poly (y := 29) (by norm_num) (by norm_num : 0 < 5)
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        have heq : (-14500 : ℝ) * (4 / 1000 - 1 / 500) = -(29 : ℝ) := by norm_num
        rw [heq]; norm_num at h1; linarith
      have hden_lt : (1 / 500 : ℝ) +
          ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 1 (1 / 50)) 450 u <
          (450 : ℝ)⁻¹ := by
        have : (1 / 500 : ℝ) + ((14500 : ℝ)⁻¹ + (1 / 10000 : ℝ) / 5) < (450 : ℝ)⁻¹ := by norm_num
        linarith
      have hden_pos : 0 < (1 / 500 : ℝ) +
          ∫ u in Set.Ioi (1 / 500 : ℝ), qrSurvivor 5 (1 / 500) (singleExpKernel 1 (1 / 50)) 450 u :=
        inv_pos.mp (hcb.2 450 (by norm_num)).1
      have hf450_gt : (450 : ℝ) < qrTransfer 5 (1 / 500) (singleExpKernel 1 (1 / 50)) 450 := by
        unfold qrTransfer
        have := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < (450 : ℝ)⁻¹) hden_pos).mpr hden_lt
        simpa using this
      dsimp only [g]; linarith
    -- (d) g(500) < 0
    have hg500 : g (lambdaMax (1 / 500)) < 0 := by
      have hpos : 0 ≤ lambdaMax (1 / 500) := by unfold lambdaMax; norm_num
      dsimp only [g]; linarith [(hcb.2 (lambdaMax (1 / 500)) hpos).2]
    have hthr_gt20 : (20 : ℝ) < lambdaThr (1 / 500) := by unfold lambdaThr lambdaMax; norm_num
    have hlmax_gt : lambdaThr (1 / 500) < lambdaMax (1 / 500) := by unfold lambdaThr lambdaMax; norm_num
    rcases exists_root_Ioo_of_sign_change (by norm_num : (0 : ℝ) < 20)
      (hg_cont.mono (fun x hx => hx.1)) hg0 hg20 with ⟨A1, hA1a, hA1b, hA1r⟩
    rcases exists_root_Ioo_of_sign_change_up hthr_gt20
      (hg_cont.mono (fun x hx => le_trans (by norm_num) hx.1)) hg20 hg450 with ⟨A2, hA2a, hA2b, hA2r⟩
    rcases exists_root_Ioo_of_sign_change hlmax_gt
      (hg_cont.mono (fun x hx => le_trans (by unfold lambdaThr lambdaMax; norm_num) hx.1))
      hg450 hg500 with ⟨A3, hA3a, hA3b, hA3r⟩
    exact ⟨A1, A2, A3, hA1a, hA1b, hA2a, hA2b, hA3a, hA3b,
      sub_eq_zero.mp hA1r, sub_eq_zero.mp hA2r, sub_eq_zero.mp hA3r⟩
  · -- Part 5: Fig. 5B Bottom (J = 3, c = 5) -> DIVERGENT (all fixed points in (450, 500))
    have hcont_eta : ContinuousOn (singleExpKernel 3 (1 / 50)) (Set.Ici (1 / 500 : ℝ)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.neg.div_const (1 / 50 : ℝ)))).continuousOn
    have hbd_eta : ∀ u : ℝ, (1 / 500 : ℝ) ≤ u →
        -3 ≤ singleExpKernel 3 (1 / 50) u ∧ singleExpKernel 3 (1 / 50) u ≤ 3 := by
      intro u hu
      have h1 : Real.exp (-u / (1 / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      unfold singleExpKernel; constructor <;> nlinarith [Real.exp_pos (-u / (1 / 50))]
    have hcb := qrTransfer_continuousOn_and_bounds (c := 5) (tref := 1 / 500) (B := 3)
      (by norm_num) (by norm_num) (by norm_num) hcont_eta hbd_eta
      (singleExp_tail_props 3 (1 / 50) (1 / 500) (by norm_num)).1
    have hmono : MonotoneOn (qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50))) (Set.Ici 0) :=
      qrTransfer_monotone_of_nonneg_tail (by norm_num) (by norm_num) (by norm_num)
        hcont_eta hbd_eta (singleExp_tail_props 3 (1 / 50) (1 / 500) (by norm_num)).1
        (fun u _ => le_of_lt ((singleExp_tail_props 3 (1 / 50) u (by norm_num)).2.2.2.1 (by norm_num)))
    have hall : ∀ A0 : ℝ, 0 ≤ A0 → A0 ≤ lambdaThr (1 / 500) →
        A0 < qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A0 := by
      intro A0 hA0 hA0_le
      have hthr_eq : lambdaThr (1 / 500) = 450 := by unfold lambdaThr lambdaMax; norm_num
      rw [hthr_eq] at hA0_le
      by_cases h1 : A0 ≤ 7
      · exact lt_of_le_of_lt h1 (lt_of_lt_of_le fig5b_j3_step0 (hmono (by norm_num) hA0 hA0))
      by_cases h2 : A0 ≤ 10
      · exact lt_of_le_of_lt h2 (lt_of_lt_of_le fig5b_j3_step7 (hmono (by norm_num) hA0 (by linarith)))
      by_cases h3 : A0 ≤ 12
      · exact lt_of_le_of_lt h3 (lt_of_lt_of_le fig5b_j3_step10 (hmono (by norm_num) hA0 (by linarith)))
      by_cases h4 : A0 ≤ 14
      · exact lt_of_le_of_lt h4 (lt_of_lt_of_le fig5b_j3_step12 (hmono (by norm_num) hA0 (by linarith)))
      by_cases h5 : A0 ≤ 17
      · exact lt_of_le_of_lt h5 (lt_of_lt_of_le fig5b_j3_step14 (hmono (by norm_num) hA0 (by linarith)))
      by_cases h6 : A0 ≤ 24
      · exact lt_of_le_of_lt h6 (lt_of_lt_of_le fig5b_j3_step17 (hmono (by norm_num) hA0 (by linarith)))
      by_cases h7 : A0 ≤ 50
      · exact lt_of_le_of_lt h7 (lt_of_lt_of_le fig5b_j3_step24 (hmono (by norm_num) hA0 (by linarith)))
      · exact lt_of_le_of_lt hA0_le (lt_of_lt_of_le fig5b_j3_step50 (hmono (by norm_num) hA0 (by linarith)))
    have hex_high : ∃ Ahat : ℝ, lambdaThr (1 / 500) < Ahat ∧ Ahat < lambdaMax (1 / 500) ∧
        qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) Ahat = Ahat := by
      set g := fun A : ℝ => qrTransfer 5 (1 / 500) (singleExpKernel 3 (1 / 50)) A - A
      have hg_cont : ContinuousOn g (Set.Icc (lambdaThr (1 / 500)) (lambdaMax (1 / 500))) :=
        (hcb.1.mono (fun x hx => le_trans (by unfold lambdaThr lambdaMax; norm_num) hx.1)).sub
          continuousOn_id
      have h0 : 0 < g (lambdaThr (1 / 500)) := by
        dsimp only [g]
        linarith [hall (lambdaThr (1 / 500)) (by unfold lambdaThr lambdaMax; norm_num) (le_refl _)]
      have h1 : g (lambdaMax (1 / 500)) < 0 := by
        dsimp only [g]
        linarith [(hcb.2 (lambdaMax (1 / 500)) (by unfold lambdaMax; norm_num)).2]
      have hlt : lambdaThr (1 / 500) < lambdaMax (1 / 500) := by unfold lambdaThr lambdaMax; norm_num
      rcases exists_root_Ioo_of_sign_change hlt hg_cont h0 h1 with ⟨Ahat, hA1, hA2, hr⟩
      exact ⟨Ahat, hA1, hA2, sub_eq_zero.mp hr⟩
    refine ⟨hall, hex_high, fun Ahat hA0 hAfix => ?_⟩
    have hgt : lambdaThr (1 / 500) < Ahat := by
      by_contra hle
      have := hall Ahat hA0 (not_lt.mp hle)
      linarith
    have hlt : Ahat < lambdaMax (1 / 500) := by
      rw [← hAfix]; exact (hcb.2 Ahat hA0).2
    exact ⟨hgt, hlt⟩

/-! ## Section 3: Regular spiking limit, intermittent bursting & Eqs. (25)-(26) errata (Theorem 3) -/

private lemma geom_sum_exp (a : ℝ) (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * a)) =
      Real.exp (-a) * ((1 - Real.exp (-((K : ℝ) * a))) / (1 - Real.exp (-a))) := by
  have hq_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 1 - Real.exp (-a) ≠ 0 := by linarith
  have hsum : ∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * a)) =
      Real.exp (-a) * ∑ k ∈ Finset.range K, (Real.exp (-a)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hsum]
  have hgeom : (∑ k ∈ Finset.range K, (Real.exp (-a)) ^ k) * (1 - Real.exp (-a)) =
      1 - (Real.exp (-a)) ^ K := by
    have h := geom_sum_mul_neg (Real.exp (-a)) K
    linarith
  have hpow : (Real.exp (-a)) ^ K = Real.exp (-((K : ℝ) * a)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow] at hgeom
  congr 1
  exact (eq_div_iff hden).mpr hgeom

private lemma eq25_line3_eq_line4_single (a : ℝ) (ha : 0 < a) (K : ℕ) :
    Real.exp (-a) * ((1 - Real.exp (-((K : ℝ) * a))) / (1 - Real.exp (-a))) =
      (1 - Real.exp (-((K : ℝ) * a))) / (Real.exp a - 1) := by
  have h1 : 1 - Real.exp (-a) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
  have h2 : Real.exp a - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ha]
  have hexp : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_div_assoc, div_eq_div_iff h1 h2]
  calc
    Real.exp (-a) * (1 - Real.exp (-((K : ℝ) * a))) * (Real.exp a - 1)
        = (1 - Real.exp (-((K : ℝ) * a))) * (Real.exp (-a) * Real.exp a - Real.exp (-a)) := by ring
    _ = (1 - Real.exp (-((K : ℝ) * a))) * (1 - Real.exp (-a)) := by rw [hexp]

theorem solution_regular_spiking_bursting_and_eq25_eq26_errata :
    StatementRegularSpikingLimitBurstingAndEq25Eq26Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Regular spiking sustainability equivalence (Eqs. 21-24)
    intro c tref x S hc _ hx
    unfold regMeanISI regThresholdRHS
    have hx0 : 0 < x - tref := sub_pos.mpr hx
    have hcx : 0 < c * (x - tref) := mul_pos hc hx0
    have hce : 0 < c * Real.exp S := mul_pos hc (Real.exp_pos S)
    constructor
    · intro hle
      have hinv : (c * Real.exp S)⁻¹ ≤ x - tref := by linarith
      have h1 : (x - tref)⁻¹ ≤ c * Real.exp S := by
        simpa using (inv_le_inv₀ hx0 (inv_pos.mpr hce)).mpr hinv
      have h2 : (c * (x - tref))⁻¹ ≤ Real.exp S := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hc))
        have hL : c⁻¹ * (x - tref)⁻¹ = (c * (x - tref))⁻¹ := by rw [mul_inv, mul_comm]
        have hR : c⁻¹ * (c * Real.exp S) = Real.exp S := by field_simp [ne_of_gt hc]
        linarith
      have hlog := Real.log_le_log (inv_pos.mpr hcx) h2
      rw [Real.log_inv, Real.log_exp] at hlog
      exact hlog
    · intro hge
      have hexp := Real.exp_le_exp.mpr hge
      rw [Real.exp_neg, Real.exp_log hcx] at hexp
      have h1 : (x - tref)⁻¹ ≤ c * Real.exp S := by
        have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hc)
        have hL : c * (c * (x - tref))⁻¹ = (x - tref)⁻¹ := by
          field_simp [ne_of_gt hc, ne_of_gt hx0]
        linarith
      have h2 : (c * Real.exp S)⁻¹ ≤ x - tref := by
        simpa using (inv_le_inv₀ hce (inv_pos.mpr hx0)).mpr h1
      linarith
  · -- Part 2: Refractory-limit impossibility for bounded sums
    intro c tref M S hc _ hSbd x hx hlt
    unfold regThresholdRHS
    have hx0 : 0 < x - tref := sub_pos.mpr hx
    have hcx : c * (x - tref) < Real.exp (-M) := by
      have : x - tref < c⁻¹ * Real.exp (-M) := by linarith
      have hmul := mul_lt_mul_of_pos_left this hc
      have hR : c * (c⁻¹ * Real.exp (-M)) = Real.exp (-M) := by field_simp [ne_of_gt hc]
      linarith
    have hlog := Real.log_lt_log (mul_pos hc hx0) hcx
    rw [Real.log_exp] at hlog
    linarith [hSbd x hx]
  · -- Part 3: Exact two-exponential geometric series (Eq. 25 lines 1 = 3 = 4)
    intro Jr Ja tr ta x K htr hta hx
    have hsum : regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K =
        Jr * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * (x / tr)))) +
          Ja * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * (x / ta)))) := by
      unfold regSpikePartialSum twoExpKernel
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2 <;> (refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; ring)
    have h13 : regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K = eq25Line3Exact Jr Ja tr ta x K := by
      rw [hsum, geom_sum_exp (x / tr) (div_pos hx htr) K,
        geom_sum_exp (x / ta) (div_pos hx hta) K]
      unfold eq25Line3Exact
      have hrew : ∀ (J tau : ℝ),
          J * (Real.exp (-(x / tau)) * ((1 - Real.exp (-((K : ℝ) * (x / tau)))) / (1 - Real.exp (-(x / tau))))) =
          J * Real.exp (-x / tau) * ((1 - Real.exp (-((K : ℝ) * x) / tau)) / (1 - Real.exp (-x / tau))) := by
        intro J tau
        have e1 : -(x / tau) = -x / tau := by ring
        have e2 : -((K : ℝ) * (x / tau)) = -((K : ℝ) * x) / tau := by ring
        rw [e1, e2, mul_assoc]
      rw [hrew Jr tr, hrew Ja ta]
    have h34 : eq25Line3Exact Jr Ja tr ta x K = eq25Line4Exact Jr Ja tr ta x K := by
      unfold eq25Line3Exact eq25Line4Exact
      have hr := eq25_line3_eq_line4_single (x / tr) (div_pos hx htr) K
      have ha := eq25_line3_eq_line4_single (x / ta) (div_pos hx hta) K
      have hr' : Real.exp (-x / tr) * ((1 - Real.exp (-((K : ℝ) * x) / tr)) / (1 - Real.exp (-x / tr))) =
          (1 - Real.exp (-((K : ℝ) * x) / tr)) / (Real.exp (x / tr) - 1) := by
        simpa [neg_div, mul_div_assoc] using hr
      have ha' : Real.exp (-x / ta) * ((1 - Real.exp (-((K : ℝ) * x) / ta)) / (1 - Real.exp (-x / ta))) =
          (1 - Real.exp (-((K : ℝ) * x) / ta)) / (Real.exp (x / ta) - 1) := by
        simpa [neg_div, mul_div_assoc] using ha
      rw [mul_assoc, hr', mul_assoc, ha']
    exact ⟨h13, h34⟩
  · -- Part 4: Convergence to Eq. (26) as K -> infty
    intro Jr Ja tr ta x htr hta hx
    have hrew : (fun K : ℕ => regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K) =
        fun K : ℕ => eq25Line4Exact Jr Ja tr ta x K := by
      funext K
      have h1 : regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K =
          Jr * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * (x / tr)))) +
            Ja * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * (x / ta)))) := by
        unfold regSpikePartialSum twoExpKernel
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2 <;> (refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; ring)
      rw [h1, geom_sum_exp (x / tr) (div_pos hx htr) K,
        geom_sum_exp (x / ta) (div_pos hx hta) K,
        eq25_line3_eq_line4_single (x / tr) (div_pos hx htr) K,
        eq25_line3_eq_line4_single (x / ta) (div_pos hx hta) K]
      unfold eq25Line4Exact
      congr 2 <;> (congr 2; congr 1; ring)
    rw [hrew]
    have ht_single : ∀ tau : ℝ, 0 < tau →
        Filter.Tendsto (fun K : ℕ => Real.exp (-((K : ℝ) * x) / tau)) Filter.atTop (nhds 0) := by
      intro tau htau
      have h1 : Filter.Tendsto (fun K : ℕ => Real.exp (-(x / tau) * (K : ℝ)))
          Filter.atTop (nhds 0) :=
        (tendsto_exp_neg_mul_atTop (div_pos hx htau)).comp tendsto_natCast_atTop_atTop
      have heq : (fun K : ℕ => Real.exp (-((K : ℝ) * x) / tau)) =
          fun K : ℕ => Real.exp (-(x / tau) * (K : ℝ)) := by
        funext K; congr 1; ring
      rwa [heq]
    have hr := (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht_single tr htr)).div_const
      (Real.exp (x / tr) - 1)).const_mul Jr
    have ha := (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht_single ta hta)).div_const
      (Real.exp (x / ta) - 1)).const_mul Ja
    simpa [eq25Line4Exact, eq26LimitSum, div_eq_mul_inv] using hr.add ha
  · -- Part 5: Verbatim Erratum 1 (Eq. (25) line 2 off-by-one upper index K instead of K-1)
    intro Jr Ja tr ta x K htr hta hx
    have hsplit_sum : ∀ tau : ℝ,
        Real.exp (-x / tau) * (∑ k ∈ Finset.range (K + 1), Real.exp (-((k : ℝ) * x) / tau)) =
          (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * x) / tau)) +
            Real.exp (-(((K + 1 : ℕ) : ℝ) * x) / tau) := by
      intro tau
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Real.exp_add]; congr 1; push_cast; ring
      · rw [← Real.exp_add]; congr 1; push_cast; ring
    have hres : eq25Line2Printed Jr Ja tr ta x K -
        regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K =
        twoExpKernel Jr Ja tr ta (((K + 1 : ℕ) : ℝ) * x) := by
      unfold eq25Line2Printed regSpikePartialSum twoExpKernel
      rw [mul_assoc, hsplit_sum tr, mul_assoc, hsplit_sum ta,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hcomm : ∀ (tau : ℝ),
          ∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * x) / tau) =
          ∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * x) / tau) := fun _ => rfl
      ring
    refine ⟨hres, fun hne => ?_⟩
    have hneq1 : eq25Line2Printed Jr Ja tr ta x K ≠
        regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K := fun h => hne (by linarith)
    have h14 : regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K = eq25Line4Exact Jr Ja tr ta x K := by
      have h1 : regSpikePartialSum (twoExpKernel Jr Ja tr ta) x K =
          Jr * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * (x / tr)))) +
            Ja * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * (x / ta)))) := by
        unfold regSpikePartialSum twoExpKernel
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2 <;> (refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; ring)
      rw [h1, geom_sum_exp (x / tr) (div_pos hx htr) K,
        geom_sum_exp (x / ta) (div_pos hx hta) K,
        eq25_line3_eq_line4_single (x / tr) (div_pos hx htr) K,
        eq25_line3_eq_line4_single (x / ta) (div_pos hx hta) K]
      unfold eq25Line4Exact
      congr 2 <;> (congr 2; congr 1; ring)
    exact ⟨hneq1, by rwa [← h14]⟩
  · -- Part 6: Concrete Erratum 1 witnesses (K = 0 and Fig. 7 K = 10)
    refine ⟨?_, ?_, ?_⟩
    · unfold eq25Line4Exact; simp
    · unfold eq25Line2Printed; simp [Real.exp_pos]
    · have h14 : regSpikePartialSum (twoExpKernel 5 (-2) (1 / 50) (1 / 10)) (1 / 450) 10 =
          eq25Line4Exact 5 (-2) (1 / 50) (1 / 10) (1 / 450) 10 := by
        have h1 : regSpikePartialSum (twoExpKernel 5 (-2) (1 / 50) (1 / 10)) (1 / 450) 10 =
            5 * (∑ k ∈ Finset.range 10, Real.exp (-(((k + 1 : ℕ) : ℝ) * ((1 / 450) / (1 / 50))))) +
              (-2) * (∑ k ∈ Finset.range 10, Real.exp (-(((k + 1 : ℕ) : ℝ) * ((1 / 450) / (1 / 10))))) := by
          unfold regSpikePartialSum twoExpKernel
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2 <;> (refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; ring)
        rw [h1, geom_sum_exp ((1 / 450) / (1 / 50)) (by norm_num) 10,
          geom_sum_exp ((1 / 450) / (1 / 10)) (by norm_num) 10,
          eq25_line3_eq_line4_single ((1 / 450) / (1 / 50)) (by norm_num) 10,
          eq25_line3_eq_line4_single ((1 / 450) / (1 / 10)) (by norm_num) 10]
        unfold eq25Line4Exact
        congr 2 <;> (congr 2; congr 1; ring)
      have hsplit_sum : ∀ tau : ℝ,
          Real.exp (-(1 / 450 : ℝ) / tau) *
            (∑ k ∈ Finset.range 11, Real.exp (-((k : ℝ) * (1 / 450)) / tau)) =
            (∑ k ∈ Finset.range 10, Real.exp (-(((k + 1 : ℕ) : ℝ) * (1 / 450)) / tau)) +
              Real.exp (-(((11 : ℕ) : ℝ) * (1 / 450)) / tau) := by
        intro tau
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Real.exp_add]; congr 1; push_cast; ring
        · rw [← Real.exp_add]; congr 1; push_cast; ring
      have hdiff : eq25Line2Printed 5 (-2) (1 / 50) (1 / 10) (1 / 450) 10 -
          eq25Line4Exact 5 (-2) (1 / 50) (1 / 10) (1 / 450) 10 =
          5 * Real.exp (-(11 / 9 : ℝ)) - 2 * Real.exp (-(11 / 45 : ℝ)) := by
        rw [← h14]
        unfold eq25Line2Printed regSpikePartialSum twoExpKernel
        rw [mul_assoc, hsplit_sum (1 / 50), mul_assoc, hsplit_sum (1 / 10),
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hr : -(((11 : ℕ) : ℝ) * (1 / 450)) / (1 / 50) = -(11 / 9 : ℝ) := by norm_num
        have ha : -(((11 : ℕ) : ℝ) * (1 / 450)) / (1 / 10) = -(11 / 45 : ℝ) := by norm_num
        rw [hr, ha]; ring
      have hneg : 5 * Real.exp (-(11 / 9 : ℝ)) - 2 * Real.exp (-(11 / 45 : ℝ)) < 0 := by
        have h1 : Real.exp (-(11 / 9 : ℝ)) ≤ 3 / 10 := by
          have := exp_neg_le_inv_poly (y := 11 / 9) (by norm_num) (by norm_num : 0 < 6)
          simp [Finset.sum_range_succ, Nat.factorial] at this
          norm_num at this; linarith
        have h2 : (78 / 100 : ℝ) ≤ Real.exp (-(11 / 45 : ℝ)) := by
          have := exp_neg_ge_cubic (y := 11 / 45) (by norm_num)
          norm_num at this; linarith
        linarith
      linarith
  · -- Part 7: Exact Eq. (26) boundary line & Verbatim Erratum 2 (minimum, no maximum)
    intro c tref Jr Ja tr ta x hc htref hx htr hta
    have hxpos : 0 < x := lt_trans htref hx
    have hden_a : 0 < Real.exp (x / ta) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (div_pos hxpos hta)]
    have hiff : ∀ j : ℝ,
        regThresholdRHS c tref x ≤ eq26LimitSum Jr j tr ta x ↔
          eq26CritJa c tref Jr tr ta x ≤ j := by
      intro j
      unfold eq26LimitSum eq26CritJa
      constructor
      · intro hle
        have hsub : regThresholdRHS c tref x - Jr * (Real.exp (x / tr) - 1)⁻¹ ≤
            j * (Real.exp (x / ta) - 1)⁻¹ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hden_a)
        have hR : (Real.exp (x / ta) - 1) * (j * (Real.exp (x / ta) - 1)⁻¹) = j := by
          field_simp [ne_of_gt hden_a]
        linarith
      · intro hge
        have hmul := mul_le_mul_of_nonneg_right hge (le_of_lt (inv_pos.mpr hden_a))
        have hL : (Real.exp (x / ta) - 1) *
            (regThresholdRHS c tref x - Jr * (Real.exp (x / tr) - 1)⁻¹) *
            (Real.exp (x / ta) - 1)⁻¹ =
            regThresholdRHS c tref x - Jr * (Real.exp (x / tr) - 1)⁻¹ := by
          field_simp [ne_of_gt hden_a]
        linarith
    refine ⟨hiff Ja, ⟨(hiff _).mpr (le_refl _), fun j hj => (hiff j).mp hj⟩, ?_⟩
    rintro ⟨M, hM⟩
    let jBig := max (eq26CritJa c tref Jr tr ta x) (M + 1)
    have hjBig : eq26CritJa c tref Jr tr ta x ≤ jBig := le_max_left _ _
    have hleM := hM jBig ((hiff jBig).mpr hjBig)
    linarith [le_max_right (eq26CritJa c tref Jr tr ta x) (M + 1)]
  · -- Part 8: Intermittent bursting at Fig. 7's Jr = 8, Ja = -5/2
    have hthr_eq : regThresholdRHS 5 (1 / 500) (1 / 450) = Real.log 900 := by
      unfold regThresholdRHS
      rw [show (5 : ℝ) * (1 / 450 - 1 / 500) = (900 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hlog_lt7 : Real.log 900 < 7 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 900)]
      have h := exp_pos_ge_of_poly_split (x := 7) (by norm_num) (m := 4) (by norm_num) 6
      simp [Finset.sum_range_succ, Nat.factorial] at h
      norm_num at h; linarith
    have hlog_pos : 0 < Real.log 900 := Real.log_pos (by norm_num)
    have hS3_gt : regThresholdRHS 5 (1 / 500) (1 / 450) <
        regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) 3 := by
      rw [hthr_eq]
      unfold regSpikePartialSum twoExpKernel
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have he_r1 : (2 / 3 : ℝ) ≤ Real.exp (-(((1 : ℕ) : ℝ) * (1 / 450)) / (1 / 50)) := by
        have h := exp_neg_ge_cubic (y := 1 / 9) (by norm_num)
        rw [show -(((1 : ℕ) : ℝ) * (1 / 450)) / (1 / 50) = -(1 / 9) by norm_num]
        norm_num at h; linarith
      have he_r2 : (2 / 3 : ℝ) ≤ Real.exp (-(((2 : ℕ) : ℝ) * (1 / 450)) / (1 / 50)) := by
        have h := exp_neg_ge_cubic (y := 2 / 9) (by norm_num)
        rw [show -(((2 : ℕ) : ℝ) * (1 / 450)) / (1 / 50) = -(2 / 9) by norm_num]
        norm_num at h; linarith
      have he_r3 : (2 / 3 : ℝ) ≤ Real.exp (-(((3 : ℕ) : ℝ) * (1 / 450)) / (1 / 50)) := by
        have h := exp_neg_ge_cubic (y := 1 / 3) (by norm_num)
        rw [show -(((3 : ℕ) : ℝ) * (1 / 450)) / (1 / 50) = -(1 / 3) by norm_num]
        norm_num at h; linarith
      have ha1 : Real.exp (-(1 / 45 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have ha2 : Real.exp (-(2 / 45 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have ha3 : Real.exp (-(1 / 15 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      norm_num at he_r1 he_r2 he_r3 ⊢
      linarith
    have hSinf_lt : eq26LimitSum 8 (-5 / 2) (1 / 50) (1 / 10) (1 / 450) <
        regThresholdRHS 5 (1 / 500) (1 / 450) := by
      rw [hthr_eq]
      unfold eq26LimitSum
      rw [show (1 / 450 : ℝ) / (1 / 50) = 1 / 9 by norm_num,
          show (1 / 450 : ℝ) / (1 / 10) = 1 / 45 by norm_num]
      have hr : (1 / 9 : ℝ) < Real.exp (1 / 9) - 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 9 : ℝ) ≠ 0)]
      have ha_pos : 0 < Real.exp (1 / 45) - 1 := by
        linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 45)]
      have ha : Real.exp (1 / 45) - 1 < 1 / 40 := by
        have h := exp_pos_le_of_cubic_split (x := 1 / 45) (by norm_num) (m := 1) (by norm_num) (by norm_num)
        norm_num at h; linarith
      have hr_inv : (Real.exp (1 / 9) - 1)⁻¹ < 9 := by
        have := (inv_lt_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 9)).mpr hr
        norm_num at this; exact this
      have ha_inv : (40 : ℝ) < (Real.exp (1 / 45) - 1)⁻¹ := by
        have := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 40) ha_pos).mpr ha
        norm_num at this; exact this
      linarith
    have hev : ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
        regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) K <
          regThresholdRHS 5 (1 / 500) (1 / 450) := by
      have htend : Filter.Tendsto
          (fun K : ℕ => regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) K)
          Filter.atTop (nhds (eq26LimitSum 8 (-5 / 2) (1 / 50) (1 / 10) (1 / 450))) := by
        have hrew : (fun K : ℕ =>
            regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) K) =
            fun K : ℕ => eq25Line4Exact 8 (-5 / 2) (1 / 50) (1 / 10) (1 / 450) K := by
          funext K
          have h1 : regSpikePartialSum (twoExpKernel 8 (-5 / 2) (1 / 50) (1 / 10)) (1 / 450) K =
              8 * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * ((1 / 450) / (1 / 50))))) +
                (-5 / 2) * (∑ k ∈ Finset.range K, Real.exp (-(((k + 1 : ℕ) : ℝ) * ((1 / 450) / (1 / 10))))) := by
            unfold regSpikePartialSum twoExpKernel
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 2 <;> (refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; ring)
          rw [h1, geom_sum_exp ((1 / 450) / (1 / 50)) (by norm_num) K,
            geom_sum_exp ((1 / 450) / (1 / 10)) (by norm_num) K,
            eq25_line3_eq_line4_single ((1 / 450) / (1 / 50)) (by norm_num) K,
            eq25_line3_eq_line4_single ((1 / 450) / (1 / 10)) (by norm_num) K]
          unfold eq25Line4Exact
          congr 2 <;> (congr 2; congr 1; ring)
        rw [hrew]
        have ht_single : ∀ tau : ℝ, 0 < tau →
            Filter.Tendsto (fun K : ℕ => Real.exp (-((K : ℝ) * (1 / 450)) / tau))
              Filter.atTop (nhds 0) := by
          intro tau htau
          have h1 := (tendsto_exp_neg_mul_atTop (div_pos (by norm_num : (0 : ℝ) < 1 / 450) htau)).comp
            tendsto_natCast_atTop_atTop
          have heq : (fun K : ℕ => Real.exp (-((K : ℝ) * (1 / 450)) / tau)) =
              fun K : ℕ => Real.exp (-((1 / 450) / tau) * (K : ℝ)) := by
            funext K; congr 1; ring
          rwa [heq]
        have hr := (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht_single (1 / 50) (by norm_num))).div_const
          (Real.exp ((1 / 450) / (1 / 50)) - 1)).const_mul 8
        have ha := (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht_single (1 / 10) (by norm_num))).div_const
          (Real.exp ((1 / 450) / (1 / 10)) - 1)).const_mul (-5 / 2)
        simpa [eq25Line4Exact, eq26LimitSum, div_eq_mul_inv] using hr.add ha
      exact Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hSinf_lt))
    exact ⟨hS3_gt, hSinf_lt, hev⟩

/-! ## Section 4: Fragile divergence rate & right-censored exponential MLE audit (Theorem 4) -/

theorem solution_fragile_divergence_and_censored_mle_audit :
    StatementFragileDivergenceRateAndCensoredMLEAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Fragile regular-divergence product bounds (Eqs. 17-19)
    intro K H hH
    have hfac_nonneg : ∀ k : ℕ, 0 ≤ 1 - Real.exp (-(H k)) := fun k => by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH k))]
    have hfac_lt1 : ∀ k : ℕ, 1 - Real.exp (-(H k)) < 1 := fun k => by
      linarith [Real.exp_pos (-(H k))]
    have hprob_nonneg : 0 ≤ fragileRegProb K H :=
      Finset.prod_nonneg (fun k _ => hfac_nonneg k)
    have hprob_le1 : ∀ n : ℕ, fragileRegProb n H ≤ 1 := by
      intro n
      exact Finset.prod_le_one (fun k _ => hfac_nonneg k) (fun k _ => le_of_lt (hfac_lt1 k))
    have hmono : fragileRegProb (K + 1) H ≤ fragileRegProb K H := by
      unfold fragileRegProb
      rw [Finset.prod_range_succ]
      have h0 : 0 ≤ ∏ k ∈ Finset.range K, (1 - Real.exp (-(H k))) := hprob_nonneg
      nlinarith [h0, hfac_lt1 K]
    have hlt1 : 0 < K → fragileRegProb K H < 1 := by
      intro hK
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK) with ⟨m, rfl⟩
      unfold fragileRegProb
      rw [Finset.prod_range_succ]
      have h1 : ∏ k ∈ Finset.range m, (1 - Real.exp (-(H k))) ≤ 1 := hprob_le1 m
      have h0 : 0 ≤ ∏ k ∈ Finset.range m, (1 - Real.exp (-(H k))) :=
        Finset.prod_nonneg (fun k _ => hfac_nonneg k)
      nlinarith [hfac_nonneg m, hfac_lt1 m]
    have hpos : (∀ k : ℕ, k < K → 0 < H k) → 0 < fragileRegProb K H := by
      intro hHpos
      exact Finset.prod_pos (fun k hk => by
        have hklt := hHpos k (Finset.mem_range.mp hk)
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hklt)])
    refine ⟨hprob_nonneg, hmono, hlt1, hpos, fun A0 rdiv hA0 hHpos hrdiv => ?_⟩
    have hp : 0 < A0 * fragileRegProb K H := mul_pos hA0 (hpos hHpos)
    exact (inv_le_inv₀ (lt_of_lt_of_le hp hrdiv) hp).mpr hrdiv
  · -- Part 2: Exact Eq. (18) change-of-variables identity
    intro eta A0 t t1 _
    have hind : (fun t' : ℝ => Set.indicator (Set.Iio t1) (fun x => qrGamma eta (t - x) * A0) t') =
        fun t' : ℝ => Set.indicator (Set.Ioi (t - t1)) (fun s => qrGamma eta s * A0) (t - t') := by
      funext t'
      by_cases h : t' < t1
      · have h2 : t - t1 < t - t' := by linarith
        simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, h, h2]
      · have h2 : ¬ t - t1 < t - t' := by linarith
        simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, h, h2]
    rw [← MeasureTheory.integral_indicator measurableSet_Iio, hind,
      MeasureTheory.integral_sub_left_eq_self
        (fun s => Set.indicator (Set.Ioi (t - t1)) (fun u => qrGamma eta u * A0) s)
        MeasureTheory.volume t,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_mul_const, mul_comm]
    rfl
  · -- Part 3: Exact Eq. (27) exponential survival integral
    intro T Tdiv hTdiv
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi (t0 := T) hTdiv]
    field_simp [ne_of_gt hTdiv]
  · -- Part 4: Eqs. (28)-(32) exact MLE derivation, global optimality & rate concavity
    intro N Nc T y hNcN hT
    dsimp only
    set sumY := ∑ i : Fin (N - Nc), y i
    intro hStot
    have hk_pos : 0 < N - Nc := Nat.sub_pos_of_lt hNcN
    have hkR_pos : (0 : ℝ) < ((N - Nc : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_ne : ((N - Nc : ℕ) : ℝ) ≠ 0 := ne_of_gt hkR_pos
    set That := censoredMLEEq32 N Nc T sumY
    have hThat_pos : 0 < That := div_pos hStot hkR_pos
    have h_eq_deriv_zero : ∀ Tdiv : ℝ, 0 < Tdiv →
        censoredLogLikEq28 Nc T y Tdiv = censoredLogLikEq29 N Nc T sumY Tdiv ∧
        HasDerivAt (censoredLogLikEq29 N Nc T sumY) (censoredScoreEq30 N Nc T sumY Tdiv) Tdiv ∧
        (censoredScoreEq30 N Nc T sumY Tdiv = 0 ↔ Tdiv = That) := by
      intro Tdiv hTdiv
      have hTdiv0 : Tdiv ≠ 0 := ne_of_gt hTdiv
      have heq2829 : censoredLogLikEq28 Nc T y Tdiv = censoredLogLikEq29 N Nc T sumY Tdiv := by
        unfold censoredLogLikEq28 censoredLogLikEq29
        have hterm : ∀ i : Fin (N - Nc),
            Real.log ((1 / Tdiv) * Real.exp (-(y i) / Tdiv)) = -Real.log Tdiv - y i / Tdiv := by
          intro i
          rw [Real.log_mul (one_div_ne_zero hTdiv0) (ne_of_gt (Real.exp_pos _)),
            Real.log_div one_ne_zero hTdiv0, Real.log_one, zero_sub, Real.log_exp]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div, Real.log_exp]
        change ((N - Nc : ℕ) : ℝ) * -Real.log Tdiv - sumY / Tdiv + (Nc : ℝ) * (-T / Tdiv) =
          -(((N - Nc : ℕ) : ℝ) * Real.log Tdiv) - (Nc : ℝ) * T / Tdiv - sumY / Tdiv
        ring
      have hderiv30 : HasDerivAt (censoredLogLikEq29 N Nc T sumY)
          (censoredScoreEq30 N Nc T sumY Tdiv) Tdiv := by
        unfold censoredLogLikEq29 censoredScoreEq30
        have hd1 : HasDerivAt (fun x => -(((N - Nc : ℕ) : ℝ) * Real.log x))
            (-(((N - Nc : ℕ) : ℝ) / Tdiv)) Tdiv :=
          (((Real.hasDerivAt_log hTdiv0).const_mul ((N - Nc : ℕ) : ℝ)).fun_neg).congr_deriv (by
            field_simp [hTdiv0])
        have hd2 : HasDerivAt (fun x => (Nc : ℝ) * T / x)
            (-((Nc : ℝ) * T / Tdiv ^ 2)) Tdiv := by
          have := (hasDerivAt_inv hTdiv0).const_mul ((Nc : ℝ) * T)
          have hfn : (fun x : ℝ => (Nc : ℝ) * T * x⁻¹) = (fun x => (Nc : ℝ) * T / x) := by
            funext x; rw [div_eq_mul_inv]
          rw [hfn] at this
          exact this.congr_deriv (by ring)
        have hd3 : HasDerivAt (fun x => sumY / x) (-(sumY / Tdiv ^ 2)) Tdiv := by
          have := (hasDerivAt_inv hTdiv0).const_mul sumY
          have hfn : (fun x : ℝ => sumY * x⁻¹) = (fun x => sumY / x) := by
            funext x; rw [div_eq_mul_inv]
          rw [hfn] at this
          exact this.congr_deriv (by ring)
        exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by ring)
      have hzero_iff : censoredScoreEq30 N Nc T sumY Tdiv = 0 ↔ Tdiv = That := by
        unfold censoredScoreEq30 That censoredMLEEq32
        have hfac : -(((N - Nc : ℕ) : ℝ) / Tdiv) + (Nc : ℝ) * T / Tdiv ^ 2 + sumY / Tdiv ^ 2 =
            ((Nc : ℝ) * T + sumY - ((N - Nc : ℕ) : ℝ) * Tdiv) / Tdiv ^ 2 := by
          field_simp [hTdiv0]; ring
        rw [hfac, div_eq_zero_iff]
        have hsq : Tdiv ^ 2 ≠ 0 := pow_ne_zero 2 hTdiv0
        constructor
        · intro h
          rcases h with hnum | hden
          · have : ((N - Nc : ℕ) : ℝ) * Tdiv = (Nc : ℝ) * T + sumY := by linarith
            exact (eq_div_iff hk_ne).mpr (by linarith)
          · exact absurd hden hsq
        · intro heq
          left
          rw [heq]
          field_simp [hk_ne]; ring
      exact ⟨heq2829, hderiv30, hzero_iff⟩
    have hd2 : HasDerivAt (censoredScoreEq30 N Nc T sumY)
        (-(((N - Nc : ℕ) : ℝ) / That ^ 2)) That := by
      unfold censoredScoreEq30
      have hT0 : That ≠ 0 := ne_of_gt hThat_pos
      have hd1 : HasDerivAt (fun x => -(((N - Nc : ℕ) : ℝ) / x))
          (((N - Nc : ℕ) : ℝ) / That ^ 2) That := by
        have := ((hasDerivAt_inv hT0).const_mul ((N - Nc : ℕ) : ℝ)).fun_neg
        have hfn : (fun x : ℝ => -(((N - Nc : ℕ) : ℝ) * x⁻¹)) =
            (fun x => -(((N - Nc : ℕ) : ℝ) / x)) := by funext x; rw [div_eq_mul_inv]
        rw [hfn] at this
        exact this.congr_deriv (by ring)
      have hd_inv2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-2 / That ^ 3) That := by
        have := (hasDerivAt_pow 2 That).inv (pow_ne_zero 2 hT0)
        exact this.congr_deriv (by field_simp [hT0]; ring)
      have hd2a : HasDerivAt (fun x => (Nc : ℝ) * T / x ^ 2)
          ((Nc : ℝ) * T * (-2 / That ^ 3)) That := by
        have := hd_inv2.const_mul ((Nc : ℝ) * T)
        have hfn : (fun x : ℝ => (Nc : ℝ) * T * (x ^ 2)⁻¹) = (fun x => (Nc : ℝ) * T / x ^ 2) := by
          funext x; rw [div_eq_mul_inv]
        rwa [hfn] at this
      have hd2b : HasDerivAt (fun x => sumY / x ^ 2) (sumY * (-2 / That ^ 3)) That := by
        have := hd_inv2.const_mul sumY
        have hfn : (fun x : ℝ => sumY * (x ^ 2)⁻¹) = (fun x => sumY / x ^ 2) := by
          funext x; rw [div_eq_mul_inv]
        rwa [hfn] at this
      have hStot_eq : (Nc : ℝ) * T + sumY = ((N - Nc : ℕ) : ℝ) * That := by
        unfold That censoredMLEEq32; field_simp [hk_ne]
      exact ((hd1.fun_add hd2a).fun_add hd2b).congr_deriv (by
        field_simp [hT0]
        nlinarith [hStot_eq])
    have hmax : ∀ Tdiv : ℝ, 0 < Tdiv → Tdiv ≠ That →
        censoredLogLikEq29 N Nc T sumY Tdiv < censoredLogLikEq29 N Nc T sumY That := by
      intro Tdiv hTdiv hne
      unfold censoredLogLikEq29
      have hStot_eq : (Nc : ℝ) * T + sumY = ((N - Nc : ℕ) : ℝ) * That := by
        unfold That censoredMLEEq32; field_simp [hk_ne]
      have hdiff :
          (-(((N - Nc : ℕ) : ℝ) * Real.log That) - (Nc : ℝ) * T / That - sumY / That) -
          (-(((N - Nc : ℕ) : ℝ) * Real.log Tdiv) - (Nc : ℝ) * T / Tdiv - sumY / Tdiv) =
          ((N - Nc : ℕ) : ℝ) * ((That / Tdiv - 1) - Real.log (That / Tdiv)) := by
        have hlog : Real.log (That / Tdiv) = Real.log That - Real.log Tdiv :=
          Real.log_div (ne_of_gt hThat_pos) (ne_of_gt hTdiv)
        rw [hlog]
        have h1 : (Nc : ℝ) * T / That + sumY / That = ((N - Nc : ℕ) : ℝ) := by
          rw [← add_div, hStot_eq]; field_simp [ne_of_gt hThat_pos]
        have h2 : (Nc : ℝ) * T / Tdiv + sumY / Tdiv = ((N - Nc : ℕ) : ℝ) * (That / Tdiv) := by
          rw [← add_div, hStot_eq]; ring
        linarith
      have hratio_pos : 0 < That / Tdiv := div_pos hThat_pos hTdiv
      have hratio_ne : That / Tdiv ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq (ne_of_gt hTdiv)).mp h1).symm
      have hgibbs : 0 < (That / Tdiv - 1) - Real.log (That / Tdiv) := by
        have hlt := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
        linarith
      have hpos : 0 < ((N - Nc : ℕ) : ℝ) * ((That / Tdiv - 1) - Real.log (That / Tdiv)) :=
        mul_pos hkR_pos hgibbs
      linarith
    have hconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
        (fun r : ℝ => censoredLogLikEq29 N Nc T sumY r⁻¹) := by
      refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have hlog := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
      have hval : ∀ r : ℝ, censoredLogLikEq29 N Nc T sumY r⁻¹ =
          ((N - Nc : ℕ) : ℝ) * Real.log r - ((Nc : ℝ) * T + sumY) * r := by
        intro r
        unfold censoredLogLikEq29
        rw [Real.log_inv, div_inv_eq_mul, div_inv_eq_mul]; ring
      simp only [smul_eq_mul] at hlog ⊢
      rw [hval x, hval y, hval (a * x + b * y)]
      have hmul : ((N - Nc : ℕ) : ℝ) * (a * Real.log x + b * Real.log y) <
          ((N - Nc : ℕ) : ℝ) * Real.log (a * x + b * y) := mul_lt_mul_of_pos_left hlog hkR_pos
      nlinarith
    exact ⟨hThat_pos, h_eq_deriv_zero, hd2, hmax, hconc⟩
  · -- Part 5: General discrete forbidden gap (N*T/2, (N-1)*T) of Eq. (32)
    intro N Nc T y hN3 hNcN hT hy
    dsimp only
    set sumY := ∑ i : Fin (N - Nc), y i
    have hsum_lo : 0 ≤ sumY := Finset.sum_nonneg (fun i _ => (hy i).1)
    have hsum_hi : sumY ≤ ((N - Nc : ℕ) : ℝ) * T := by
      calc
        sumY ≤ ∑ _i : Fin (N - Nc), T := Finset.sum_le_sum (fun i _ => (hy i).2)
        _ = ((N - Nc : ℕ) : ℝ) * T := by simp
    have hcast_add : (Nc : ℝ) + ((N - Nc : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (le_of_lt hNcN)
    have hk1 : N - Nc = 1 →
        ((N - 1 : ℕ) : ℝ) * T ≤ censoredMLEEq32 N Nc T sumY ∧
        censoredMLEEq32 N Nc T sumY ≤ (N : ℝ) * T := by
      intro h1
      have hNc_eq : Nc = N - 1 := by omega
      unfold censoredMLEEq32
      rw [h1]
      simp only [Nat.cast_one, div_one, hNc_eq]
      have hsum_hi' : sumY ≤ T := by simpa [h1] using hsum_hi
      have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have h1N : 1 ≤ N := by omega
        exact_mod_cast Nat.sub_add_cancel h1N
      constructor <;> nlinarith
    have hk2 : 2 ≤ N - Nc → censoredMLEEq32 N Nc T sumY ≤ (N : ℝ) * T / 2 := by
      intro h2
      unfold censoredMLEEq32
      have hk_pos : (0 : ℝ) < ((N - Nc : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_ge2 : (2 : ℝ) ≤ ((N - Nc : ℕ) : ℝ) := by exact_mod_cast h2
      have hnum : (Nc : ℝ) * T + sumY ≤ (N : ℝ) * T := by nlinarith [hsum_hi, hcast_add]
      calc
        ((Nc : ℝ) * T + sumY) / ((N - Nc : ℕ) : ℝ)
            ≤ ((N : ℝ) * T) / ((N - Nc : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hk_pos)
        _ ≤ ((N : ℝ) * T) / 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (le_of_lt hT))
            (by norm_num) hk_ge2
    refine ⟨hk1, hk2, fun ⟨hgt, hlt⟩ => ?_⟩
    by_cases h1 : N - Nc = 1
    · linarith [(hk1 h1).1]
    · have h2 : 2 ≤ N - Nc := by omega
      linarith [hk2 h2]
  · -- Part 6: Concrete Erratum 3 refutation at N = 48, T = 1000 s (45000 s unattainable)
    intro Nc y hNc hy
    have hsum_lo : 0 ≤ ∑ i : Fin (48 - Nc), y i := Finset.sum_nonneg (fun i _ => (hy i).1)
    have hsum_hi : ∑ i : Fin (48 - Nc), y i ≤ ((48 - Nc : ℕ) : ℝ) * 1000 := by
      calc
        ∑ i : Fin (48 - Nc), y i ≤ ∑ _i : Fin (48 - Nc), (1000 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hy i).2)
        _ = ((48 - Nc : ℕ) : ℝ) * 1000 := by simp
    have hcast_add : (Nc : ℝ) + ((48 - Nc : ℕ) : ℝ) = 48 := by
      exact_mod_cast Nat.add_sub_of_le (le_of_lt hNc)
    by_cases h1 : 48 - Nc = 1
    · have hNc47 : Nc = 47 := by omega
      have hden1 : ((48 - Nc : ℕ) : ℝ) = 1 := by exact_mod_cast h1
      have hNcR : (Nc : ℝ) = 47 := by exact_mod_cast hNc47
      unfold censoredMLEEq32
      rw [hden1, hNcR]; norm_num; linarith
    · have h2 : 2 ≤ 48 - Nc := by omega
      have hk_pos : (0 : ℝ) < ((48 - Nc : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_ge2 : (2 : ℝ) ≤ ((48 - Nc : ℕ) : ℝ) := by exact_mod_cast h2
      have hle : censoredMLEEq32 48 Nc 1000 (∑ i : Fin (48 - Nc), y i) ≤ 24000 := by
        unfold censoredMLEEq32
        have hnum : (Nc : ℝ) * 1000 + ∑ i : Fin (48 - Nc), y i ≤ 48000 := by
          nlinarith [hsum_hi, hcast_add]
        calc
          ((Nc : ℝ) * 1000 + ∑ i : Fin (48 - Nc), y i) / ((48 - Nc : ℕ) : ℝ)
              ≤ 48000 / ((48 - Nc : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hk_pos)
          _ ≤ 48000 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk_ge2
          _ = 24000 := by norm_num
      linarith

/-! ## Section 5: Discrete-time PP-GLM strict convexity, calibration & stabilization (Theorem 5) -/

private lemma ppGlmRegCost_explicit {M p : ℕ} (dt alpha : ℝ) (hdt : 0 < dt)
    (n : Fin M → ℝ) (X : Fin M → Fin p → ℝ) (I0 : ℝ) (beta : Fin p → ℝ) :
    ppGlmRegCostEq34 dt alpha n X I0 beta =
      (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt -
        n i * (ppGlmLinearPred (X i) I0 beta + Real.log dt))) +
        alpha * ∑ j : Fin p, (beta j) ^ 2 := by
  unfold ppGlmRegCostEq34 ppGlmLogLikEq33
  rw [← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hdt), Real.log_exp]
  ring

theorem solution_regularized_pp_glm_convexity_and_stabilization :
    StatementRegularizedPPGLMCostConvexityAndStabilization := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Global strict convexity and uniqueness of minimizer for Eq. (34)
    intro M p dt alpha n X hM hdt halpha
    have hstrict : ∀ (I1 I2 : ℝ) (b1 b2 : Fin p → ℝ) (t : ℝ),
        0 < t → t < 1 → (I1 ≠ I2 ∨ b1 ≠ b2) →
        ppGlmRegCostEq34 dt alpha n X ((1 - t) * I1 + t * I2)
          (fun j => (1 - t) * b1 j + t * b2 j) <
          (1 - t) * ppGlmRegCostEq34 dt alpha n X I1 b1 +
            t * ppGlmRegCostEq34 dt alpha n X I2 b2 := by
      intro I1 I2 b1 b2 t ht0 ht1 hne
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      rw [ppGlmRegCost_explicit dt alpha hdt, ppGlmRegCost_explicit dt alpha hdt,
        ppGlmRegCost_explicit dt alpha hdt]
      have hlin : ∀ i : Fin M,
          ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b2 j) =
            (1 - t) * ppGlmLinearPred (X i) I1 b1 + t * ppGlmLinearPred (X i) I2 b2 := by
        intro i
        unfold ppGlmLinearPred
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      have hexp_le : ∀ i : Fin M,
          Real.exp (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b2 j)) ≤
            (1 - t) * Real.exp (ppGlmLinearPred (X i) I1 b1) +
              t * Real.exp (ppGlmLinearPred (X i) I2 b2) := by
        intro i
        rw [hlin i]
        simpa [smul_eq_mul] using
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (le_of_lt h1mt) (le_of_lt ht0) (by ring)
      have hsq_gap : ∀ j : Fin p,
          ((1 - t) * (b1 j) ^ 2 + t * (b2 j) ^ 2) - ((1 - t) * b1 j + t * b2 j) ^ 2 =
            t * (1 - t) * (b1 j - b2 j) ^ 2 := fun j => by ring
      have hsq_le : ∀ j : Fin p,
          ((1 - t) * b1 j + t * b2 j) ^ 2 ≤ (1 - t) * (b1 j) ^ 2 + t * (b2 j) ^ 2 := fun j => by
        linarith [hsq_gap j, mul_nonneg (mul_nonneg (le_of_lt ht0) (le_of_lt h1mt))
          (sq_nonneg (b1 j - b2 j))]
      have hpen_le : alpha * (∑ j : Fin p, ((1 - t) * b1 j + t * b2 j) ^ 2) ≤
          (1 - t) * (alpha * ∑ j : Fin p, (b1 j) ^ 2) +
            t * (alpha * ∑ j : Fin p, (b2 j) ^ 2) := by
        have hsum : ∑ j : Fin p, ((1 - t) * b1 j + t * b2 j) ^ 2 ≤
            (1 - t) * (∑ j : Fin p, (b1 j) ^ 2) + t * (∑ j : Fin p, (b2 j) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun j _ => hsq_le j)
        nlinarith
      have hbin_le : ∀ i : Fin M,
          (Real.exp (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b2 j)) * dt -
            n i * (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b2 j) + Real.log dt)) ≤
          (1 - t) * (Real.exp (ppGlmLinearPred (X i) I1 b1) * dt -
            n i * (ppGlmLinearPred (X i) I1 b1 + Real.log dt)) +
          t * (Real.exp (ppGlmLinearPred (X i) I2 b2) * dt -
            n i * (ppGlmLinearPred (X i) I2 b2 + Real.log dt)) := by
        intro i
        have h1 := hexp_le i
        have h2 := hlin i
        rw [h2] at h1 ⊢
        nlinarith
      have hbins_le :
          (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2)
              (fun j => (1 - t) * b1 j + t * b2 j)) * dt -
            n i * (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2)
              (fun j => (1 - t) * b1 j + t * b2 j) + Real.log dt))) ≤
          (1 - t) * (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I1 b1) * dt -
            n i * (ppGlmLinearPred (X i) I1 b1 + Real.log dt))) +
          t * (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I2 b2) * dt -
            n i * (ppGlmLinearPred (X i) I2 b2 + Real.log dt))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun i _ => hbin_le i)
      by_cases hb : b1 = b2
      · subst hb
        have hI : I1 ≠ I2 := hne.resolve_right (fun h => h rfl)
        let i0 : Fin M := ⟨0, hM⟩
        have hne_eta : ppGlmLinearPred (X i0) I1 b1 ≠ ppGlmLinearPred (X i0) I2 b1 := by
          unfold ppGlmLinearPred; intro h; exact hI (by linarith)
        have hstrict_i0 :
            Real.exp (ppGlmLinearPred (X i0) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b1 j)) <
              (1 - t) * Real.exp (ppGlmLinearPred (X i0) I1 b1) +
                t * Real.exp (ppGlmLinearPred (X i0) I2 b1) := by
          rw [hlin i0]
          simpa [smul_eq_mul] using
            strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne_eta h1mt ht0 (by ring)
        have hbin_lt :
            (Real.exp (ppGlmLinearPred (X i0) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b1 j)) * dt -
              n i0 * (ppGlmLinearPred (X i0) ((1 - t) * I1 + t * I2) (fun j => (1 - t) * b1 j + t * b1 j) + Real.log dt)) <
            (1 - t) * (Real.exp (ppGlmLinearPred (X i0) I1 b1) * dt -
              n i0 * (ppGlmLinearPred (X i0) I1 b1 + Real.log dt)) +
            t * (Real.exp (ppGlmLinearPred (X i0) I2 b1) * dt -
              n i0 * (ppGlmLinearPred (X i0) I2 b1 + Real.log dt)) := by
          have h2 := hlin i0
          rw [h2] at hstrict_i0 ⊢
          nlinarith
        have hbins_lt :
            (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2)
                (fun j => (1 - t) * b1 j + t * b1 j)) * dt -
              n i * (ppGlmLinearPred (X i) ((1 - t) * I1 + t * I2)
                (fun j => (1 - t) * b1 j + t * b1 j) + Real.log dt))) <
            (1 - t) * (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I1 b1) * dt -
              n i * (ppGlmLinearPred (X i) I1 b1 + Real.log dt))) +
            t * (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I2 b1) * dt -
              n i * (ppGlmLinearPred (X i) I2 b1 + Real.log dt))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_lt_sum (fun i _ => hbin_le i) ⟨i0, Finset.mem_univ i0, hbin_lt⟩
        linarith
      · have hex_j : ∃ j : Fin p, b1 j ≠ b2 j := by
          by_contra hall
          push Not at hall
          exact hb (funext hall)
        rcases hex_j with ⟨j0, hj0⟩
        have hsq_lt : ((1 - t) * b1 j0 + t * b2 j0) ^ 2 <
            (1 - t) * (b1 j0) ^ 2 + t * (b2 j0) ^ 2 := by
          have hpos : 0 < t * (1 - t) * (b1 j0 - b2 j0) ^ 2 :=
            mul_pos (mul_pos ht0 h1mt) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj0))
          linarith [hsq_gap j0]
        have hsum_lt : ∑ j : Fin p, ((1 - t) * b1 j + t * b2 j) ^ 2 <
            (1 - t) * (∑ j : Fin p, (b1 j) ^ 2) + t * (∑ j : Fin p, (b2 j) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_lt_sum (fun j _ => hsq_le j) ⟨j0, Finset.mem_univ j0, hsq_lt⟩
        have hpen_lt : alpha * (∑ j : Fin p, ((1 - t) * b1 j + t * b2 j) ^ 2) <
            (1 - t) * (alpha * ∑ j : Fin p, (b1 j) ^ 2) +
              t * (alpha * ∑ j : Fin p, (b2 j) ^ 2) := by
          nlinarith
        linarith
    refine ⟨hstrict, fun I1 I2 b1 b2 hmin1 hmin2 => ?_⟩
    by_contra hne
    have hne' : I1 ≠ I2 ∨ b1 ≠ b2 := by
      by_cases hI : I1 = I2
      · right; intro hb; exact hne ⟨hI, hb⟩
      · left; exact hI
    have hlt := hstrict I1 I2 b1 b2 (1 / 2) (by norm_num) (by norm_num) hne'
    have hle1 := hmin1 ((1 - 1 / 2) * I1 + (1 / 2) * I2) (fun j => (1 - 1 / 2) * b1 j + (1 / 2) * b2 j)
    have heq12 : ppGlmRegCostEq34 dt alpha n X I1 b1 = ppGlmRegCostEq34 dt alpha n X I2 b2 :=
      le_antisymm (hmin1 I2 b2) (hmin2 I1 b1)
    linarith
  · -- Part 2: Exact partial derivatives & mean-rate calibration at stationary points
    intro M p dt alpha n X I0 beta hdt
    have hd_I0 : HasDerivAt (fun I : ℝ => ppGlmRegCostEq34 dt alpha n X I beta)
        (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i)) I0 := by
      have hfn : (fun I : ℝ => ppGlmRegCostEq34 dt alpha n X I beta) =
          fun I : ℝ => (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I beta) * dt -
            n i * (ppGlmLinearPred (X i) I beta + Real.log dt))) +
            alpha * ∑ j : Fin p, (beta j) ^ 2 := by
        funext I; exact ppGlmRegCost_explicit dt alpha hdt n X I beta
      rw [hfn]
      have hd_term : ∀ i : Fin M,
          HasDerivAt (fun I : ℝ => Real.exp (ppGlmLinearPred (X i) I beta) * dt -
              n i * (ppGlmLinearPred (X i) I beta + Real.log dt))
            (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i) I0 := by
        intro i
        have hlin : HasDerivAt (fun I : ℝ => ppGlmLinearPred (X i) I beta) 1 I0 := by
          unfold ppGlmLinearPred
          exact ((hasDerivAt_id' I0).add_const _).congr_deriv (by ring)
        have hd1 := ((Real.hasDerivAt_exp _).comp I0 hlin).mul_const dt
        have hd2 := (hlin.add_const (Real.log dt)).const_mul (n i)
        exact (hd1.fun_sub hd2).congr_deriv (by ring)
      have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd_term i)
      simpa using hd_sum.add_const (alpha * ∑ j : Fin p, (beta j) ^ 2)
    have hcalib : (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i)) = 0 ↔
        ∑ i : Fin M, Real.exp (ppGlmLinearPred (X i) I0 beta) * dt = ∑ i : Fin M, n i := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
    have hd_beta : ∀ j : Fin p,
        HasDerivAt (fun v : ℝ => ppGlmRegCostEq34 dt alpha n X I0 (Function.update beta j v))
          ((∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i) * X i j) +
            2 * alpha * beta j) (beta j) := by
      intro j
      have hfn : (fun v : ℝ => ppGlmRegCostEq34 dt alpha n X I0 (Function.update beta j v)) =
          fun v : ℝ => (∑ i : Fin M, (Real.exp (ppGlmLinearPred (X i) I0 (Function.update beta j v)) * dt -
            n i * (ppGlmLinearPred (X i) I0 (Function.update beta j v) + Real.log dt))) +
            alpha * ∑ l : Fin p, (Function.update beta j v l) ^ 2 := by
        funext v; exact ppGlmRegCost_explicit dt alpha hdt n X I0 (Function.update beta j v)
      rw [hfn]
      have hupd_self : Function.update beta j (beta j) = beta := Function.update_eq_self j beta
      have hd_lin : ∀ i : Fin M,
          HasDerivAt (fun v : ℝ => ppGlmLinearPred (X i) I0 (Function.update beta j v))
            (X i j) (beta j) := by
        intro i
        have hlin_fn : (fun v : ℝ => ppGlmLinearPred (X i) I0 (Function.update beta j v)) =
            fun v : ℝ => (I0 + ∑ l ∈ Finset.univ.erase j, beta l * X i l) + v * X i j := by
          funext v
          unfold ppGlmLinearPred
          rw [← Finset.add_sum_erase Finset.univ (fun l => Function.update beta j v l * X i l)
            (Finset.mem_univ j)]
          have hsum_er : ∑ l ∈ Finset.univ.erase j, Function.update beta j v l * X i l =
              ∑ l ∈ Finset.univ.erase j, beta l * X i l :=
            Finset.sum_congr rfl (fun l hl => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
          rw [hsum_er, Function.update_self]; ring
        rw [hlin_fn]
        exact (((hasDerivAt_id' (beta j)).mul_const (X i j)).const_add _).congr_deriv (by ring)
      have hd_term : ∀ i : Fin M,
          HasDerivAt (fun v : ℝ => Real.exp (ppGlmLinearPred (X i) I0 (Function.update beta j v)) * dt -
              n i * (ppGlmLinearPred (X i) I0 (Function.update beta j v) + Real.log dt))
            ((Real.exp (ppGlmLinearPred (X i) I0 beta) * dt - n i) * X i j) (beta j) := by
        intro i
        have hl := hd_lin i
        have hd1 := ((Real.hasDerivAt_exp _).comp (beta j) hl).mul_const dt
        have hd2 := (hl.add_const (Real.log dt)).const_mul (n i)
        have hd := hd1.fun_sub hd2
        rw [hupd_self] at hd
        exact hd.congr_deriv (by ring)
      have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd_term i)
      have hd_pen : HasDerivAt
          (fun v : ℝ => alpha * ∑ l : Fin p, (Function.update beta j v l) ^ 2)
          (2 * alpha * beta j) (beta j) := by
        have hpen_fn : (fun v : ℝ => alpha * ∑ l : Fin p, (Function.update beta j v l) ^ 2) =
            fun v : ℝ => alpha * ((∑ l ∈ Finset.univ.erase j, (beta l) ^ 2) + v ^ 2) := by
          funext v
          congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun l => (Function.update beta j v l) ^ 2)
            (Finset.mem_univ j)]
          have hsum_er : ∑ l ∈ Finset.univ.erase j, (Function.update beta j v l) ^ 2 =
              ∑ l ∈ Finset.univ.erase j, (beta l) ^ 2 :=
            Finset.sum_congr rfl (fun l hl => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
          rw [hsum_er, Function.update_self]; ring
        rw [hpen_fn]
        exact (((hasDerivAt_pow 2 (beta j)).const_add _).const_mul alpha).congr_deriv (by
          norm_num; ring)
      exact hd_sum.fun_add hd_pen
    exact ⟨hd_I0, hcalib, hd_beta⟩
  · -- Part 3: Zero-spike non-existence boundary (unpenalized I_0)
    intro M p dt alpha X hM hdt halpha
    refine ⟨fun I0 beta => ?_, fun eps heps => ?_⟩
    · rw [ppGlmRegCost_explicit dt alpha hdt]
      simp only [zero_mul, sub_zero]
      have hpos : 0 < ∑ i : Fin M, Real.exp (ppGlmLinearPred (X i) I0 beta) * dt :=
        Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) hdt)
          ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      have hpen : 0 ≤ alpha * ∑ j : Fin p, (beta j) ^ 2 :=
        mul_nonneg (le_of_lt halpha) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
      linarith
    · let c_const : ℝ := (M : ℝ) * dt
      have hc_pos : 0 < c_const := mul_pos (Nat.cast_pos.mpr hM) hdt
      refine ⟨Real.log (eps / (2 * c_const)), ?_⟩
      rw [ppGlmRegCost_explicit dt alpha hdt]
      simp only [ppGlmLinearPred, zero_mul, Finset.sum_const_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.exp_log (div_pos heps (mul_pos (by norm_num) hc_pos))]
      have : (M : ℝ) * (eps / (2 * c_const) * dt) = eps / 2 := by
        dsimp only [c_const]; field_simp [ne_of_gt hc_pos]
      linarith
  · -- Part 4: Positive-spike coercivity of Eq. (34)
    intro M p dt alpha n X hM hdt halpha hn hNpos K
    set Ntot := ∑ i : Fin M, n i
    set Xmax : ℝ := 1 + ∑ i : Fin M, ∑ j : Fin p, |X i j|
    have hXmax_ge1 : 1 ≤ Xmax := by
      have : 0 ≤ ∑ i : Fin M, ∑ j : Fin p, |X i j| :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
      linarith
    have hXmax_pos : 0 < Xmax := by linarith
    have hX_le : ∀ (i : Fin M) (j : Fin p), |X i j| ≤ Xmax := by
      intro i j
      have h1 : |X i j| ≤ ∑ l : Fin p, |X i l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (X i l)) (Finset.mem_univ j)
      have h2 : ∑ l : Fin p, |X i l| ≤ ∑ k : Fin M, ∑ l : Fin p, |X k l| :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (X k l)))
          (Finset.mem_univ i)
      linarith
    set p' : ℝ := max (p : ℝ) 1
    have hp'_pos : 0 < p' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hp'_ge : (p : ℝ) ≤ p' := le_max_left _ _
    have hpen_lb : ∀ beta : Fin p → ℝ,
        (alpha / p') * (∑ j : Fin p, |beta j|) ^ 2 ≤ alpha * ∑ j : Fin p, (beta j) ^ 2 := by
      intro beta
      have hcs : (∑ j : Fin p, |beta j|) ^ 2 ≤ (p : ℝ) * ∑ j : Fin p, (beta j) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin p => |beta j|)
        simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
        exact h
      have h1 : (∑ j : Fin p, |beta j|) ^ 2 ≤ p' * ∑ j : Fin p, (beta j) ^ 2 :=
        le_trans hcs (mul_le_mul_of_nonneg_right hp'_ge (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      have hdiv : (∑ j : Fin p, |beta j|) ^ 2 / p' ≤ ∑ j : Fin p, (beta j) ^ 2 :=
        (div_le_iff₀ hp'_pos).mpr (by linarith)
      have heq : (alpha / p') * (∑ j : Fin p, |beta j|) ^ 2 =
          alpha * ((∑ j : Fin p, |beta j|) ^ 2 / p') := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdiv (le_of_lt halpha)
    -- Separated lower bound: C(I0, beta) >= F1(u) + F2(S) - Ntot * log dt
    -- where u = I0 - Xmax * S, S = sum |beta j|,
    -- F1(u) = dt * exp u - Ntot * u, F2(S) = (alpha / p') * S^2 - 2 * Ntot * Xmax * S
    have hsep : ∀ (I0 : ℝ) (beta : Fin p → ℝ),
        let S := ∑ j : Fin p, |beta j|
        let u := I0 - Xmax * S
        (dt * Real.exp u - Ntot * u) +
          ((alpha / p') * S ^ 2 - 2 * Ntot * Xmax * S) - Ntot * Real.log dt ≤
        ppGlmRegCostEq34 dt alpha n X I0 beta := by
      intro I0 beta
      dsimp only
      set S := ∑ j : Fin p, |beta j|
      set u := I0 - Xmax * S
      rw [ppGlmRegCost_explicit dt alpha hdt]
      have hpred_bd : ∀ i : Fin M, u ≤ ppGlmLinearPred (X i) I0 beta ∧
          ppGlmLinearPred (X i) I0 beta ≤ u + 2 * Xmax * S := by
        intro i
        have habs : |∑ j : Fin p, beta j * X i j| ≤ Xmax * S := by
          calc
            |∑ j : Fin p, beta j * X i j|
                ≤ ∑ j : Fin p, |beta j * X i j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin p, |beta j| * |X i j| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin p, |beta j| * Xmax :=
              Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hX_le i j) (abs_nonneg _))
            _ = Xmax * S := by rw [← Finset.sum_mul, mul_comm]
        have hpair := abs_le.mp habs
        unfold ppGlmLinearPred
        constructor <;> linarith
      have hexp_sum : dt * Real.exp u ≤
          ∑ i : Fin M, Real.exp (ppGlmLinearPred (X i) I0 beta) * dt := by
        let i0 : Fin M := ⟨0, hM⟩
        have h1 : Real.exp (ppGlmLinearPred (X i0) I0 beta) * dt ≤
            ∑ i : Fin M, Real.exp (ppGlmLinearPred (X i) I0 beta) * dt :=
          Finset.single_le_sum
            (f := fun i : Fin M => Real.exp (ppGlmLinearPred (X i) I0 beta) * dt)
            (fun i _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hdt))
            (Finset.mem_univ i0)
        have h2 : dt * Real.exp u ≤ Real.exp (ppGlmLinearPred (X i0) I0 beta) * dt := by
          have := Real.exp_le_exp.mpr (hpred_bd i0).1
          nlinarith
        linarith
      have hlin_sum : ∑ i : Fin M, n i * (ppGlmLinearPred (X i) I0 beta + Real.log dt) ≤
          Ntot * (u + 2 * Xmax * S + Real.log dt) := by
        calc
          ∑ i : Fin M, n i * (ppGlmLinearPred (X i) I0 beta + Real.log dt)
              ≤ ∑ i : Fin M, n i * (u + 2 * Xmax * S + Real.log dt) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by linarith [(hpred_bd i).2]) (hn i))
          _ = Ntot * (u + 2 * Xmax * S + Real.log dt) := by rw [← Finset.sum_mul]
      rw [Finset.sum_sub_distrib]
      linarith [hpen_lb beta]
    -- Global lower bounds on F1(u) and F2(S)
    set B1 : ℝ := Ntot ^ 2 / (2 * dt)
    set B2 : ℝ := p' * Ntot ^ 2 * Xmax ^ 2 / alpha
    have hB1_nonneg : 0 ≤ B1 := div_nonneg (sq_nonneg Ntot) (by linarith)
    have hB2_nonneg : 0 ≤ B2 :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hp'_pos) (sq_nonneg Ntot)) (sq_nonneg Xmax))
        (le_of_lt halpha)
    have hF1_glb : ∀ u : ℝ, -B1 ≤ dt * Real.exp u - Ntot * u := by
      intro u
      rcases le_total u 0 with hu | hu
      · have h1 : 0 ≤ dt * Real.exp u := mul_nonneg (le_of_lt hdt) (le_of_lt (Real.exp_pos u))
        have h2 : 0 ≤ -Ntot * u := by nlinarith
        have hB1 : 0 ≤ B1 := div_nonneg (sq_nonneg Ntot) (by linarith)
        linarith
      · have hquad : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
          have h := Real.sum_le_exp_of_nonneg hu 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        have hsq : 0 ≤ (dt * u - Ntot) ^ 2 / (2 * dt) := div_nonneg (sq_nonneg _) (by linarith)
        have hid : dt * (u ^ 2 / 2) - Ntot * u + B1 = (dt * u - Ntot) ^ 2 / (2 * dt) := by
          dsimp only [B1]; field_simp [ne_of_gt hdt]; ring
        nlinarith
    have hF2_glb : ∀ S : ℝ, -B2 ≤ (alpha / p') * S ^ 2 - 2 * Ntot * Xmax * S := by
      intro S
      have hsq : 0 ≤ (alpha * S - p' * Ntot * Xmax) ^ 2 / (alpha * p') :=
        div_nonneg (sq_nonneg _) (mul_pos halpha hp'_pos |> le_of_lt)
      have hid : (alpha / p') * S ^ 2 - 2 * Ntot * Xmax * S + B2 =
          (alpha * S - p' * Ntot * Xmax) ^ 2 / (alpha * p') := by
        dsimp only [B2]; field_simp [ne_of_gt halpha, ne_of_gt hp'_pos]; ring
      linarith
    -- Thresholds for |u| >= U0 and S >= S0
    set M_req : ℝ := max 1 (K + Ntot * Real.log dt + B1 + B2)
    have hM_req : 1 ≤ M_req := le_max_left _ _
    set U0 : ℝ := max (M_req / Ntot) ((2 * Ntot + 2 * M_req) / dt + 1)
    set S0 : ℝ := p' * (2 * Ntot * Xmax + M_req) / alpha + 1
    have hU0_pos : 0 < U0 := lt_of_lt_of_le (div_pos (by linarith) hNpos) (le_max_left _ _)
    have hS0_pos : 0 < S0 := by
      have : 0 ≤ p' * (2 * Ntot * Xmax + M_req) / alpha :=
        div_nonneg (mul_nonneg (le_of_lt hp'_pos) (by nlinarith)) (le_of_lt halpha)
      linarith
    refine ⟨U0 + (Xmax + 1) * S0, by nlinarith, fun I0 beta hR => ?_⟩
    set S := ∑ j : Fin p, |beta j|
    set u := I0 - Xmax * S
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    have htri : |I0| + S ≤ |u| + (Xmax + 1) * S := by
      have h1 : |I0| ≤ |u| + Xmax * S := by
        have heq : I0 = u + Xmax * S := by ring
        calc
          |I0| = |u + Xmax * S| := by rw [heq]
          _ ≤ |u| + |Xmax * S| := abs_add_le _ _
          _ = |u| + Xmax * S := by rw [abs_of_nonneg (mul_nonneg (le_of_lt hXmax_pos) hS_nonneg)]
      linarith
    have hcases : U0 ≤ |u| ∨ S0 ≤ S := by
      by_contra hboth
      push Not at hboth
      nlinarith
    have hsep_inst :
        (dt * Real.exp u - Ntot * u) +
          ((alpha / p') * S ^ 2 - 2 * Ntot * Xmax * S) - Ntot * Real.log dt ≤
        ppGlmRegCostEq34 dt alpha n X I0 beta := hsep I0 beta
    have hM_ge : K + Ntot * Real.log dt + B1 + B2 ≤ M_req := le_max_right _ _
    rcases hcases with hu_big | hS_big
    · have hF1_big : M_req ≤ dt * Real.exp u - Ntot * u := by
        rcases le_total u 0 with hu | hu
        · rw [abs_of_nonpos hu] at hu_big
          have h1 : M_req / Ntot ≤ -u := le_trans (le_max_left _ _) hu_big
          have h2 : M_req ≤ -Ntot * u := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
            have heq : Ntot * (M_req / Ntot) = M_req := by field_simp [ne_of_gt hNpos]
            linarith
          linarith [mul_pos hdt (Real.exp_pos u)]
        · rw [abs_of_nonneg hu] at hu_big
          have h1 : (2 * Ntot + 2 * M_req) / dt + 1 ≤ u := le_trans (le_max_right _ _) hu_big
          have hu_ge1 : 1 ≤ u := by
            have : 0 ≤ (2 * Ntot + 2 * M_req) / dt :=
              div_nonneg (by linarith) (le_of_lt hdt)
            linarith
          have hquad : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
            have h := Real.sum_le_exp_of_nonneg hu 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          have hdtu : 2 * Ntot + 2 * M_req ≤ dt * u := by
            have := mul_le_mul_of_nonneg_left (by linarith : (2 * Ntot + 2 * M_req) / dt ≤ u) (le_of_lt hdt)
            have heq : dt * ((2 * Ntot + 2 * M_req) / dt) = 2 * Ntot + 2 * M_req := by
              field_simp [ne_of_gt hdt]
            linarith
          have hsq_ge : (dt * u) * u ≥ (2 * Ntot + 2 * M_req) * u :=
            mul_le_mul_of_nonneg_right hdtu hu
          nlinarith
      linarith [hF2_glb S, hB1_nonneg]
    · have hS_ge1 : 1 ≤ S := by
        have : 0 ≤ p' * (2 * Ntot * Xmax + M_req) / alpha :=
          div_nonneg (mul_nonneg (le_of_lt hp'_pos) (by nlinarith)) (le_of_lt halpha)
        linarith
      have hcoef : 2 * Ntot * Xmax + M_req ≤ (alpha / p') * S := by
        have h1 : p' * (2 * Ntot * Xmax + M_req) / alpha ≤ S := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos halpha hp'_pos))
        have heq : (alpha / p') * (p' * (2 * Ntot * Xmax + M_req) / alpha) =
            2 * Ntot * Xmax + M_req := by
          field_simp [ne_of_gt halpha, ne_of_gt hp'_pos]
        linarith
      have hF2_big : M_req ≤ (alpha / p') * S ^ 2 - 2 * Ntot * Xmax * S := by
        have hmul : (2 * Ntot * Xmax + M_req) * S ≤ ((alpha / p') * S) * S :=
          mul_le_mul_of_nonneg_right hcoef hS_nonneg
        nlinarith
      linarith [hF1_glb u, hB2_nonneg]
  · -- Part 5: Eq. (35) clamped non-positive initialization feasibility
    intro p I0 tref beta B htref hc_lt hB_cont hB_bd hB_int
    dsimp only
    set etaInit := basisKernel (clampedInitBeta beta) B
    have hnonpos : ∀ s : ℝ, tref ≤ s → etaInit s ≤ 0 := by
      intro s hs
      unfold etaInit basisKernel clampedInitBeta
      exact Finset.sum_nonpos (fun j _ => by
        rcases hB_bd j with ⟨Mj, hMj⟩
        exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hMj s hs).1)
    choose Mvec hMvec using hB_bd
    set Btot : ℝ := ∑ j : Fin p, |clampedInitBeta beta j| * max (Mvec j) 0
    have hBtot_nonneg : 0 ≤ Btot :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (le_max_right _ _))
    have hbd : ∀ s : ℝ, tref ≤ s → -Btot ≤ etaInit s ∧ etaInit s ≤ 0 := by
      intro s hs
      refine ⟨?_, hnonpos s hs⟩
      have habs : |etaInit s| ≤ Btot := by
        unfold etaInit basisKernel
        calc
          |∑ j : Fin p, clampedInitBeta beta j * B j s|
              ≤ ∑ j : Fin p, |clampedInitBeta beta j * B j s| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin p, |clampedInitBeta beta j| * |B j s| := by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin p, |clampedInitBeta beta j| * max (Mvec j) 0 :=
            Finset.sum_le_sum (fun j _ => by
              have hj := hMvec j s hs
              rw [abs_of_nonneg hj.1]
              exact mul_le_mul_of_nonneg_left (le_trans hj.2 (le_max_left _ _)) (abs_nonneg _))
      exact (abs_le.mp habs).1
    have hcont : ContinuousOn etaInit (Set.Ici tref) := by
      unfold etaInit basisKernel
      exact continuousOn_finsetSum Finset.univ (fun j _ => continuousOn_const.mul (hB_cont j))
    have hint_eta : MeasureTheory.IntegrableOn etaInit (Set.Ioi tref) := by
      unfold etaInit basisKernel
      exact MeasureTheory.integrable_finsetSum Finset.univ (fun j _ => (hB_int j).const_mul _)
    have hint_gamma : MeasureTheory.IntegrableOn (qrGamma etaInit) (Set.Ioi tref) := by
      refine hint_eta.neg.mono' ?_ ?_
      · exact ((Real.continuous_exp.comp_continuousOn (hcont.mono Set.Ioi_subset_Ici_self)).sub
          continuousOn_const).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
        have hle0 : etaInit s ≤ 0 := hnonpos s (le_of_lt hs)
        have h1 : etaInit s ≤ Real.exp (etaInit s) - 1 := by
          linarith [Real.add_one_le_exp (etaInit s)]
        have h2 : Real.exp (etaInit s) - 1 ≤ 0 := by
          linarith [Real.exp_le_one_iff.mpr hle0]
        rw [Real.norm_eq_abs, qrGamma, abs_of_nonpos h2]
        change -(Real.exp (etaInit s) - 1) ≤ -etaInit s
        linarith
    have hstab := nonpos_kernel_stability_core (Real.exp_pos I0) htref hBtot_nonneg hcont hbd hint_gamma
    exact ⟨hnonpos, hstab.2.2.2.1, fun Ahat hA0 hAfix =>
      ⟨(hstab.2.2.2.2 Ahat hA0 hAfix).1, (hstab.2.2.2.2 Ahat hA0 hAfix).2.2 hc_lt⟩⟩
  · -- Part 6: Reset-condition renewal constant transfer bound
    intro c tref eta B hc htref hB hcont hbd
    have hcif_eq : qrCIF c eta 0 = fun u => c * Real.exp (eta u) := by
      funext u; simp [qrCIF]
    have hcif_cont : ContinuousOn (qrCIF c eta 0) (Set.Ici tref) := by
      rw [hcif_eq]; exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hcont)
    have hcif_bd : ∀ u : ℝ, tref ≤ u →
        c * Real.exp (-B) ≤ qrCIF c eta 0 u ∧ qrCIF c eta 0 u ≤ c * Real.exp B := by
      intro u hu
      rw [hcif_eq]
      have hp := abs_le.mp (hbd u hu)
      exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp.1) (le_of_lt hc),
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp.2) (le_of_lt hc)⟩
    have hm0 : 0 < c * Real.exp (-B) := mul_pos hc (Real.exp_pos _)
    have hmM : c * Real.exp (-B) ≤ c * Real.exp B :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt hc)
    have hsp := survivorFromHazard_props htref hm0 hmM hcif_cont hcif_bd
    have hpos : 0 < (c * Real.exp (-B)) / (1 + (c * Real.exp (-B)) * tref) :=
      div_pos hm0 (by nlinarith)
    exact ⟨lt_of_lt_of_le hpos hsp.2.2.2.2.2.1,
      lt_of_le_of_lt hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2⟩
  · -- Part 7: Fig. 10B predictive power PP = 2 * AUC - 1
    intro auc h0 h1
    unfold predictivePower
    exact ⟨by linarith, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩

end BioProblems.NonlinearHawkesSpikingStability
